// SPDX-License-Identifier: MIT OR Apache-2.0

//! An AST-level, fully-inlined representation of one exported oracle.
//!
//! [`inline_oracle`] takes a game instance that has already been run through
//! [`crate::transforms::theorem_transforms::DebugTransform`] and the *exported*
//! name of one of its oracles, and resolves every `invoke` across package
//! boundaries into the callee's body — but, unlike the textual inliner on branch
//! `amir/ty-params-features`, it produces a structure the symbolic executor can
//! walk rather than a string.
//!
//! # The crux: `Call` stays nested
//!
//! A callee can `return` from inside a branch. Flattening it into the caller
//! would require duplicating the caller's continuation into every callee leaf —
//! exactly the blow-up `treeify` causes and the debugger avoids. So the IR keeps
//! a [`InlStmt::Call`] node with the callee body **nested** inside it. The
//! executor (story 05) treats a [`InlStmt::Return`] inside a frame as "bind the
//! call's result and continue after the `Call` node", using a frame stack.
//!
//! `abort` is different — it propagates. A callee abort aborts the *whole*
//! oracle, so [`InlStmt::Abort`] is always a global terminal, no matter how deep
//! the frame.
//!
//! # Labelling and rendering are one pass
//!
//! A [`Label`] is a 1-based line number in [`Listing::text`], which is the single
//! source of truth. The code is walked once: every [`InlStmt`] gets its own line
//! and records `label = current_line_number` plus a [`SiteInfo`] in
//! [`Listing::sites`]; structural lines (braces, the frame header) get no label.
//!
//! # Early returns
//!
//! A callee's `return` prints as `bind <- e;  // return from P.O`. An early
//! return (see [`super::inline_rules`]) prints on the same one line as
//! `bind <- e; goto end_P_O;  // returns from P.O`, and the frame ends with the
//! line `end_P_O:`, so `frame_lines` ends at the label line. A frame with no early
//! return has no closing line: an inlined call has no braces (ADR 0030 point 3). The IR does
//! not change: a `Return` in a frame still resumes the caller.
//!
//! # Locals vs. state
//!
//! - **Locals** (oracle arguments and body-local variables) are alpha-renamed
//!   per frame to `"{pkg_inst}#{frame_id}::{name}"` ([`VarKey`]) so two frames of
//!   the same package instance never collide. They become
//!   [`Place::Local`] / [`Identifier::Generated`].
//! - **Package state fields** are *not* renamed and *not* frame-scoped; they
//!   become [`Place::State`], keyed by `(pkg_inst, field)` globally. This is how
//!   the existing SMT encoding gets re-entrant-call semantics for free, and
//!   story 05's symbolic store mirrors it exactly.
//! - **Package/game/theorem constants** are left completely alone so the SMT they
//!   generate keeps matching the prover's.

use std::cell::OnceCell;

use super::inline_rules::{condition_value, tail_positions, EndLabels};
use std::collections::BTreeMap;

use miette::SourceSpan;

use crate::{
    expressions::{Expression, ExpressionKind},
    identifier::{
        game_ident::GameIdentifier, pkg_ident::PackageIdentifier, theorem_ident::TheoremIdentifier,
        Identifier,
    },
    package::Edge,
    statement::{Assignment, AssignmentRhs, CodeBlock, InvokeOracle, Pattern, Statement},
    theorem::GameInstance,
    types::{CountSpec, Type, TypeKind},
};

/// Recursion is bounded so a malformed (cyclic) composition can't loop forever.
/// Same value the textual inliner on `amir/ty-params-features` used.
pub const MAX_INLINE_DEPTH: usize = 128;

/// 1-based line number in the rendered listing. The listing is the single source
/// of truth for labels.
pub type Label = usize;

/// Unique key for a frame-local. `format!("{pkg_inst}#{frame_id}::{name}")`.
pub type VarKey = String;

/// One exported oracle, fully inlined.
#[derive(Debug, Clone)]
pub struct InlinedOracle {
    pub game_inst_name: String,
    /// The *exported* name.
    pub oracle_name: String,
    pub entry_pkg_inst: String,
    /// The exported signature's arguments. In the body these are referenced under
    /// the entry frame's keys: `"{entry_pkg_inst}#0::{arg_name}"`.
    pub args: Vec<(String, Type)>,
    pub return_type: Type,
    pub body: InlBlock,
    pub listing: Listing,
}

#[derive(Debug, Clone)]
pub struct InlBlock(pub Vec<InlStmt>);

/// Why an [`InlStmt::Branch`] exists when it decides nothing Domino would call
/// a decision: an *exit guard* (`CONTEXT.md`) of the EasyCrypt export.
/// Only the EasyCrypt lowering produces them; every branch of a Domino IR has
/// `exit_guard: None`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExitGuard {
    /// `if (!ec_done) { … }` — guards a continuation after a point that could
    /// have exited. Its condition is the literal `true`: every point that sets
    /// the done flag is already a terminal on the IR path, so on every path
    /// that reaches the guard it holds.
    DoneFlag,
    /// `if (!(ec_rN = None)) { … } else { … }` — guards the use of an inlined
    /// call's result.
    CallResult,
}

#[derive(Debug, Clone)]
pub enum InlStmt {
    Assign {
        label: Label,
        target: Place,
        rhs: Expression,
    },
    Sample {
        label: Label,
        target: Place,
        sample_id: usize,
        ty: Type,
        sample_name: String,
    },
    /// Branch point: aborts when `inner` is none, otherwise binds
    /// `(maybe-get inner)` into `target`. Decisions are `some` / `none`.
    Unwrap {
        label: Label,
        target: Place,
        inner: Expression,
    },
    /// A conditional. For `is_assert` branches the decisions are `holds` /
    /// `fails` and `els` is always a single [`InlStmt::Abort`].
    Branch {
        label: Label,
        cond: Expression,
        then: InlBlock,
        els: InlBlock,
        is_assert: bool,
        /// Lines the *then* block occupies, inclusive, excluding the `if` line
        /// itself: `(first, last)` where `last` is the `}` or `} else {` row.
        /// `None` for a synthetic `assert` (one line, no block).
        then_lines: Option<(Label, Label)>,
        /// Likewise for the *else* block, `None` when there is no `else`.
        else_lines: Option<(Label, Label)>,
        /// `Some` for a branch that exists only because EasyCrypt allows one
        /// exit point; always `None` in a Domino IR.
        exit_guard: Option<ExitGuard>,
    },
    /// An inlined `invoke`. The callee body is NESTED, not flattened. A
    /// [`InlStmt::Return`] inside `body` binds its value into `bind` and
    /// continues after this node.
    Call {
        label: Label,
        frame: FrameInfo,
        bind: Option<Place>,
        body: InlBlock,
        /// The lines of the inlined frame, `(first, last)`. `first` is the call line itself
        /// (there are no braces, ADR 0030 point 3). `last` is the frame's own closing line
        /// when it has one: `end_P_O:` after an early return, or in an EasyCrypt listing
        /// (`crate::writers::easycrypt::lower`) the `ec_r<N> <- ec_result;` line that binds
        /// the callee's result. Otherwise `last` is the last line of the frame (the last
        /// body, argument or call line); see [`InlStmt::own_close_line`].
        frame_lines: (Label, Label),
        /// The argument-binding rows, `(first, last)`; `None` for a 0-arg
        /// oracle.
        arg_lines: Option<(Label, Label)>,
    },
    /// An **open call** (ADR 0017): an import call of a package walked on its own, which nothing
    /// inlines. Its outcome is unknown: `bind` gets a fresh value of `ty`. The EasyCrypt lowering
    /// (story 29) gives `ty` the import's `Maybe` result, and the call-result guard after it
    /// decides `None` and `Some`. The Domino inliner (story 33) gives `ty` the import's return
    /// type and has no guard: an abort of the call is not a path. Both produce it for an
    /// `invoke` with no edge; it is not a decision point.
    OpenCall {
        label: Label,
        bind: Option<Place>,
        ty: Type,
    },
    /// Return from the current frame. At the entry frame this is a global
    /// terminal; inside a [`InlStmt::Call`] frame it resumes the caller.
    Return {
        label: Label,
        value: Option<Expression>,
    },
    /// Global terminal — aborts the whole oracle regardless of frame depth.
    Abort { label: Label },
}

impl InlStmt {
    /// The first line of the statement.
    pub fn label(&self) -> Label {
        match self {
            InlStmt::Assign { label, .. }
            | InlStmt::Sample { label, .. }
            | InlStmt::Unwrap { label, .. }
            | InlStmt::Branch { label, .. }
            | InlStmt::Call { label, .. }
            | InlStmt::OpenCall { label, .. }
            | InlStmt::Return { label, .. }
            | InlStmt::Abort { label } => *label,
        }
    }

    /// The last line of the statement: the closing line of a branch, the last line of an
    /// inlined call's frame, else the statement's own line.
    pub fn last_line(&self) -> Label {
        match self {
            InlStmt::Branch {
                label,
                then_lines,
                else_lines,
                ..
            } => else_lines
                .or(*then_lines)
                .map_or(*label, |(_, close)| close),
            InlStmt::Call { frame_lines, .. } => frame_lines.1,
            other => other.label(),
        }
    }

    /// The closing line of an inlined call's frame when the frame has a line of its own
    /// (`end_P_O:`, or the result line of an EasyCrypt listing): it runs when the call
    /// returns. `None` for a frame that ends at its last body, argument or call line, and
    /// for every other statement.
    pub fn own_close_line(&self) -> Option<Label> {
        let InlStmt::Call {
            label,
            body,
            frame_lines,
            arg_lines,
            ..
        } = self
        else {
            return None;
        };
        let inner_end = body
            .0
            .last()
            .map(InlStmt::last_line)
            .or(arg_lines.map(|(_, last)| last))
            .unwrap_or(*label);
        (frame_lines.1 > inner_end).then_some(frame_lines.1)
    }
}

#[allow(clippy::large_enum_variant)]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Place {
    /// A frame-local variable (already alpha-renamed).
    Local { key: VarKey, ty: Type },
    /// A package state field. Shared across all frames of the same package
    /// instance, keyed by `(pkg_inst, field)` globally.
    State {
        pkg_inst: String,
        field: String,
        ty: Type,
    },
    /// Table write: `base[index] <- ...` against either of the above.
    Index { base: Box<Place>, index: Expression },
    /// Destructuring bind, e.g. `(a, b) <- ...`. Never produced for an `invoke`
    /// bind (`deconstructinvoke` rules that out); only for plain expression
    /// assignments. Story 05 evaluates the RHS to a tuple and binds
    /// component-wise.
    Tuple(Vec<Place>),
    /// The `_` discard.
    Discard,
}

#[derive(Debug, Clone)]
pub struct FrameInfo {
    pub frame_id: usize,
    pub pkg_inst_name: String,
    pub oracle_name: String,
    /// callee parameter key -> caller-side argument expression, already rewritten
    /// into the caller's namespace. Bound as locals of the new frame on entry.
    pub arg_bindings: Vec<(VarKey, Type, Expression)>,
    pub return_type: Type,
}

#[derive(Debug, Clone)]
pub struct Listing {
    /// The rendered code, one label per line. Story 03 re-uses this verbatim.
    pub text: String,
    pub sites: BTreeMap<Label, SiteInfo>,
    /// What the viewer needs to know about lines the IR does not decide
    /// (story 49). Only the EasyCrypt listing has any.
    pub lines: Vec<LineInfo>,
    /// One entry per inlined call of the EasyCrypt listing, in open-line order.
    pub frames: Vec<FrameSpan>,
}

/// The part an EasyCrypt line plays in the single-exit shape (story 49 §3.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde_derive::Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum LineRole {
    /// The entry frame's `ec_result <- None`, `ec_done <- false`.
    EntryInit,
    /// The router's `if (!abort_flag) {` and the entry call comment.
    RouterGuard,
    /// An inlined frame's `ec_result_N <- None`, `ec_done_N <- false`.
    FrameInit,
    /// The `if` line of an exit guard.
    GuardHead,
    /// A `} else {` line. Never painted; the viewer skips the else body when
    /// it reaches this line from the then body.
    ElseOpen,
    /// Every `ec_done <- true`.
    DoneSet,
    /// The router's `if (ec_result = None) {`.
    RouterTail,
    /// The router's `abort_flag <- true;`.
    RouterAbort,
    /// `return ec_result;`.
    Return,
}

#[derive(Debug, Clone, PartialEq, Eq, serde_derive::Serialize)]
pub struct LineInfo {
    pub line: Label,
    pub role: LineRole,
    /// The open line of the frame a `frame-init` line belongs to.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub frame: Option<Label>,
    /// The last line of the block a `guard-head`, `else-open` or
    /// `router-tail` line opens.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub end: Option<Label>,
}

/// An inlined call of the EasyCrypt listing (story 49 §3.1).
#[derive(Debug, Clone, PartialEq, Eq, serde_derive::Serialize)]
pub struct FrameSpan {
    pub open: Label,
    pub close: Label,
    pub pkg_inst: String,
    pub oracle: String,
    /// The caller's `ec_r<N>`; none for a discarded result.
    pub result_temp: Option<String>,
    /// The callee's renamed `ec_result`.
    pub result_local: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SiteKind {
    Assign,
    Sample,
    Unwrap,
    Branch,
    Assert,
    Call,
    Return,
    Abort,
}

#[derive(Debug, Clone)]
pub struct SiteInfo {
    pub kind: SiteKind,
    /// The rendered line, trimmed.
    pub line: String,
    /// Back-reference into the original source.
    pub span: SourceSpan,
    pub pkg_inst_name: String,
    pub oracle_name: String,
    /// Frame depth: 0 for the entry oracle's own body, 1 for a directly inlined
    /// callee, and so on.
    pub depth: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error, miette::Diagnostic)]
pub enum InlineError {
    #[error("oracle `{oracle}` is not exported by game instance `{game_inst}`")]
    OracleNotExported { oracle: String, game_inst: String },

    #[error("could not find the definition of oracle `{oracle}` in package instance `{pkg_inst}`")]
    CalleeNotFound { oracle: String, pkg_inst: String },

    #[error(
        "maximum inline depth ({max}) exceeded while inlining `{oracle}` \
         (the composition is probably recursive)"
    )]
    MaxDepthExceeded { oracle: String, max: usize },

    #[error(
        "BUG: unresolved oracle edge for `{oracle}` in package instance `{pkg_inst}` — \
         `resolveoracles` should have filled this in before `inline_oracle` runs"
    )]
    UnresolvedEdge { oracle: String, pkg_inst: String },

    /// Only reachable on the output of
    /// [`crate::transforms::theorem_transforms::ViewTransform`], which lets
    /// loops with symbolic bounds through; the IR has no loop construct. Views
    /// use [`super::view::render_oracle_view`], which prints the loop instead.
    #[error(
        "cannot inline oracle `{oracle}` of package instance `{pkg_inst}`: it contains a \
         `for` loop with non-literal bounds, which `loopunroll` could not unroll"
    )]
    NonUnrolledLoop { oracle: String, pkg_inst: String },
}

/// The mark on the listing line of an open call ([`InlStmt::OpenCall`]) of the Domino listing.
pub const OPEN_CALL_MARK: &str =
    "open call: it can also abort; an abort ends the oracle and has nothing to check";

/// Inline `oracle_name` (an *exported* name) of `game_inst`, which must already
/// have been run through
/// [`crate::transforms::theorem_transforms::DebugTransform`].
pub fn inline_oracle(
    game_inst: &GameInstance,
    oracle_name: &str,
) -> Result<InlinedOracle, InlineError> {
    inline_oracle_rendered(game_inst, oracle_name, false)
}

/// Like [`inline_oracle`], but `lossy = true` renders the listing the way the
/// lossy LaTeX export does: `Some(x)` / `unwrap(x)` print as `x`, `None` as `⊥`,
/// `EmptyTable` without its type, `not (a == b)` as `a != b`. Only the text
/// changes; the IR and the line labels are identical to the non-lossy listing.
pub fn inline_oracle_rendered(
    game_inst: &GameInstance,
    oracle_name: &str,
    lossy: bool,
) -> Result<InlinedOracle, InlineError> {
    inline_oracle_impl(game_inst, oracle_name, lossy)
}

fn inline_oracle_impl(
    game_inst: &GameInstance,
    oracle_name: &str,
    lossy: bool,
) -> Result<InlinedOracle, InlineError> {
    let comp = game_inst.game();

    let export = comp
        .exports
        .iter()
        .find(|export| export.name() == oracle_name)
        .ok_or_else(|| InlineError::OracleNotExported {
            oracle: oracle_name.to_string(),
            game_inst: game_inst.name().to_string(),
        })?;

    let entry_pkg_inst = &comp.pkgs[export.to()];
    let odef = entry_pkg_inst
        .pkg
        .oracles
        .iter()
        .find(|odef| odef.sig.name == export.sig().name)
        .ok_or_else(|| InlineError::CalleeNotFound {
            oracle: export.sig().name.clone(),
            pkg_inst: entry_pkg_inst.name.clone(),
        })?;

    let mut inliner = Inliner {
        comp,
        next_frame_id: 0,
        text: String::new(),
        line: 0,
        sites: BTreeMap::new(),
        lossy,
        labels: EndLabels::default(),
    };

    let entry_frame = Frame {
        frame_id: inliner.alloc_frame(),
        pkg_inst_name: entry_pkg_inst.name.clone(),
        oracle_name: export.sig().name.clone(),
        ret: Ret::Top,
        end: OnceCell::new(),
    };

    inliner.emit(
        0,
        &format!(
            "// game instance: {}   (package instance: {}, package: {})",
            game_inst.name(),
            entry_pkg_inst.name,
            entry_pkg_inst.pkg.name,
        ),
    );
    inliner.emit(0, &format!("{} {{", render_signature(export.sig())));
    let body = inliner.render_block(&odef.code, &entry_frame, 0, 1, true)?;
    inliner.emit(0, "}");

    Ok(InlinedOracle {
        game_inst_name: game_inst.name().to_string(),
        oracle_name: export.name().to_string(),
        entry_pkg_inst: entry_pkg_inst.name.clone(),
        args: export.sig().args.clone(),
        return_type: export.sig().ty.clone(),
        body,
        listing: Listing {
            text: inliner.text,
            sites: inliner.sites,
            lines: Vec::new(),
            frames: Vec::new(),
        },
    })
}

/// Number of syntactic terminals reachable through this oracle's IR: every
/// `return` at the entry frame, every `abort`, and the implicit abort of every
/// `unwrap` (its `none` child).
///
/// Purely structural and solver-free — an **upper bound** on the paths a
/// `domino debug` run explores, since branch pruning (story 08) and
/// `--check-left` cut infeasible branches. `loopunroll` has already run, so the
/// IR has no loops and this is a finite fold over the statement tree. Saturating,
/// so a pathological composition cannot overflow it.
///
/// With no [`BranchOracle`] the symbolic executor walks exactly these paths, so
/// `count_terminals(inl) == exec::execute(inl, …).len()` exactly.
pub fn count_terminals(inlined: &InlinedOracle) -> u64 {
    /// `k_fall`: terminals reachable if control falls off the end of `stmts`
    /// (resuming whatever encloses this block). `k_ret`: terminals reachable
    /// from a `return` in `stmts` — the caller's continuation for a `Call` body,
    /// `1` (the oracle really returns) at the entry frame.
    fn f(stmts: &[InlStmt], k_fall: u64, k_ret: u64) -> u64 {
        let Some((head, rest)) = stmts.split_first() else {
            return k_fall;
        };
        match head {
            InlStmt::Assign { .. } | InlStmt::Sample { .. } | InlStmt::OpenCall { .. } => {
                f(rest, k_fall, k_ret)
            }
            InlStmt::Unwrap { .. } => 1u64.saturating_add(f(rest, k_fall, k_ret)),
            InlStmt::Branch { then, els, .. } => {
                let k = f(rest, k_fall, k_ret);
                f(&then.0, k, k_ret).saturating_add(f(&els.0, k, k_ret))
            }
            InlStmt::Call { body, .. } => {
                let k = f(rest, k_fall, k_ret);
                f(&body.0, k, k)
            }
            InlStmt::Return { .. } => k_ret,
            InlStmt::Abort { .. } => 1,
        }
    }
    f(&inlined.body.0, 1, 1)
}

/// Rendering context for one stack frame.
struct Frame {
    frame_id: usize,
    pkg_inst_name: String,
    oracle_name: String,
    ret: Ret,
    /// The label after the inlined body, set by the first early return.
    end: OnceCell<String>,
}

/// How a `return` inside this frame is rendered / interpreted.
enum Ret {
    /// The entry oracle: `return` really returns.
    Top,
    /// An inlined callee: `return e` becomes `<bind> <- e` and resumes the
    /// caller.
    Inlined { bind_text: String, from: String },
}

impl Frame {
    fn key(&self, name: &str) -> VarKey {
        self.scope().key(name)
    }

    fn scope(&self) -> FrameScope<'_> {
        FrameScope {
            pkg_inst_name: &self.pkg_inst_name,
            frame_id: self.frame_id,
        }
    }
}

/// The namespace frame-locals are alpha-renamed into: one package instance's
/// frame. Shared with the EasyCrypt lowering
/// (`crate::writers::easycrypt::lower`), so both listings key their locals
/// identically.
#[derive(Debug, Clone, Copy)]
pub(crate) struct FrameScope<'a> {
    pub(crate) pkg_inst_name: &'a str,
    pub(crate) frame_id: usize,
}

impl FrameScope<'_> {
    /// `"{pkg_inst}#{frame_id}::{name}"`.
    pub(crate) fn key(&self, name: &str) -> VarKey {
        format!("{}#{}::{}", self.pkg_inst_name, self.frame_id, name)
    }
}

struct Inliner<'c> {
    comp: &'c crate::package::Composition,
    next_frame_id: usize,
    text: String,
    line: Label,
    sites: BTreeMap<Label, SiteInfo>,
    /// See [`inline_oracle_rendered`].
    lossy: bool,
    labels: EndLabels,
}

impl<'c> Inliner<'c> {
    fn expr(&self, e: &Expression) -> String {
        render_expr_with(e, self.lossy)
    }

    fn pattern(&self, p: &Pattern) -> String {
        render_pattern(p, self.lossy)
    }

    fn alloc_frame(&mut self) -> usize {
        let id = self.next_frame_id;
        self.next_frame_id += 1;
        id
    }

    /// Appends one line (with `indent` levels of 4-space indentation) and returns
    /// its 1-based line number.
    fn emit(&mut self, indent: usize, content: &str) -> Label {
        for _ in 0..indent {
            self.text.push_str("    ");
        }
        self.text.push_str(content);
        self.text.push('\n');
        self.line += 1;
        self.line
    }

    #[allow(clippy::too_many_arguments)]
    fn record_site(
        &mut self,
        label: Label,
        kind: SiteKind,
        content: &str,
        span: SourceSpan,
        frame: &Frame,
        depth: usize,
    ) {
        self.sites.insert(
            label,
            SiteInfo {
                kind,
                line: content.trim().to_string(),
                span,
                pkg_inst_name: frame.pkg_inst_name.clone(),
                oracle_name: frame.oracle_name.clone(),
                depth,
            },
        );
    }

    /// `tail`: `block` ends the frame (see [`tail_positions`]).
    fn render_block(
        &mut self,
        block: &CodeBlock,
        frame: &Frame,
        depth: usize,
        indent: usize,
        tail: bool,
    ) -> Result<InlBlock, InlineError> {
        let tails = tail_positions(&block.0, tail, &condition_value);
        let stmts = block
            .0
            .iter()
            .zip(tails)
            .map(|(stmt, tail)| self.render_stmt(stmt, frame, depth, indent, tail))
            .collect::<Result<_, _>>()?;
        Ok(InlBlock(stmts))
    }

    fn render_stmt(
        &mut self,
        stmt: &Statement,
        frame: &Frame,
        depth: usize,
        indent: usize,
        tail: bool,
    ) -> Result<InlStmt, InlineError> {
        match stmt {
            Statement::Abort(span) => {
                let label = self.emit(indent, "abort;");
                self.record_site(label, SiteKind::Abort, "abort;", *span, frame, depth);
                Ok(InlStmt::Abort { label })
            }

            Statement::Return(value, span) => {
                let value_ir = value.as_ref().map(|e| rewrite_expr(e, frame.scope()));
                let content = match &frame.ret {
                    Ret::Top => match value {
                        Some(e) => format!("return {};", self.expr(e)),
                        None => "return;".to_string(),
                    },
                    Ret::Inlined { bind_text, from } => {
                        let value = value.as_ref().map_or("()".to_string(), |e| self.expr(e));
                        if tail {
                            format!("{bind_text} <- {value};  // return from {from}")
                        } else {
                            let label = frame.end.get_or_init(|| self.labels.fresh(from));
                            format!("{bind_text} <- {value}; goto {label};  // returns from {from}")
                        }
                    }
                };
                let label = self.emit(indent, &content);
                self.record_site(label, SiteKind::Return, &content, *span, frame, depth);
                Ok(InlStmt::Return {
                    label,
                    value: value_ir,
                })
            }

            Statement::Assignment(Assignment { pattern, rhs }, span) => match rhs {
                AssignmentRhs::Invoke {
                    oracle_name,
                    args,
                    edge,
                    ..
                } => self.render_call(
                    Some(pattern),
                    oracle_name,
                    args,
                    edge.as_ref(),
                    *span,
                    frame,
                    depth,
                    indent,
                ),

                AssignmentRhs::Sample {
                    ty,
                    sample_name,
                    sample_id,
                } => {
                    let target = self.place_from_pattern(pattern, frame);
                    let name_part = match sample_name {
                        Some(n) => format!(" sample-name {n}"),
                        None => String::new(),
                    };
                    let content = format!(
                        "{} <-$ {}{name_part};",
                        self.pattern(pattern),
                        render_type(ty),
                    );
                    let label = self.emit(indent, &content);
                    self.record_site(label, SiteKind::Sample, &content, *span, frame, depth);
                    Ok(InlStmt::Sample {
                        label,
                        target,
                        sample_id: sample_id
                            .expect("samplify assigns a sample_id to every sampling point"),
                        ty: ty.clone(),
                        sample_name: sample_name.clone().unwrap_or_default(),
                    })
                }

                AssignmentRhs::Expression(e) => {
                    let target = self.place_from_pattern(pattern, frame);
                    if let ExpressionKind::Unwrap(inner) = e.kind() {
                        let content = if self.lossy {
                            format!("{} <- {};", self.pattern(pattern), self.expr(inner))
                        } else {
                            format!("{} <- unwrap({});", self.pattern(pattern), self.expr(inner),)
                        };
                        let label = self.emit(indent, &content);
                        self.record_site(label, SiteKind::Unwrap, &content, *span, frame, depth);
                        Ok(InlStmt::Unwrap {
                            label,
                            target,
                            inner: rewrite_expr(inner, frame.scope()),
                        })
                    } else {
                        let content = format!("{} <- {};", self.pattern(pattern), self.expr(e));
                        let label = self.emit(indent, &content);
                        self.record_site(label, SiteKind::Assign, &content, *span, frame, depth);
                        Ok(InlStmt::Assign {
                            label,
                            target,
                            rhs: rewrite_expr(e, frame.scope()),
                        })
                    }
                }
            },

            Statement::InvokeOracle(InvokeOracle {
                oracle_name,
                args,
                edge,
                file_pos,
            }) => self.render_call(
                None,
                oracle_name,
                args,
                edge.as_ref(),
                *file_pos,
                frame,
                depth,
                indent,
            ),

            Statement::IfThenElse(ite) => {
                let is_assert = ite.then_block.0.is_empty()
                    && ite.else_block.0.len() == 1
                    && matches!(ite.else_block.0[0], Statement::Abort(_));

                let cond_ir = rewrite_expr(&ite.cond, frame.scope());

                if is_assert {
                    let content = format!("assert ({});", self.expr(&ite.cond));
                    let label = self.emit(indent, &content);
                    self.record_site(
                        label,
                        SiteKind::Assert,
                        &content,
                        ite.full_span,
                        frame,
                        depth,
                    );
                    // The synthetic abort re-uses the assert's line: `assert` is
                    // rendered as one line, so there is no separate line for it.
                    Ok(InlStmt::Branch {
                        label,
                        cond: cond_ir,
                        then: InlBlock(vec![]),
                        els: InlBlock(vec![InlStmt::Abort { label }]),
                        is_assert: true,
                        then_lines: None,
                        else_lines: None,
                        exit_guard: None,
                    })
                } else {
                    let content = format!("if ({}) {{", self.expr(&ite.cond));
                    let label = self.emit(indent, &content);
                    self.record_site(
                        label,
                        SiteKind::Branch,
                        &content,
                        ite.full_span,
                        frame,
                        depth,
                    );
                    let then_first = label + 1;
                    let then =
                        self.render_block(&ite.then_block, frame, depth, indent + 1, tail)?;
                    let (then_close, els, else_lines) = if ite.else_block.0.is_empty() {
                        let close = self.emit(indent, "}");
                        (close, InlBlock(vec![]), None)
                    } else {
                        let close = self.emit(indent, "} else {");
                        let els_first = close + 1;
                        let els =
                            self.render_block(&ite.else_block, frame, depth, indent + 1, tail)?;
                        let els_close = self.emit(indent, "}");
                        (close, els, Some((els_first, els_close)))
                    };
                    Ok(InlStmt::Branch {
                        label,
                        cond: cond_ir,
                        then,
                        els,
                        is_assert: false,
                        then_lines: Some((then_first, then_close)),
                        else_lines,
                        exit_guard: None,
                    })
                }
            }

            // `loopunroll` eliminates every loop with literal bounds, so this is
            // a loop with symbolic bounds (e.g. `1 <= j <= w`).
            Statement::For(_, _, _, _, _) => Err(InlineError::NonUnrolledLoop {
                oracle: frame.oracle_name.clone(),
                pkg_inst: frame.pkg_inst_name.clone(),
            }),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn render_call(
        &mut self,
        bind_pattern: Option<&Pattern>,
        oracle_name: &str,
        args: &[Expression],
        edge: Option<&Edge>,
        span: SourceSpan,
        caller: &Frame,
        depth: usize,
        indent: usize,
    ) -> Result<InlStmt, InlineError> {
        let Some(edge) = edge else {
            return self.render_open_call(
                bind_pattern,
                oracle_name,
                args,
                span,
                caller,
                depth,
                indent,
            );
        };

        let target_pkg_inst = &self.comp.pkgs[edge.to()];
        let target_sig = edge.sig();
        let target_odef = target_pkg_inst
            .pkg
            .oracles
            .iter()
            .find(|odef| odef.sig.name == target_sig.name)
            .ok_or_else(|| InlineError::CalleeNotFound {
                oracle: target_sig.name.clone(),
                pkg_inst: target_pkg_inst.name.clone(),
            })?;

        if depth + 1 > MAX_INLINE_DEPTH {
            return Err(InlineError::MaxDepthExceeded {
                oracle: oracle_name.to_string(),
                max: MAX_INLINE_DEPTH,
            });
        }

        let frame_id = self.alloc_frame();

        let bind_text = match bind_pattern {
            None => "_".to_string(),
            Some(p) => {
                assert!(
                    !matches!(p, Pattern::Tuple(_)),
                    "`deconstructinvoke` guarantees an invoke's bind is never a tuple pattern",
                );
                self.pattern(p)
            }
        };
        let bind = bind_pattern.map(|p| self.place_from_pattern(p, caller));

        let from = format!("{}.{}", target_pkg_inst.name, target_sig.name);
        let args_txt = args
            .iter()
            .map(|a| self.expr(a))
            .collect::<Vec<_>>()
            .join(", ");
        let content = match bind_pattern {
            Some(_) => format!("{bind_text} <- invoke {oracle_name}({args_txt})      // {from}"),
            None => format!("invoke {oracle_name}({args_txt})      // {from}"),
        };
        let label = self.emit(indent, &content);
        self.record_site(label, SiteKind::Call, &content, span, caller, depth);

        let callee_frame = Frame {
            frame_id,
            pkg_inst_name: target_pkg_inst.name.clone(),
            oracle_name: target_sig.name.clone(),
            ret: Ret::Inlined {
                bind_text,
                from: from.clone(),
            },
            end: OnceCell::new(),
        };

        let mut arg_bindings = Vec::with_capacity(target_sig.args.len());
        let mut arg_lines: Option<(Label, Label)> = None;
        for ((param_name, param_ty), arg_expr) in target_sig.args.iter().zip(args) {
            let arg_label = self.emit(
                indent + 1,
                &format!("{param_name} <- {};", self.expr(arg_expr)),
            );
            arg_lines = Some(match arg_lines {
                None => (arg_label, arg_label),
                Some((first, _)) => (first, arg_label),
            });
            arg_bindings.push((
                callee_frame.key(param_name),
                param_ty.clone(),
                // argument expressions live in the *caller's* namespace
                rewrite_expr(arg_expr, caller.scope()),
            ));
        }

        let body = self.render_block(
            &target_odef.code,
            &callee_frame,
            depth + 1,
            indent + 1,
            true,
        )?;
        // no braces (ADR 0030 point 3): a frame with an early return ends at the label its
        // `goto`s jump to; any other frame ends at its own last line
        let close_label = match callee_frame.end.get() {
            Some(end) => self.emit(indent, &format!("{end}:")),
            None => self.line,
        };

        Ok(InlStmt::Call {
            label,
            frame: FrameInfo {
                frame_id,
                pkg_inst_name: target_pkg_inst.name.clone(),
                oracle_name: target_sig.name.clone(),
                arg_bindings,
                return_type: target_sig.ty.clone(),
            },
            bind,
            body,
            frame_lines: (label, close_label),
            arg_lines,
        })
    }

    /// An `invoke` with no edge: an import that the composition does not wire, so an **open
    /// call** (ADR 0017; `domino debug --package`, symbolic-execution story 33). The line is the
    /// call as written, with the mark "open call". `bind` gets a fresh value of the import's
    /// return type; there is no `Maybe` result and no call-result guard. The call can also
    /// abort, but an abort ends the oracle and has nothing to check, so it is not a path.
    ///
    /// Errors: [`InlineError::UnresolvedEdge`] when the caller does not import `oracle_name`.
    #[allow(clippy::too_many_arguments)]
    fn render_open_call(
        &mut self,
        bind_pattern: Option<&Pattern>,
        oracle_name: &str,
        args: &[Expression],
        span: SourceSpan,
        caller: &Frame,
        depth: usize,
        indent: usize,
    ) -> Result<InlStmt, InlineError> {
        let ty = self
            .comp
            .pkgs
            .iter()
            .find(|inst| inst.name == caller.pkg_inst_name)
            .and_then(|inst| {
                inst.pkg
                    .imports
                    .iter()
                    .find(|(sig, _)| sig.name == oracle_name)
            })
            .map(|(sig, _)| sig.ty.clone())
            .ok_or_else(|| InlineError::UnresolvedEdge {
                oracle: oracle_name.to_string(),
                pkg_inst: caller.pkg_inst_name.clone(),
            })?;
        let args_txt = args
            .iter()
            .map(|a| self.expr(a))
            .collect::<Vec<_>>()
            .join(", ");
        let call = match bind_pattern {
            Some(p) => format!("{} <- invoke {oracle_name}({args_txt})", self.pattern(p)),
            None => format!("invoke {oracle_name}({args_txt})"),
        };
        let content = format!("{call}      // {OPEN_CALL_MARK}");
        let label = self.emit(indent, &content);
        self.record_site(label, SiteKind::Call, &content, span, caller, depth);
        Ok(InlStmt::OpenCall {
            label,
            bind: bind_pattern.map(|p| self.place_from_pattern(p, caller)),
            ty,
        })
    }

    fn place_from_pattern(&self, pattern: &Pattern, frame: &Frame) -> Place {
        place_from_pattern(pattern, frame.scope())
    }
}

/// The [`Place`] an assignment `pattern` in `frame` writes.
pub(crate) fn place_from_pattern(pattern: &Pattern, frame: FrameScope<'_>) -> Place {
    match pattern {
        Pattern::Ident(id) => place_from_ident(id, frame),
        Pattern::Table { ident, index } => Place::Index {
            base: Box::new(place_from_ident(ident, frame)),
            index: rewrite_expr(index, frame),
        },
        Pattern::Tuple(ids) => {
            Place::Tuple(ids.iter().map(|id| place_from_ident(id, frame)).collect())
        }
    }
}

fn place_from_ident(id: &Identifier, frame: FrameScope<'_>) -> Place {
    if id.ident_ref() == "_" {
        return Place::Discard;
    }
    match id {
        Identifier::PackageIdentifier(PackageIdentifier::State(s)) => Place::State {
            pkg_inst: s
                .pkg_inst_name
                .clone()
                .unwrap_or_else(|| s.pkg_name.clone()),
            field: s.name.clone(),
            ty: s.ty.clone(),
        },
        Identifier::Generated(name, ty) => Place::Local {
            key: frame.key(name),
            ty: ty.clone(),
        },
        Identifier::PackageIdentifier(PackageIdentifier::Local(l)) => Place::Local {
            key: frame.key(&l.name),
            ty: l.ty.clone(),
        },
        Identifier::PackageIdentifier(PackageIdentifier::OracleArg(a)) => Place::Local {
            key: frame.key(&a.name),
            ty: a.ty.clone(),
        },
        other => unreachable!("unexpected identifier as an assignment target: {other:?}"),
    }
}

/// Alpha-renames frame-local identifiers in `e` into the frame's namespace and
/// leaves package state / constants untouched. Uses [`Expression::map`], like
/// `unwrapify`.
pub(crate) fn rewrite_expr(e: &Expression, frame: FrameScope<'_>) -> Expression {
    e.map(|sub| match sub.kind() {
        ExpressionKind::Identifier(id) => Expression::from(rewrite_ident(id, frame)),
        ExpressionKind::TableAccess(id, index) => Expression::from_kind(
            ExpressionKind::TableAccess(rewrite_ident(id, frame), index.clone()),
        ),
        _ => sub,
    })
}

fn rewrite_ident(id: &Identifier, frame: FrameScope<'_>) -> Identifier {
    match id {
        Identifier::Generated(name, ty) => Identifier::Generated(frame.key(name), ty.clone()),
        Identifier::PackageIdentifier(PackageIdentifier::Local(l)) => {
            Identifier::Generated(frame.key(&l.name), l.ty.clone())
        }
        Identifier::PackageIdentifier(PackageIdentifier::OracleArg(a)) => {
            Identifier::Generated(frame.key(&a.name), a.ty.clone())
        }
        // package state (keyed globally), and package/game/theorem constants
        // (resolved through the existing const machinery) are left alone.
        other => other.clone(),
    }
}

//
// -------- textual rendering (ported from `amir/ty-params-features:src/inline.rs`) --------
//
// These render the *original* (un-alpha-renamed) AST, so the listing stays
// readable: bare local names, `Instance.field` for state, constants followed
// down to a literal or a theorem constant.
//

pub(super) fn render_signature(sig: &crate::package::OracleSig) -> String {
    let args = sig
        .args
        .iter()
        .map(|(name, ty)| format!("{name}: {}", render_type(ty)))
        .collect::<Vec<_>>()
        .join(", ");
    format!("{}({args}) -> {}", sig.name, render_type(&sig.ty))
}

pub(super) fn render_pattern(pattern: &Pattern, lossy: bool) -> String {
    match pattern {
        Pattern::Ident(id) => ident_repr(id),
        Pattern::Table { ident, index } => {
            format!("{}[{}]", ident_repr(ident), render_expr_with(index, lossy))
        }
        Pattern::Tuple(ids) => format!(
            "({})",
            ids.iter().map(ident_repr).collect::<Vec<_>>().join(", ")
        ),
    }
}

pub(crate) fn render_expr(expr: &Expression) -> String {
    render_expr_with(expr, false)
}

/// See [`inline_oracle_rendered`] for what `lossy` drops.
pub(crate) fn render_expr_with(expr: &Expression, lossy: bool) -> String {
    // Follow package/game constants down to a literal or a theorem constant.
    let expr = resolve_const(expr);

    let joined = |exprs: &[Expression], sep: &str| {
        exprs
            .iter()
            .map(|e| render_expr_with(e, lossy))
            .collect::<Vec<_>>()
            .join(sep)
    };

    if lossy {
        match expr.kind() {
            ExpressionKind::Some(e) | ExpressionKind::Unwrap(e) => {
                return render_expr_with(e, lossy)
            }
            ExpressionKind::None(_) => return "\u{22a5}".to_string(),
            ExpressionKind::EmptyTable(_) => return "EmptyTable".to_string(),
            ExpressionKind::Not(e) => {
                if let ExpressionKind::Equals(exprs) = e.kind() {
                    if exprs.len() == 2 {
                        return format!(
                            "({} != {})",
                            render_expr_with(&exprs[0], lossy),
                            render_expr_with(&exprs[1], lossy)
                        );
                    }
                }
            }
            _ => {}
        }
    }

    match expr.kind() {
        ExpressionKind::Bot => "\u{22a5}".to_string(),
        ExpressionKind::Sample(ty) => format!("Sample({})", render_type(ty)),
        ExpressionKind::StringLiteral(s) => format!("{s:?}"),
        ExpressionKind::IntegerLiteral(i) => format!("{i}"),
        ExpressionKind::BooleanLiteral(s) => s.clone(),
        ExpressionKind::BitsLiteral(s, _) => s.clone(),
        ExpressionKind::Identifier(ident) => ident_repr(ident),
        ExpressionKind::EmptyTable(ty) => format!("EmptyTable({})", render_type(ty)),
        ExpressionKind::TableAccess(ident, index) => {
            format!("{}[{}]", ident_repr(ident), render_expr_with(index, lossy))
        }
        ExpressionKind::Tuple(exprs) => format!("({})", joined(exprs, ", ")),
        ExpressionKind::List(exprs) => format!("[{}]", joined(exprs, ", ")),
        ExpressionKind::Set(exprs) => format!("{{{}}}", joined(exprs, ", ")),
        ExpressionKind::Concat(exprs) => format!("concat({})", joined(exprs, ", ")),
        ExpressionKind::FnCall(ident, args) => {
            format!("{}({})", ident_repr(ident), joined(args, ", "))
        }
        ExpressionKind::None(_) => "None".to_string(),
        ExpressionKind::Some(e) => format!("Some({})", render_expr_with(e, lossy)),
        ExpressionKind::Unwrap(e) => format!("Unwrap({})", render_expr_with(e, lossy)),
        ExpressionKind::Not(e) => format!("not ({})", render_expr_with(e, lossy)),
        ExpressionKind::Neg(e) => format!("-({})", render_expr_with(e, lossy)),
        ExpressionKind::Inv(e) => format!("(1 / {})", render_expr_with(e, lossy)),
        ExpressionKind::Sum(e) => format!("sum({})", render_expr_with(e, lossy)),
        ExpressionKind::Prod(e) => format!("prod({})", render_expr_with(e, lossy)),
        ExpressionKind::Any(e) => format!("any({})", render_expr_with(e, lossy)),
        ExpressionKind::All(e) => format!("all({})", render_expr_with(e, lossy)),
        ExpressionKind::Union(e) => format!("union({})", render_expr_with(e, lossy)),
        ExpressionKind::Cut(e) => format!("cut({})", render_expr_with(e, lossy)),
        ExpressionKind::SetDiff(e) => format!("setdiff({})", render_expr_with(e, lossy)),
        ExpressionKind::Add(l, r) => format!(
            "({} + {})",
            render_expr_with(l, lossy),
            render_expr_with(r, lossy)
        ),
        ExpressionKind::Sub(l, r) => format!(
            "({} - {})",
            render_expr_with(l, lossy),
            render_expr_with(r, lossy)
        ),
        ExpressionKind::Mul(l, r) => format!(
            "({} * {})",
            render_expr_with(l, lossy),
            render_expr_with(r, lossy)
        ),
        ExpressionKind::Div(l, r) => format!(
            "({} / {})",
            render_expr_with(l, lossy),
            render_expr_with(r, lossy)
        ),
        ExpressionKind::Pow(l, r) => format!(
            "({} ^ {})",
            render_expr_with(l, lossy),
            render_expr_with(r, lossy)
        ),
        ExpressionKind::Mod(l, r) => format!(
            "({} % {})",
            render_expr_with(l, lossy),
            render_expr_with(r, lossy)
        ),
        ExpressionKind::LessThen(l, r) => format!(
            "({} < {})",
            render_expr_with(l, lossy),
            render_expr_with(r, lossy)
        ),
        ExpressionKind::GreaterThen(l, r) => format!(
            "({} > {})",
            render_expr_with(l, lossy),
            render_expr_with(r, lossy)
        ),
        ExpressionKind::LessThenEq(l, r) => format!(
            "({} <= {})",
            render_expr_with(l, lossy),
            render_expr_with(r, lossy)
        ),
        ExpressionKind::GreaterThenEq(l, r) => {
            format!(
                "({} >= {})",
                render_expr_with(l, lossy),
                render_expr_with(r, lossy)
            )
        }
        ExpressionKind::Equals(exprs) => format!("({})", joined(exprs, " == ")),
        ExpressionKind::And(exprs) => format!("({})", joined(exprs, " and ")),
        ExpressionKind::Or(exprs) => format!("({})", joined(exprs, " or ")),
        ExpressionKind::Xor(exprs) => format!("({})", joined(exprs, " xor ")),
    }
}

pub(super) fn render_type(ty: &Type) -> String {
    match ty.kind() {
        TypeKind::Boolean => "Bool".to_string(),
        TypeKind::Bits(cs) => format!("Bits({})", render_countspec(cs)),
        TypeKind::Maybe(t) => format!("Maybe({})", render_type(t)),
        TypeKind::Tuple(types) => format!(
            "({})",
            types.iter().map(render_type).collect::<Vec<_>>().join(", ")
        ),
        TypeKind::Table(key, value) => {
            format!("Table({}, {})", render_type(key), render_type(value))
        }
        TypeKind::Fn(args, ret) => format!(
            "fn {} -> {}",
            args.iter().map(render_type).collect::<Vec<_>>().join(", "),
            render_type(ret),
        ),
        _ => ty.to_string(),
    }
}

fn render_countspec(cs: &CountSpec) -> String {
    match cs {
        CountSpec::Any | CountSpec::Literal(_) => format!("{cs}"),
        CountSpec::Identifier(ident) => render_bare_ident(ident),
    }
}

/// A bare [`Identifier`] that is not wrapped in an [`ExpressionKind::Identifier`]
/// (a `Bits(n)` length, a `FnCall` callee): follow a const assignment if there
/// is one, otherwise print the name.
fn render_bare_ident(ident: &Identifier) -> String {
    let assignment = match ident {
        Identifier::PackageIdentifier(PackageIdentifier::Const(c)) => c.game_assignment.as_deref(),
        Identifier::GameIdentifier(GameIdentifier::Const(c)) => c.assigned_value.as_deref(),
        _ => None,
    };
    match assignment {
        Some(expr) => render_expr(expr),
        None => ident_repr(ident),
    }
}

/// Follows the chain of const-identifier assignments down to either a non-const
/// expression (usually a literal) or an identifier with no further assignment (a
/// theorem constant).
pub(super) fn resolve_const(expr: &Expression) -> &Expression {
    match expr.kind() {
        ExpressionKind::Identifier(Identifier::PackageIdentifier(PackageIdentifier::Const(c))) => {
            match &c.game_assignment {
                Some(inner) => resolve_const(inner),
                None => expr,
            }
        }
        ExpressionKind::Identifier(Identifier::GameIdentifier(GameIdentifier::Const(c))) => {
            match &c.assigned_value {
                Some(inner) => resolve_const(inner),
                None => expr,
            }
        }
        _ => expr,
    }
}

/// The display name of an identifier. Package state is qualified with its owning
/// package instance (`Instance.field`) since inlining brings identically-named
/// state from several instances into one block.
fn ident_repr(ident: &Identifier) -> String {
    match ident {
        Identifier::Generated(name, _) => name.clone(),

        Identifier::PackageIdentifier(PackageIdentifier::Const(c)) => c.name.clone(),
        Identifier::PackageIdentifier(PackageIdentifier::State(s)) => format!(
            "{}.{}",
            s.pkg_inst_name.as_deref().unwrap_or(&s.pkg_name),
            s.name
        ),
        Identifier::PackageIdentifier(PackageIdentifier::Local(l)) => l.name.clone(),
        Identifier::PackageIdentifier(PackageIdentifier::OracleArg(a)) => a.name.clone(),
        Identifier::PackageIdentifier(PackageIdentifier::OracleImport(o)) => o.name.clone(),
        Identifier::PackageIdentifier(PackageIdentifier::ImportsLoopVar(l)) => l.name.clone(),
        Identifier::PackageIdentifier(PackageIdentifier::CodeLoopVar(l)) => l.name.clone(),

        Identifier::GameIdentifier(GameIdentifier::Const(c)) => c.name.clone(),
        Identifier::GameIdentifier(GameIdentifier::LoopVar(l)) => l.name.clone(),

        Identifier::TheoremIdentifier(TheoremIdentifier::Const(c)) => c.name.clone(),
        Identifier::TheoremIdentifier(TheoremIdentifier::LoopVar(l)) => l.name.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::project::Project as _;
    use crate::transforms::{theorem_transforms::DebugTransform, TheoremTransform};

    /// Loads `dir`, runs [`DebugTransform`], and hands `f` the transformed
    /// theorem.
    fn with_debug_theorem(dir: &str, theorem_name: &str, f: impl FnOnce(&crate::theorem::Theorem)) {
        let files = crate::project::DirectoryFiles::load(std::path::Path::new(dir)).unwrap();
        let project =
            crate::project::DirectoryProject::load(std::path::PathBuf::from(dir), &files).unwrap();
        let theorem = project.get_theorem(theorem_name).unwrap();
        let (theorem, _aux) = DebugTransform.transform_theorem(theorem).unwrap();
        f(&theorem);
    }

    /// Every `InlStmt`'s label, in traversal order (asserts contribute only their
    /// `Branch` label; the synthetic abort under an assert is skipped).
    fn collect_labels(block: &InlBlock, out: &mut Vec<Label>) {
        for stmt in &block.0 {
            match stmt {
                InlStmt::Assign { label, .. }
                | InlStmt::Sample { label, .. }
                | InlStmt::Unwrap { label, .. }
                | InlStmt::OpenCall { label, .. }
                | InlStmt::Return { label, .. }
                | InlStmt::Abort { label } => out.push(*label),
                InlStmt::Branch {
                    label,
                    then,
                    els,
                    is_assert,
                    ..
                } => {
                    out.push(*label);
                    if !is_assert {
                        collect_labels(then, out);
                        collect_labels(els, out);
                    }
                }
                InlStmt::Call { label, body, .. } => {
                    out.push(*label);
                    collect_labels(body, out);
                }
            }
        }
    }

    fn find_call(block: &InlBlock) -> Option<&InlStmt> {
        for stmt in &block.0 {
            match stmt {
                InlStmt::Call { .. } => return Some(stmt),
                InlStmt::Branch { then, els, .. } => {
                    if let Some(c) = find_call(then).or_else(|| find_call(els)) {
                        return Some(c);
                    }
                }
                _ => {}
            }
        }
        None
    }

    #[test]
    fn hello_world_labels_are_distinct_lines_and_sites_are_1to1() {
        with_debug_theorem("example-projects/hello-world", "Proof", |theorem| {
            let gi = theorem.find_game_instance("small_composition").unwrap();
            let inl = inline_oracle(gi, "UsefulOracle").unwrap();

            let n_lines = inl.listing.text.lines().count();
            let mut labels = Vec::new();
            collect_labels(&inl.body, &mut labels);

            // every label indexes a real, distinct line
            let mut sorted = labels.clone();
            sorted.sort_unstable();
            sorted.dedup();
            assert_eq!(
                sorted.len(),
                labels.len(),
                "labels are not distinct: {labels:?}"
            );
            for l in &labels {
                assert!(
                    *l >= 1 && *l <= n_lines,
                    "label {l} out of range 1..={n_lines}"
                );
            }

            // every site key is used by exactly one InlStmt (no asserts here)
            let site_keys: Vec<Label> = inl.listing.sites.keys().copied().collect();
            let mut label_set = labels.clone();
            label_set.sort_unstable();
            assert_eq!(
                site_keys, label_set,
                "sites keys and InlStmt labels disagree"
            );
        });
    }

    #[test]
    fn hello_world_medium_inlines_a_nested_call() {
        with_debug_theorem("example-projects/hello-world", "Proof", |theorem| {
            let gi = theorem.find_game_instance("medium_composition").unwrap();
            let inl = inline_oracle(gi, "UsefulOracle").unwrap();
            let call = find_call(&inl.body).expect("Fwd.UsefulOracle invokes Rand.UsefulOracle");
            match call {
                InlStmt::Call { frame, body, .. } => {
                    assert!(!body.0.is_empty());
                    assert_eq!(frame.pkg_inst_name, "rand");
                }
                _ => unreachable!(),
            }
        });
    }

    #[test]
    fn splitinvoke_call_body_is_nested_and_in_callee_instance() {
        with_debug_theorem(
            "test-projects/test-splitinvoke",
            "SplitInvokeProof",
            |theorem| {
                let gi = theorem.find_game_instance("game_split").unwrap();
                let inl = inline_oracle(gi, "Query").unwrap();
                let call = find_call(&inl.body).expect("Client.Query invokes Pair.GetPair");
                match call {
                    InlStmt::Call {
                        frame, body, bind, ..
                    } => {
                        assert!(
                            !body.0.is_empty(),
                            "callee body must be nested and non-empty"
                        );
                        assert_eq!(frame.pkg_inst_name, "pair");
                        assert!(bind.is_some());
                    }
                    _ => unreachable!(),
                }
            },
        );
    }

    #[test]
    fn loopunroll_has_no_loops_and_is_stable() {
        with_debug_theorem("test-projects/test-loopunroll", "Eq", |theorem| {
            let gi = theorem.find_game_instance("B").unwrap();
            let a = inline_oracle(gi, "Test").unwrap();
            let b = inline_oracle(gi, "Test").unwrap();
            // The IR has no loop construct at all, so "no loops" is structural;
            // what we check is that the unrolled body rendered stably.
            assert_eq!(
                a.listing.text, b.listing.text,
                "listing must be byte-stable"
            );
            assert!(a.listing.text.contains("result"));
        });
    }

    #[test]
    fn kem_dem_pkenc_has_assert_and_unwrap() {
        with_debug_theorem(
            "example-projects/kem-dem/kem-dem-cca-ssp",
            "kem_dem_cca_ssp",
            |theorem| {
                let gi = theorem.find_game_instance("Game_MON_CCA_PKE").unwrap();
                let inl = inline_oracle(gi, "PKENC").unwrap();

                let mut asserts = 0usize;
                let mut unwraps = 0usize;
                fn walk(block: &InlBlock, asserts: &mut usize, unwraps: &mut usize) {
                    for stmt in &block.0 {
                        match stmt {
                            InlStmt::Branch {
                                then,
                                els,
                                is_assert,
                                ..
                            } => {
                                if *is_assert {
                                    *asserts += 1;
                                    assert_eq!(els.0.len(), 1);
                                    assert!(matches!(els.0[0], InlStmt::Abort { .. }));
                                }
                                walk(then, asserts, unwraps);
                                walk(els, asserts, unwraps);
                            }
                            InlStmt::Unwrap { .. } => *unwraps += 1,
                            InlStmt::Call { body, .. } => walk(body, asserts, unwraps),
                            _ => {}
                        }
                    }
                }
                walk(&inl.body, &mut asserts, &mut unwraps);
                assert!(asserts >= 2, "PKENC has two `assert`s at the top");
                assert!(unwraps >= 1, "PKENC unwraps `pk` before invoking ENC");
            },
        );
    }

    /// Story 16 §4 regression: a plain `domino inline` (no `--easycrypt`) runs
    /// [`DebugTransform`], which never runs `easycryptify`, so an `assert` in
    /// the source still renders as `assert (…);` in the Domino listing.
    #[test]
    fn plain_domino_listing_still_renders_assert() {
        with_debug_theorem(
            "example-projects/kem-dem/kem-dem-cca-ssp",
            "kem_dem_cca_ssp",
            |theorem| {
                let gi = theorem.find_game_instance("Game_MON_CCA_PKE").unwrap();
                let inl = inline_oracle(gi, "PKENC").unwrap();
                assert!(
                    inl.listing.text.contains("assert ("),
                    "the Domino listing must keep `assert`:\n{}",
                    inl.listing.text
                );
                assert!(inl
                    .listing
                    .sites
                    .values()
                    .any(|site| site.kind == SiteKind::Assert));
            },
        );
    }

    /// The same oracle through [`EasyCryptTransform`] — the view stories 08/09
    /// will select with `--easycrypt` — has no `assert` left: EasyCrypt has
    /// none, and `easycryptify` turned each into an `if`. The two listings
    /// differ by construction (the transform), not by a flag in the IR.
    #[test]
    fn easycrypt_transform_listing_has_no_assert() {
        use crate::transforms::theorem_transforms::EasyCryptTransform;
        let dir = "example-projects/kem-dem/kem-dem-cca-ssp";
        let files = crate::project::DirectoryFiles::load(std::path::Path::new(dir)).unwrap();
        let project =
            crate::project::DirectoryProject::load(std::path::PathBuf::from(dir), &files).unwrap();
        let theorem = project.get_theorem("kem_dem_cca_ssp").unwrap();
        let (theorem, _aux) = EasyCryptTransform.transform_theorem(theorem).unwrap();
        let gi = theorem.find_game_instance("Game_MON_CCA_PKE").unwrap();
        let inl = inline_oracle(gi, "PKENC").unwrap();
        assert!(
            !inl.listing.text.contains("assert ("),
            "{}",
            inl.listing.text
        );
        assert!(!inl.listing.text.contains("abort;"), "{}", inl.listing.text);
    }

    #[test]
    fn snapshot_hello_world_small_useful_oracle() {
        with_debug_theorem("example-projects/hello-world", "Proof", |theorem| {
            let gi = theorem.find_game_instance("small_composition").unwrap();
            let inl = inline_oracle(gi, "UsefulOracle").unwrap();
            let expected = "\
// game instance: small_composition   (package instance: rand, package: Rand)
UsefulOracle() -> (Integer, Bits(n)) {
    rand.ctr <- (rand.ctr + 1);
    rand <-$ Bits(n) sample-name samplepoint;
    return (rand.ctr, rand);
}
";
            assert_eq!(inl.listing.text, expected);
        });
    }
}
