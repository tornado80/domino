use miette::Diagnostic;
use thiserror::Error;

use super::EquivalenceContext;
use crate::expressions::ExpressionKind;
use crate::package::Export;
use crate::packageinstance::PackageInstance;
use crate::packageinstance::{
    full_inst_type_mapping, game_inst_type_mapping_vec, pkg_inst_type_mapping_vec,
};
use crate::theorem::GameInstance;
use crate::transforms::samplify::SampleInfo;
use crate::types::TypeKind;
use crate::util::smtparser::SmtParser;
use crate::writers::smt::contexts::GameInstanceContext;
use crate::writers::smt::exprs::SmtExpr;
use crate::writers::smt::exprs::SmtLet;
use crate::writers::smt::patterns;
use crate::writers::smt::patterns::datastructures::DatastructurePattern;
use crate::writers::smt::patterns::functions::FunctionPattern;

use crate::gamehops::equivalence::error::{Error, Result};
use itertools::Itertools;

#[derive(Error, Diagnostic, Debug)]
#[error("custom smt in invariant file:\n{expr}")]
#[diagnostic(code(domino::theorem::custom_smt), severity(Warning))]
pub struct CustomSmtWarning {
    pub expr: SmtExpr,
}

thread_local! {
    /// Set while [`without_custom_smt_warning`] runs.
    static QUIET: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Runs `f` without the custom-SMT warning: for loading invariant files again whose first load
/// has warned already (the fingerprint of a saved joint tree, ADR 0008).
pub fn without_custom_smt_warning<T>(f: impl FnOnce() -> T) -> T {
    let before = QUIET.with(|q| q.replace(true));
    let out = f();
    QUIET.with(|q| q.set(before));
    out
}

#[derive(Debug, Clone)]
pub enum SmtStatementKind {
    StateRelation {
        name: String,
    },
    GeneralRelation {
        name: String,
        oracle: String,
    },
    PackageInvariant {
        name: String,
        package: String,
        /// The game instance whose state holds the package. `None` when the package is checked
        /// on its own (`domino prove --package`): the claim then names only the package.
        game: Option<String>,
    },
    GameInvariant {
        name: String,
        game: String,
    },
    /// A `define-game-invariant` that reads the state of the listed package instances only.
    SubGameInvariant {
        name: String,
        game: String,
        packages: Vec<String>,
    },
    Function {
        name: String,
    },
    Other,
}

impl SmtStatementKind {
    pub fn name(&self) -> String {
        match self {
            SmtStatementKind::StateRelation { name } | SmtStatementKind::Function { name } => {
                name.clone()
            }
            SmtStatementKind::GeneralRelation { name, oracle } => {
                format!("general-relation!{name}!{oracle}!")
            }
            SmtStatementKind::GameInvariant { name, game } => {
                crate::writers::smt::contexts::game_invariant_claim_name(name, game)
            }
            SmtStatementKind::SubGameInvariant {
                name,
                game,
                packages,
            } => {
                let packages = packages.iter().join("-");
                format!("subgame-invariant!{name}!{game}!{packages}!")
            }
            SmtStatementKind::PackageInvariant {
                name,
                package,
                game,
            } => crate::writers::smt::contexts::package_invariant_claim_name(
                name,
                game.as_deref(),
                package,
            ),
            SmtStatementKind::Other => String::new(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct SmtStmt {
    pub kind: SmtStatementKind,
    pub expr: SmtExpr,
}

/* The generic SMT Parser expects to be able to convert Expr:s into
 * Stmt:s. This happens when a top-level smt expression is not one of
 * the statement types (i.e. a macro or a define-fun) -- because the
 * smt parser deals with Stmt:s on its toplevel.
 *
 * At the same time, this is exactly when we want to loudly warn about
 * custom smt code within the user provided smt files.
 *
 * This error message inside the conversion function achieves exactly
 * what we want -- but clearly a cleaner solution would be welcome
 */
impl From<SmtExpr> for SmtStmt {
    fn from(value: SmtExpr) -> Self {
        if !QUIET.with(|q| q.get()) {
            eprintln!(
                "{:?}",
                miette::Report::new(CustomSmtWarning {
                    expr: value.clone()
                })
            );
        }

        SmtStmt {
            kind: SmtStatementKind::Other,
            expr: value,
        }
    }
}

struct SmtRewrite<'a> {
    /// Absent when rewriting the invariant of a package on its own, i.e. outside of an
    /// equivalence. Definitions that talk about two games are then rejected.
    context: Option<&'a EquivalenceContext<'a>>,
    package: Option<&'a PackageInstance>,
    game: Option<&'a GameInstance>,
    content: Vec<SmtStmt>,
    /// Maps the sort of a type parameter to the sort it is instantiated with, for the sorts
    /// that the quantifiers of the invariant file name.
    type_mapping: Vec<(SmtExpr, SmtExpr)>,
}

impl<'a> SmtRewrite<'a> {
    fn new(context: &'a EquivalenceContext) -> Self {
        Self {
            context: Some(context),
            package: None,
            game: None,
            content: Vec::new(),
            type_mapping: Vec::new(),
        }
    }

    fn new_with_game(context: &'a EquivalenceContext, game: &'a GameInstance) -> Self {
        Self {
            context: Some(context),
            package: None,
            game: Some(game),
            content: Vec::new(),
            type_mapping: game_type_mapping(game),
        }
    }

    fn new_with_package(
        context: &'a EquivalenceContext,
        game: &'a GameInstance,
        package: &'a PackageInstance,
    ) -> Self {
        Self {
            context: Some(context),
            package: Some(package),
            game: Some(game),
            content: Vec::new(),
            type_mapping: package_type_mapping(game, package),
        }
    }

    fn new_standalone_package(game: &'a GameInstance, package: &'a PackageInstance) -> Self {
        Self {
            context: None,
            package: Some(package),
            game: Some(game),
            content: Vec::new(),
            type_mapping: package_type_mapping(game, package),
        }
    }

    /// The equivalence we are rewriting for, or an error if we are rewriting a package invariant
    /// on its own.
    fn context(&self, defn: &str) -> Result<&'a EquivalenceContext<'a>> {
        self.context
            .ok_or_else(|| Error::RewriteNeedsEquivalenceContext {
                defn: defn.to_string(),
            })
    }
}

/// The sort of each type parameter of `game`, mapped to the sort it is instantiated with.
fn game_type_mapping(game: &GameInstance) -> Vec<(SmtExpr, SmtExpr)> {
    game_inst_type_mapping_vec(&game.types)
        .into_iter()
        .map(|(ty1, ty2)| (ty1.into(), ty2.into()))
        .collect()
}

/// As [`game_type_mapping`], for the type parameters of `package` inside `game`.
fn package_type_mapping(game: &GameInstance, package: &PackageInstance) -> Vec<(SmtExpr, SmtExpr)> {
    let game_mapping = game_inst_type_mapping_vec(&game.types);
    let package_mapping = pkg_inst_type_mapping_vec(&package.types);
    full_inst_type_mapping(&package_mapping, &game_mapping)
        .map(|(ty1, ty2)| (ty1.into(), ty2.into()))
        .collect()
}

/// Replaces each sort of `type_mapping` in `expr` by the sort it maps to.
fn rewrite_type(type_mapping: &[(SmtExpr, SmtExpr)], expr: SmtExpr) -> SmtExpr {
    match expr {
        SmtExpr::Atom(_) => type_mapping
            .iter()
            .find(|(orig, _)| orig == &expr)
            .map(|(_, repl)| repl.clone())
            .unwrap_or(expr),
        SmtExpr::List(list) => SmtExpr::List(
            list.into_iter()
                .map(|expr| rewrite_type(type_mapping, expr))
                .collect(),
        ),
        SmtExpr::Comment(_) => expr,
    }
}

/// Rewrites the sorts of the bound variables of a `forall` or `exists` list; returns any other
/// list as it is.
fn rewrite_quantifier_sorts(type_mapping: &[(SmtExpr, SmtExpr)], content: Vec<SmtExpr>) -> SmtExpr {
    let quantified = match content.as_slice() {
        [binder, SmtExpr::List(quantified), _, ..]
            if *binder == "forall".into() || *binder == "exists".into() =>
        {
            quantified
        }
        _ => return SmtExpr::List(content),
    };
    let quantified = quantified
        .iter()
        .map(|binding| match binding {
            SmtExpr::List(pair) if pair.len() == 2 => SmtExpr::List(vec![
                pair[0].clone(),
                rewrite_type(type_mapping, pair[1].clone()),
            ]),
            other => other.clone(),
        })
        .collect();
    let mut new_content = vec![content[0].clone(), SmtExpr::List(quantified)];
    new_content.extend(content[2..].iter().cloned());
    SmtExpr::List(new_content)
}

fn rewrite_functions(rules: &[(SmtExpr, SmtExpr)], expr: SmtExpr) -> SmtExpr {
    match expr {
        SmtExpr::Atom(_) => {
            if let Some(replacement) = rules.iter().find_map(|(from, to)| {
                if &expr == from {
                    Some(to.clone())
                } else {
                    None
                }
            }) {
                replacement
            } else {
                expr
            }
        }
        SmtExpr::Comment(_) => expr,
        SmtExpr::List(list) => SmtExpr::List(
            list.into_iter()
                .map(|expr| rewrite_functions(rules, expr))
                .collect(),
        ),
    }
}

fn generate_func_aliases_game<'a>(
    game: &'a GameInstance,
    prefix: String,
) -> impl Iterator<Item = (SmtExpr, SmtExpr)> + use<'a> {
    game.game
        .pkgs
        .iter()
        .flat_map({
            let prefix = prefix.clone();
            move |pkg| generate_func_aliases_package(pkg, format!("{prefix}.{}", pkg.name))
        })
        .chain(game.consts.iter().filter_map(move |(ident, expr)| {
            if matches!(ident.ty.kind(), TypeKind::Fn(_, _)) {
                if let ExpressionKind::Identifier(thm_ident) = expr.kind() {
                    let func_name = thm_ident.as_theorem_identifier().unwrap().ident_ref();
                    Some((
                        format!("{}.{}", prefix, ident.name).into(),
                        format!("<<func-{func_name}>>").into(),
                    ))
                } else {
                    unreachable!("The only expressions producing a function are identifiers");
                }
            } else {
                None
            }
        }))
}

fn generate_func_aliases_package<'a>(
    pkg: &'a PackageInstance,
    prefix: String,
) -> impl Iterator<Item = (SmtExpr, SmtExpr)> + use<'a> {
    pkg.params.iter().filter_map(move |(ident, expr)| {
        if matches!(ident.ty.kind(), TypeKind::Fn(_, _)) {
            if let ExpressionKind::Identifier(thm_ident) = expr.kind() {
                let func_name = thm_ident.as_theorem_identifier().unwrap().ident_ref();
                Some((
                    format!("{}.{}", prefix, ident.name).into(),
                    format!("<<func-{func_name}>>").into(),
                ))
            } else {
                unreachable!("The only expressions producing a function are identifiers");
            }
        } else {
            None
        }
    })
}

fn gen_returnbinding(
    game: &GameInstance,
    return_value: &str,
    export: &Export,
) -> Vec<(String, SmtExpr)> {
    let pkginst = &game.game().pkgs[export.to()];
    let pattern = patterns::ReturnPattern {
        game_name: &game.game().name,
        game_params: &game.consts,
        game_types: &game.types,
        pkg_name: &pkginst.pkg.name,
        pkg_params: &pkginst.params,
        pkg_types: &pkginst.types,
        oracle_name: &export.sig().name,
    };
    let spec = pattern.datastructure_spec(&export.sig().ty);
    let (_, selectors) = &spec.0[0];

    selectors
        .iter()
        .map(|sel| match sel {
            patterns::ReturnSelector::GameState => (
                format!("{return_value}.state"),
                (pattern.selector_name(sel), return_value).into(),
            ),
            patterns::ReturnSelector::ReturnValueOrAbort { .. } => (
                format!("{return_value}.value"),
                (pattern.selector_name(sel), return_value).into(),
            ),
        })
        .collect()
}

/// The `let` bindings of the package states and the consts of `game`. With `limit`, only the
/// states of the listed package instances are bound.
fn gen_pkgbinding(
    game: &GameInstance,
    game_state: &str,
    limit: Option<&[String]>,
) -> Vec<(String, SmtExpr)> {
    let state_pattern = patterns::GameStatePattern {
        game_name: game.game_name(),
        params: &game.consts,
        types: &game.types,
    };
    let state_info = patterns::GameStateDeclareInfo {
        game_inst: game,
        sample_info: &SampleInfo::default(),
    };

    let state_spec = state_pattern.datastructure_spec(&state_info);
    let (_, state_selectors) = &state_spec.0[0];

    let const_pattern = patterns::GameConstsPattern {
        game_name: game.game_name(),
        params: &game.consts,
        types: &game.types,
    };
    let const_spec = const_pattern.datastructure_spec(&game.game);

    let (_, const_selectors) = &const_spec.0[0];
    let game_consts = format!("<<game-consts-{}>>", game.name());

    state_selectors
        .iter()
        .filter_map(|sel| match sel {
            patterns::GameStateSelector::Randomness { .. } => None,
            patterns::GameStateSelector::PackageInstance { pkg_inst_name, .. } => limit
                .is_none_or(|limit| limit.iter().any(|pkg| pkg == pkg_inst_name))
                .then(|| {
                    (
                        format!("{game_state}.{pkg_inst_name}"),
                        (state_pattern.selector_name(sel), game_state).into(),
                    )
                }),
        })
        .chain(const_selectors.iter().map(|sel| {
            let varname = sel.name;
            (
                format!("{game_state}.{varname}"),
                (const_pattern.selector_name(sel), game_consts.clone()).into(),
            )
        }))
        .collect()
}

fn gen_varbinding(
    package: &PackageInstance,
    game: &GameInstance,
    package_state: &str,
) -> Vec<(String, SmtExpr)> {
    let state_pattern = patterns::PackageStatePattern {
        pkg_name: package.pkg_name(),
        params: &package.params,
        types: &package.types,
    };

    let state_spec = state_pattern.datastructure_spec(&package.pkg);
    let (_, state_selectors) = &state_spec.0[0];

    let const_pattern = patterns::PackageConstsPattern {
        pkg_name: package.pkg_name(),
        params: &package.params,
        types: &package.types,
    };
    let const_spec = const_pattern.datastructure_spec(&package.pkg);

    let (_, const_selectors) = &const_spec.0[0];

    let pkg_consts = patterns::const_mapping::PackageConstMappingFunction {
        game_name: game.game_name(),
        game_params: &game.consts,
        game_types: &game.types,
        pkg_name: package.pkg_name(),
        pkg_inst_name: package.name(),
        params: &package.params,
        types: &package.types,
    }
    .call(&[format!("<<game-consts-{}>>", game.name()).into()])
    .unwrap();

    state_selectors
        .iter()
        .map(|sel| {
            let varname = sel.name;
            (
                format!("{package_state}.{varname}"),
                (state_pattern.selector_name(sel), package_state).into(),
            )
        })
        .chain(const_selectors.iter().map(|sel| {
            let varname = sel.name;
            (
                format!("{package_state}.{varname}"),
                (const_pattern.selector_name(sel), pkg_consts.clone()).into(),
            )
        }))
        .collect()
}

impl SmtRewrite<'_> {
    fn equivalence_name(&self) -> String {
        match self.context {
            Some(context) => format!(
                "{} = {}",
                context.equivalence().left_name,
                context.equivalence().right_name
            ),
            None => "package invariant".to_string(),
        }
    }
}

impl SmtRewrite<'_> {
    /// A plain `define-fun` of the equivalence's invariant file that takes the left and the
    /// right game state and returns `Bool` declares a state relation (the form before
    /// `define-state-relation`). The shape of the declaration decides, never the name.
    fn is_legacy_state_relation(&self, args: &[SmtExpr], ty: &str) -> bool {
        if self.game.is_some() || self.package.is_some() || ty != "Bool" {
            return false;
        }
        let [SmtExpr::List(left), SmtExpr::List(right)] = args else {
            return false;
        };
        let (Some(left_sort), Some(right_sort)) = (left.get(1), right.get(1)) else {
            return false;
        };
        let Some(context) = self.context else {
            return false;
        };
        let state_sort = |game_inst_name: &str| {
            let game_inst = context
                .theorem()
                .find_game_instance(game_inst_name)
                .unwrap();
            let pattern = patterns::GameStatePattern {
                game_name: game_inst.game_name(),
                params: &game_inst.consts,
                types: &game_inst.types,
            };
            SmtExpr::from(pattern.sort_name()).to_string()
        };
        let equivalence = context.equivalence();
        left.len() == 2
            && right.len() == 2
            && left_sort.to_string() == state_sort(equivalence.left_name())
            && right_sort.to_string() == state_sort(equivalence.right_name())
    }
}

/// The `define-fun` of a game invariant of `game` named `fun_name`. With `packages`, the body
/// sees the state of those package instances only (a subgame invariant).
fn game_invariant_definition(
    game: &GameInstance,
    fun_name: &str,
    body: SmtExpr,
    packages: Option<&[String]>,
) -> SmtExpr {
    let func_aliases: Vec<_> = generate_func_aliases_game(game, "game".to_string()).collect();

    // the game state sort and the package state selectors do not depend on the samples
    let no_samples = SampleInfo::default();
    let gamestate_context = GameInstanceContext::new(game, &no_samples);
    let gamestate_sort = gamestate_context
        .datastructure_game_state_pattern()
        .sort_name();

    let in_subgame = |pkg_inst_name: &str| {
        packages.is_none_or(|packages| packages.iter().any(|p| p == pkg_inst_name))
    };
    let pkgbindings = gen_pkgbinding(game, "game", packages);
    let varbindings: Vec<_> = game
        .game
        .pkgs
        .iter()
        .filter(|pkg| in_subgame(pkg.name()))
        .flat_map(|pkg| gen_varbinding(pkg, game, &format!("game.{}", pkg.name)))
        .collect();

    let bindvars = SmtLet {
        bindings: varbindings,
        body: rewrite_functions(&func_aliases, body),
    };

    let bindpackages: SmtExpr = SmtLet {
        bindings: pkgbindings,
        body: bindvars,
    }
    .into();

    (
        "define-fun",
        fun_name,
        vec![(
            SmtExpr::Atom("game".to_string()),
            SmtExpr::Atom(gamestate_sort),
        )
            .into()],
        "Bool",
        bindpackages,
    )
        .into()
}

impl SmtParser<Error> for SmtRewrite<'_> {
    type Expr = SmtExpr;
    type Stmt = SmtStmt;

    fn handle_atom(&mut self, content: &str) -> Result<SmtExpr> {
        Ok(SmtExpr::Atom(content.to_string()))
    }

    fn handle_list(&mut self, content: Vec<SmtExpr>) -> Result<SmtExpr> {
        Ok(rewrite_quantifier_sorts(&self.type_mapping, content))
    }

    fn handle_sexp(&mut self, parsed: SmtStmt) -> Result<()> {
        self.content.push(parsed);
        Ok(())
    }

    fn handle_definefun(
        &mut self,
        funname: &str,
        args: Vec<SmtExpr>,
        ty: &str,
        body: SmtExpr,
    ) -> Result<SmtStmt> {
        let kind = if self.is_legacy_state_relation(&args, ty) {
            SmtStatementKind::StateRelation {
                name: funname.to_string(),
            }
        } else {
            SmtStatementKind::Function {
                name: funname.to_string(),
            }
        };
        let expr = ("define-fun", funname, args, ty, body).into();

        Ok(SmtStmt { kind, expr })
    }

    fn handle_define_game_invariant(&mut self, invname: &str, body: SmtExpr) -> Result<SmtStmt> {
        let Some(game) = self.game else {
            return Err(Error::RewriteNeedsGameContext {
                defn: format!("(define-game-invariant {body})"),
            });
        };
        let kind = SmtStatementKind::GameInvariant {
            name: invname.to_string(),
            game: game.name().to_string(),
        };
        let expr = game_invariant_definition(game, &kind.name(), body, None);
        Ok(SmtStmt { kind, expr })
    }

    fn handle_define_subgame_invariant(
        &mut self,
        invname: &str,
        packages: Vec<SmtExpr>,
        body: SmtExpr,
    ) -> Result<SmtStmt> {
        let packages: Vec<_> = packages.iter().map(ToString::to_string).collect();
        let Some(game) = self.game else {
            return Err(Error::RewriteNeedsGameContext {
                defn: format!(
                    "(define-game-invariant {invname} packages ({}) {body})",
                    packages.join(" ")
                ),
            });
        };
        let kind = SmtStatementKind::SubGameInvariant {
            name: invname.to_string(),
            game: game.name().to_string(),
            packages: packages.clone(),
        };
        let expr = game_invariant_definition(game, &kind.name(), body, Some(&packages));
        Ok(SmtStmt { kind, expr })
    }

    fn handle_define_package_invariant(&mut self, invname: &str, body: SmtExpr) -> Result<SmtStmt> {
        let (Some(game), Some(package)) = (self.game, self.package) else {
            return Err(Error::RewriteNeedsPackageContext {
                defn: format!("(define-package-invariant {body})"),
            });
        };

        let func_aliases: Vec<_> =
            generate_func_aliases_package(package, "pkg".to_string()).collect();

        // the game state sort and the package state selectors do not depend on the samples
        let no_samples = SampleInfo::default();
        let gamestate_context = GameInstanceContext::new(game, &no_samples);
        let gamestate_pattern = gamestate_context.datastructure_game_state_pattern();
        let gamestate_sort = gamestate_pattern.sort_name();

        let varbindings = gen_varbinding(package, game, "pkg");
        let bindvars = SmtLet {
            bindings: varbindings,
            body: rewrite_functions(&func_aliases, body),
        };
        let bindpkg: SmtExpr = SmtLet {
            bindings: vec![(
                "pkg".to_string(),
                gamestate_context
                    .smt_access_gamestate_pkgstate("game", package.name())
                    .unwrap(),
            )],
            body: bindvars,
        }
        .into();

        let kind = SmtStatementKind::PackageInvariant {
            name: invname.to_string(),
            package: package.name().to_string(),
            game: self.context.map(|_| game.name().to_string()),
        };

        let expr = (
            "define-fun",
            &kind.name(),
            vec![(
                SmtExpr::Atom("game".to_string()),
                SmtExpr::Atom(gamestate_sort),
            )
                .into()],
            "Bool",
            bindpkg,
        )
            .into();

        Ok(SmtStmt { kind, expr })
    }

    fn handle_define_state_relation(
        &mut self,
        funname: &str,
        args: Vec<SmtExpr>,
        body: SmtExpr,
    ) -> Result<SmtStmt> {
        let context = self.context("define-state-relation")?;
        let left_game_inst = context
            .theorem()
            .find_game_instance(&context.equivalence().left_name)
            .unwrap();
        let right_game_inst = context
            .theorem()
            .find_game_instance(&context.equivalence().right_name)
            .unwrap();
        let left_game_state_pattern = patterns::GameStatePattern {
            game_name: left_game_inst.game_name(),
            params: &left_game_inst.consts,
            types: &left_game_inst.types,
        };
        let right_game_state_pattern = patterns::GameStatePattern {
            game_name: right_game_inst.game_name(),
            params: &right_game_inst.consts,
            types: &right_game_inst.types,
        };

        let [left_arg, right_arg] = &args[..] else {
            return Err(Error::IncorrectNumberOfArguments {
                argument: format!(
                    "({})",
                    args.iter().map(|sexpr| format!("{sexpr}")).join(" ")
                ),
                expected: "2".to_string(),
                equivalence: self.equivalence_name(),
            });
        };
        let SmtExpr::Atom(left_arg_name) = left_arg else {
            return Err(Error::IncorrectArgument {
                argument: format!("{left_arg}",),
                equivalence: self.equivalence_name(),
            });
        };
        let SmtExpr::Atom(right_arg_name) = right_arg else {
            return Err(Error::IncorrectArgument {
                argument: format!("{right_arg}",),
                equivalence: self.equivalence_name(),
            });
        };

        let func_aliases: Vec<_> =
            generate_func_aliases_game(left_game_inst, left_arg_name.to_string())
                .chain(generate_func_aliases_game(
                    right_game_inst,
                    right_arg_name.to_string(),
                ))
                .collect();

        let mut pkgbindings = Vec::new();
        pkgbindings.extend(gen_pkgbinding(left_game_inst, left_arg_name, None));
        pkgbindings.extend(gen_pkgbinding(right_game_inst, right_arg_name, None));

        let mut varbindings = Vec::new();
        varbindings.extend(left_game_inst.game.pkgs.iter().flat_map(|pkg| {
            gen_varbinding(
                pkg,
                left_game_inst,
                &format!("{left_arg_name}.{}", pkg.name),
            )
        }));
        varbindings.extend(right_game_inst.game.pkgs.iter().flat_map(|pkg| {
            gen_varbinding(
                pkg,
                right_game_inst,
                &format!("{right_arg_name}.{}", pkg.name),
            )
        }));

        let bindvars = SmtLet {
            bindings: varbindings,
            body: rewrite_functions(&func_aliases, body),
        };

        let bindpackages: SmtExpr = SmtLet {
            bindings: pkgbindings,
            body: bindvars,
        }
        .into();
        let expr = (
            "define-fun",
            funname,
            vec![
                (left_arg_name.clone(), left_game_state_pattern.sort_name()).into(),
                (right_arg_name.clone(), right_game_state_pattern.sort_name()).into(),
            ],
            "Bool",
            bindpackages,
        )
            .into();

        Ok(SmtStmt {
            kind: SmtStatementKind::StateRelation {
                name: funname.to_string(),
            },
            expr,
        })
    }

    fn handle_define_lemma(
        &mut self,
        lemma_name: &str,
        oracle_name: &str,
        args: Vec<SmtExpr>,
        body: SmtExpr,
    ) -> Result<SmtStmt> {
        let context = self.context("define-lemma")?;
        let left_game_inst = context
            .theorem()
            .find_game_instance(&context.equivalence().left_name)
            .unwrap();
        let right_game_inst = context
            .theorem()
            .find_game_instance(&context.equivalence().right_name)
            .unwrap();
        let left_game_state_pattern = patterns::GameStatePattern {
            game_name: left_game_inst.game_name(),
            params: &left_game_inst.consts,
            types: &left_game_inst.types,
        };
        let right_game_state_pattern = patterns::GameStatePattern {
            game_name: right_game_inst.game_name(),
            params: &right_game_inst.consts,
            types: &right_game_inst.types,
        };

        let Some(left_oracle_export) = left_game_inst
            .game()
            .exports
            .iter()
            .find(|export| export.name() == oracle_name)
        else {
            return Err(Error::UnknownLemmaName {
                lemma_name: lemma_name.to_string(),
                oracle_name: oracle_name.to_string(),
            });
        };
        let left_oracle_return_pattern = patterns::ReturnPattern {
            game_name: left_game_inst.game_name(),
            game_params: &left_game_inst.consts,
            game_types: &left_game_inst.types,
            pkg_name: &left_game_inst.game.pkgs[left_oracle_export.to()].pkg.name,
            pkg_params: &left_game_inst.game.pkgs[left_oracle_export.to()].params,
            pkg_types: &left_game_inst.game.pkgs[left_oracle_export.to()].types,
            oracle_name: &left_oracle_export.sig().name,
        };

        let Some(right_oracle_export) = right_game_inst
            .game()
            .exports
            .iter()
            .find(|export| export.name() == oracle_name)
        else {
            return Err(Error::UnknownLemmaName {
                lemma_name: lemma_name.to_string(),
                oracle_name: oracle_name.to_string(),
            });
        };
        let right_oracle_return_pattern = patterns::ReturnPattern {
            game_name: right_game_inst.game_name(),
            game_params: &right_game_inst.consts,
            game_types: &right_game_inst.types,
            pkg_name: &right_game_inst.game.pkgs[right_oracle_export.to()].pkg.name,
            pkg_params: &right_game_inst.game.pkgs[right_oracle_export.to()].params,
            pkg_types: &right_game_inst.game.pkgs[right_oracle_export.to()].types,
            oracle_name: &right_oracle_export.sig().name,
        };

        let [left_old, right_old, left_return, right_return, ..] = &args[..] else {
            return Err(Error::IncorrectNumberOfArguments {
                argument: format!(
                    "({})",
                    args.iter().map(|sexpr| format!("{sexpr}")).join(" ")
                ),
                expected: "at least 4".to_string(),
                equivalence: self.equivalence_name(),
            });
        };
        let SmtExpr::Atom(left_old_name) = left_old else {
            return Err(Error::IncorrectArgument {
                argument: format!("{left_old}"),
                equivalence: self.equivalence_name(),
            });
        };
        let SmtExpr::Atom(right_old_name) = right_old else {
            return Err(Error::IncorrectArgument {
                argument: format!("{right_old}",),
                equivalence: self.equivalence_name(),
            });
        };
        let SmtExpr::Atom(left_return_name) = left_return else {
            return Err(Error::IncorrectArgument {
                argument: format!("{left_return}",),
                equivalence: self.equivalence_name(),
            });
        };
        let SmtExpr::Atom(right_return_name) = right_return else {
            return Err(Error::IncorrectArgument {
                argument: format!("{right_return}",),
                equivalence: self.equivalence_name(),
            });
        };

        let func_aliases: Vec<_> =
            generate_func_aliases_game(left_game_inst, left_old_name.to_string())
                .chain(generate_func_aliases_game(
                    right_game_inst,
                    right_old_name.to_string(),
                ))
                .collect();

        let mut retbindings = Vec::new();
        retbindings.extend(gen_returnbinding(
            left_game_inst,
            left_return_name,
            left_oracle_export,
        ));
        retbindings.extend(gen_returnbinding(
            right_game_inst,
            right_return_name,
            right_oracle_export,
        ));

        let mut pkgbindings = Vec::new();
        pkgbindings.extend(gen_pkgbinding(left_game_inst, left_old_name, None));
        pkgbindings.extend(gen_pkgbinding(
            left_game_inst,
            &format!("{left_return_name}.state"),
            None,
        ));
        pkgbindings.extend(gen_pkgbinding(right_game_inst, right_old_name, None));
        pkgbindings.extend(gen_pkgbinding(
            right_game_inst,
            &format!("{right_return_name}.state"),
            None,
        ));

        let mut varbindings = Vec::new();
        varbindings.extend(left_game_inst.game.pkgs.iter().flat_map(|pkg| {
            gen_varbinding(
                pkg,
                left_game_inst,
                &format!("{left_old_name}.{}", pkg.name),
            )
        }));
        varbindings.extend(left_game_inst.game.pkgs.iter().flat_map(|pkg| {
            gen_varbinding(
                pkg,
                left_game_inst,
                &format!("{left_return_name}.state.{}", pkg.name),
            )
        }));
        varbindings.extend(right_game_inst.game.pkgs.iter().flat_map(|pkg| {
            gen_varbinding(
                pkg,
                right_game_inst,
                &format!("{right_old_name}.{}", pkg.name),
            )
        }));
        varbindings.extend(right_game_inst.game.pkgs.iter().flat_map(|pkg| {
            gen_varbinding(
                pkg,
                right_game_inst,
                &format!("{right_return_name}.state.{}", pkg.name),
            )
        }));

        let bindvars = SmtLet {
            bindings: varbindings,
            body: rewrite_functions(&func_aliases, body),
        };

        let bindpackages = SmtLet {
            bindings: pkgbindings,
            body: bindvars,
        };
        let bindreturn: SmtExpr = SmtLet {
            bindings: retbindings,
            body: bindpackages,
        }
        .into();
        let mut newargs: Vec<SmtExpr> = vec![
            (left_old_name.clone(), left_game_state_pattern.sort_name()).into(),
            (right_old_name.clone(), right_game_state_pattern.sort_name()).into(),
            (
                left_return_name.clone(),
                left_oracle_return_pattern.sort_name(),
            )
                .into(),
            (
                right_return_name.clone(),
                right_oracle_return_pattern.sort_name(),
            )
                .into(),
        ];
        newargs.extend(args.into_iter().skip(4));

        let kind = SmtStatementKind::GeneralRelation {
            name: lemma_name.to_string(),
            oracle: oracle_name.to_string(),
        };

        let expr = ("define-fun", kind.name(), newargs, "Bool", bindreturn).into();

        Ok(SmtStmt { kind, expr })
    }
}

pub fn rewrite(context: &EquivalenceContext, content: &str) -> Result<Vec<SmtStmt>> {
    let mut rewriter: SmtRewrite = SmtRewrite::new(context);
    rewriter.parse_stmts(content)?;
    Ok(rewriter.content)
}
pub fn rewrite_game(
    context: &EquivalenceContext,
    game: &GameInstance,
    content: &str,
) -> Result<Vec<SmtStmt>> {
    let mut rewriter: SmtRewrite = SmtRewrite::new_with_game(context, game);
    rewriter.parse_stmts(content)?;
    Ok(rewriter.content)
}
pub fn rewrite_package(
    context: &EquivalenceContext,
    game: &GameInstance,
    package: &PackageInstance,
    content: &str,
) -> Result<Vec<SmtStmt>> {
    let mut rewriter: SmtRewrite = SmtRewrite::new_with_package(context, game, package);
    rewriter.parse_stmts(content)?;
    Ok(rewriter.content)
}

/// Rewrites a package invariant file outside of an equivalence, i.e. for the synthetic game the
/// package invariant is proved against.
pub fn rewrite_standalone_package(
    game: &GameInstance,
    package: &PackageInstance,
    content: &str,
) -> Result<Vec<SmtStmt>> {
    let mut rewriter: SmtRewrite = SmtRewrite::new_standalone_package(game, package);
    rewriter.parse_stmts(content)?;
    Ok(rewriter.content)
}

#[cfg(test)]
mod subgame_invariant_tests {
    use super::*;
    use crate::{
        gamehops::GameHop,
        project::Project as _,
        transforms::{theorem_transforms::EquivalenceTransform, TheoremTransform as _},
    };

    const PROJECT: &str = "test-projects/test-pkg-state-int-params";

    fn rewrite_left_game(content: &str) -> Result<Vec<SmtStmt>> {
        let files = crate::project::DirectoryFiles::load(std::path::Path::new(PROJECT)).unwrap();
        let project =
            crate::project::DirectoryProject::load(std::path::PathBuf::from(PROJECT), &files)
                .unwrap();
        let theorem = project.get_theorem("Proof").unwrap();
        let (theorem, auxs) = EquivalenceTransform.transform_theorem(theorem).unwrap();
        let GameHop::Equivalence(eq) = &theorem.game_hops[0] else {
            panic!("game hop 0 is an equivalence")
        };
        let eqctx = EquivalenceContext::new(eq, &theorem, &auxs);
        let game = theorem.find_game_instance(eq.left_name()).unwrap();
        rewrite_game(&eqctx, game, content)
    }

    #[test]
    fn a_subgame_invariant_keeps_its_package_list() {
        let stmts =
            rewrite_left_game("(define-game-invariant small packages (P) ((_ is mk-none) P.s))")
                .unwrap();

        let [stmt] = stmts.as_slice() else {
            panic!("one statement: {stmts:?}")
        };
        let SmtStatementKind::SubGameInvariant {
            name,
            game,
            packages,
        } = &stmt.kind
        else {
            panic!("a subgame invariant: {:?}", stmt.kind)
        };
        assert_eq!(
            (name.as_str(), game.as_str(), packages.as_slice()),
            ("small", "G_n", ["P".to_string()].as_slice())
        );
        assert_eq!(stmt.kind.name(), "subgame-invariant!small!G_n!P!");
    }
}
