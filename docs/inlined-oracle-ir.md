# The inlined-oracle IR

The debugger, lockstep execution and the EasyCrypt prover do not run on Domino source or on
EasyCrypt text. They run on one small intermediate language: the **inlined-oracle IR**. A program
in it is one exported oracle of one game instance, with every oracle call inlined in place. This
document describes the language: its values, its statements, what each statement means, and how
the two front-ends produce it.

The types are in [`src/debug/ir.rs`](../src/debug/ir.rs). The meaning is defined by the executor
in [`src/debug/exec.rs`](../src/debug/exec.rs).

```text
                     DebugTransform                          EasyCryptTransform
Domino game ───────────────────────────►  Domino game ───────────────────────────►  easycryptified game
                                              │                                         │
                          inline_oracle       │                     inline_oracle_ec    │
                          (src/debug/ir.rs)   ▼                     (writers/easycrypt/ │
                                     InlinedOracle                   lower.rs)          ▼
                                     listing = Domino               InlinedOracle
                                                                    listing = EasyCrypt
                                              │                                         │
                                              └───────────────┬─────────────────────────┘
                                                              ▼
                     SideExec / execute (exec.rs) · lockstep · claims · viewer · fold · alignment
```

Both front-ends produce the same IR type. Everything after them works on either listing without
knowing which one it has.

## 1. A program: `InlinedOracle`

| Field | Meaning |
|---|---|
| `game_inst_name` | The game instance the oracle belongs to. |
| `oracle_name` | The **exported** name of the oracle. |
| `entry_pkg_inst` | The package instance whose oracle the export points to. |
| `args` | The exported signature's arguments. In the body they are locals of frame 0. |
| `return_type` | The Domino return type `T`. On the EasyCrypt listing too: there the exported type is `T option`, but `None` is an `Abort`, so a `Return` at the entry frame carries a `T`. |
| `body` | The statements: an `InlBlock`, a list of `InlStmt`. |
| `listing` | The text the user sees, and the facts about its lines (§2). |

## 2. Labels and the listing

A **label** is a 1-based line number in `listing.text`. The listing is the single source of truth:
the front-end renders the code and builds the IR in one pass, and every IR statement takes the
number of the line it is printed on. So a label names both "this statement" and "this line".
Joint-tree nodes, path steps, painted lines and claim reports all refer to the code by label.

Structural lines get no label: the frame header, `{`, `}`, `} else {`, `var` declarations and
comments. Each labelled line also has a `SiteInfo` in `listing.sites`:

| `SiteInfo` field | Meaning |
|---|---|
| `kind` | `Assign`, `Sample`, `Unwrap`, `Branch`, `Assert`, `Call`, `Return` or `Abort`. |
| `line` | The rendered line, trimmed. |
| `span` | The source span of the Domino statement it came from. |
| `pkg_inst_name`, `oracle_name` | The frame the line belongs to. |
| `depth` | Frame depth: 0 for the entry oracle, 1 for a directly inlined callee, and so on. |

The EasyCrypt listing has two more tables, which the viewer uses to paint lines the IR does not
decide (story 49):

- `listing.lines`: a `LineRole` for each line of the single-exit shape: `entry-init`
  (`ec_result <- None`), `frame-init`, `router-guard` (`if (!abort_flag) {` and the entry call
  comment), `guard-head` (the `if` of an exit guard), `else-open`, `done-set` (`ec_done <- true`),
  `router-tail` (`if (ec_result = None) {`), `router-abort` and `return`.
- `listing.frames`: one `FrameSpan` for each inlined call: its open and close lines, the callee,
  the caller's `ec_r<N>` and the callee's renamed `ec_result`.

Both tables are empty on the Domino listing.

## 3. Values: places and expressions

### 3.1 Places

A `Place` is something a statement writes.

| `Place` | Meaning |
|---|---|
| `Local { key, ty }` | A frame-local variable: an oracle argument, a body local, or a generated temporary (`unwrap-N`, `ec_r<N>`, …). |
| `State { pkg_inst, field, ty }` | A package state field. |
| `Index { base, index }` | A table entry `base[index]`, where `base` is a `Local` or a `State`. |
| `Tuple(places)` | A destructuring bind `(a, b) <- e`. Never the bind of a call. |
| `Discard` | The `_` target. |

**Locals are renamed per frame.** The key of a local is `"{pkg_inst}#{frame_id}::{name}"`
(`VarKey`). Frame 0 is the entry oracle, and every inlined call gets the next frame id. So two
inlined calls of the same oracle never share a local, even when they call it with different
arguments.

**State is global.** A state field is keyed by `(pkg_inst, field)` and is not tied to a frame. Two
frames of the same package instance see the same field. This matches the prover's SMT encoding,
which puts all package state in one game state.

### 3.2 Expressions

Expressions are ordinary Domino `Expression`s, rewritten by `rewrite_expr`:

- a local or an oracle argument becomes `Identifier::Generated(<frame key>, ty)`;
- package state and package, game and theorem constants are left as they are.

On the EasyCrypt listing, too, the expressions are the **Domino** expressions. The EasyCrypt
spelling (`Pkg_Inst_KEM.d_pk`, `oget`, `.[ ]`) exists only in the listing text. The executor turns
expressions into SMT with the same conversion the prover uses, so `Unwrap(e)` becomes
`(maybe-get e)` and a table read becomes a `select`.

## 4. Statements

`InlStmt` has eight forms. A **decision point** is where a path forks or waits. A **terminal** ends
a path.

| Statement | Fields | Meaning | Decision point? |
|---|---|---|---|
| `Assign` | `label`, `target`, `rhs` | Evaluate `rhs` and write it to `target`. | no |
| `Sample` | `label`, `target`, `sample_id`, `ty`, `sample_name` | Draw a value of `ty` (a `Bits` type) and write it to `target`. `sample_id` is the sampling point `samplify` assigned. | yes: lockstep waits here to pair the two sides' draws |
| `Unwrap` | `label`, `target`, `inner` | If `inner` is `None`, abort. Otherwise write `maybe-get inner` to `target`. | yes: `unwrap-none` (aborts) / `unwrap-some` |
| `Branch` | `label`, `cond`, `then`, `els`, `is_assert`, `then_lines`, `else_lines`, `exit_guard` | Run `then` if `cond` holds, `els` otherwise. | yes: `then` / `else`, or `assert-holds` / `assert-fails` |
| `Call` | `label`, `frame`, `bind`, `body`, `close_line`, `arg_lines` | An inlined call. Bind the arguments as locals of a new frame, run `body`; a `Return` in it writes its value to `bind` and continues after the `Call`. | no |
| `OpenCall` | `label`, `bind`, `ty` | A call nothing inlines (ADR 0017). `bind` gets a fresh, unconstrained value of `ty`. | no |
| `Return` | `label`, `value` | Leave the current frame with `value`. At the entry frame this ends the oracle. | terminal at the entry frame |
| `Abort` | `label` | End the whole oracle with an abort, at any frame depth. | always terminal |

The details:

- **`Branch.is_assert`** marks an `assert`. Its `then` is empty and its `els` is a single `Abort`
  that reuses the assert's label, because an `assert` is printed on one line. Only the Domino
  listing has asserts.
- **`Branch.then_lines` / `else_lines`** are the line ranges of the two blocks, excluding the `if`
  line itself. Each range ends at the block's `}` or `} else {` line. Both are `None` for an
  assert, and `else_lines` is `None` when there is no `else`. The viewer and the folded listing use
  them.
- **`Branch.exit_guard`** marks a branch that exists only because EasyCrypt allows one exit point
  (story 50). It is `DoneFlag` for `if (!ec_done)`, `CallResult` for `if (!(ec_rN = None))`, and
  always `None` on the Domino listing. See §6.
- **`Call.frame`** (`FrameInfo`) holds the frame id, the callee's package instance and oracle, the
  callee's return type, and `arg_bindings`: one `(callee key, type, caller expression)` triple per
  parameter. The caller expressions are already renamed into the caller's frame.
- **`Call.close_line`** is the last line of the inlined frame, which opens on the `Call`'s `label`
  (there are no braces, ADR 0030 point 3): on the Domino listing the `end_P_O:` label line (always
  printed, early return or not), on the EasyCrypt listing the `ec_r<N> <- ec_result_k;` line. `arg_lines` is the range of the `param <- arg;` lines,
  `None` for a call with no arguments.
- **The callee body stays nested in the `Call`.** It is not flattened into the caller. A callee can
  return from inside a branch, and flattening would mean copying the caller's continuation into
  every branch of the callee, which is the blow-up `treeify` causes. A frame stack in the executor
  handles `Return` instead.
- **There are no loops.** `loopunroll` has run, and a loop it could not unroll is an
  `InlineError::NonUnrolledLoop` (Domino) or an export error (EasyCrypt). Every program is a finite
  tree.

## 5. Meaning: what the executor does

The executor walks the statement tree depth first, with no solver, and produces one
`TerminalPath` per terminal it reaches. A path's meaning is a **flat SMT conjunction**.

**The store.** Each path has a symbolic store: locals by frame key, state fields by
`(pkg_inst, field)`, package constants, and one counter per sampling point. On entry, the exported
oracle's arguments, every state field of the instances the oracle touches, and the package
constants it reads each get a fresh constant, defined from the oracle's SMT arguments and the old
game state, exactly as the prover's oracle function reads them.

**Writes are single assignment.** Every write declares a fresh constant `v!<side>!<n>!<name>` and
asserts `(= v!… <value>)`. A table write `T[k] <- v` rebinds `T` to `(store T k v)`. A tuple bind
writes component `i` of `n` as `(el<n>-<i> e)`.

**Each statement:**

- `Assign`: write the value of `rhs`.
- `Sample`: write `(<rand-fn of the game instance and type> <sample position> <ctr>)` and add 1 to
  the counter of that sampling point. The counter is what makes the second draw at the same point
  a different value.
- `Unwrap`: fork. The `unwrap-none` child asserts `inner = mk-none` and aborts at the unwrap's own
  label. The `unwrap-some` child asserts the negation and writes `(maybe-get inner)`.
- `Branch`: fork. The first child asserts `cond` (`then` or `assert-holds`), the second its
  negation (`else` or `assert-fails`).
- `Call`: bind each argument as a fresh local of the new frame, push the frame, run the body.
- `OpenCall`: write a fresh constant with no definition. Nothing is known about the result.
- `Return` in a callee frame: pop frames up to the nearest `Call`, write the value to its `bind`
  (the unit value `mk-empty` for a return with no value), and continue after the `Call`.
- `Return` at the entry frame, or any `Abort`: the path ends.

**At a terminal** the executor rebuilds the new game state: it advances each sampling point's
randomness counter as many times as the path drew from it, then writes back each package
instance's state from the store. It then asserts that the oracle's return slot
`<return-{GI}-{O}>` equals the constructed return value (or abort) on that state. This must be
*semantically identical* to what `src/writers/smt/writer.rs` emits for the same execution;
otherwise the debugger and `domino prove` disagree. The mirroring table is in the header of
[`exec.rs`](../src/debug/exec.rs).

**A path** (`TerminalPath`) carries:

- `steps`: the decisions taken, as `(label, decision)` pairs;
- `lines`: the line ranges it executed;
- `decls`, `constraints` and `return_constraint`: the SMT;
- `terminal`;
- `effect`: a readable summary of what it computed, which is never given to the solver.

**Pruning.** At every fork the executor can ask a `BranchOracle` whether the child is feasible. The
oracle pushes the new conjuncts on a cvc5 stack and answers `Prune` only on `unsat`. This is sound
only because a path is a plain conjunction: if a prefix is `unsat`, every extension of it is too.
`unknown` and timeouts are always explored. If anything in the per-path encoding ever stops being a
plain conjunction, pruning becomes unsound.

**Counting.** `count_terminals` folds over the tree without a solver and gives the number of paths
an unpruned walk produces: every entry-frame `Return`, every `Abort` and every `unwrap-none`. With
no oracle, `count_terminals(inl) == execute(inl, …).len()` exactly. With pruning it is an upper
bound.

**Lockstep.** Lockstep execution does not call `execute`. It drives two `SideExec`s, one per side
of the equivalence. A side runs straight-line code until it reaches a decision point and stops
there (`Head::Branch`, `Head::Sample` or `Head::Terminal`). The joint walk then decides the two
heads together. The IR is the same; only the driver differs.

## 6. The two front-ends

### 6.1 Domino: `inline_oracle`

[`inline_oracle`](../src/debug/ir.rs) takes a game instance after `DebugTransform`: the shared
pipeline without `treeify` and without `easycryptify`, so the statement structure is the source's.
Each Domino statement becomes one IR statement and one line:

| Domino (after `DebugTransform`) | IR | Listing line |
|---|---|---|
| `x <- e` | `Assign` | `x <- e;` |
| `x <- Unwrap(e)` (bound by `unwrapify`) | `Unwrap` | `unwrap-1 <- unwrap(e);` |
| `x <-$ Bits(n)` | `Sample` | `x <-$ Bits(n) sample-name s;` |
| `if c {} else { abort }` (an `assert`) | `Branch { is_assert: true }` | `assert (c);` |
| `if c { … } else { … }` | `Branch` | `if (c) {` … `} else {` … `}` |
| `x <- invoke O(a)` with an edge | `Call` | `x <- invoke O(a)      // Inst.O`, then `{`, `param <- a;`, body, `}` |
| `invoke` with no edge (a package run on its own) | `OpenCall` | the call, marked `open call` |
| `return e` | `Return` | `return e;` at the entry frame, `x <- e;  // return from Inst.O` in a callee |
| `abort` | `Abort` | `abort;` |

An `assert` is recognised by its parsed shape: an empty *then* and an *else* that is exactly
`[abort]`. The parser desugars `assert c` to that shape, and the TeX, pseudocode and debug writers
all print it back as `assert`.

**Early returns.** A `return` in a callee that is not in tail position of its oracle prints as
`x <- e; goto end_Inst_O;  // returns from Inst.O`, and the frame's closing `}` becomes
`end_Inst_O:` ([`inline_rules.rs`](../src/debug/inline_rules.rs)). Only the text changes: in the IR
it is still a `Return` that resumes the caller.

**Rendering.** The listing renders the original, un-renamed AST: bare local names,
`Instance.field` for state, and constants followed down to a literal or a theorem constant (so a
package parameter fixed to `false` prints as `false`). `inline_oracle_rendered(…, lossy = true)`
prints `Some(x)` and `unwrap(x)` as `x` and `None` as `⊥`, as the lossy LaTeX export does. The IR
and the labels are the same either way.

### 6.2 EasyCrypt: `inline_oracle_ec`

[`inline_oracle_ec`](../src/writers/easycrypt/lower.rs) takes a game instance after
`EasyCryptTransform`: the pipeline `domino easycrypt export` uses, ending in `easycryptify`. Its
listing is a complete, compilable EasyCrypt procedure: the router's procedure with every package
procedure inlined in place.

**Provenance.** The lowering walks the easycryptified **Domino** bodies and emits each statement
twice: the EasyCrypt line, through the export's own statement translator
(`package::translate_oracle_stmt`), and the IR node, from the Domino statement. Nothing is parsed
back from EasyCrypt. So the listing is exactly what the export writes, and the IR talks about the
same places and expressions as the Domino IR.

**The single-exit variables do not become places.** `easycryptify` encodes control flow in
`ec_result`, `ec_done` and `ec_r<N>`. The lowering turns their uses back into control flow:

| EasyCrypt line | IR |
|---|---|
| `ec_result <- None;`, `ec_done <- false;` | nothing (unlabelled; role `entry-init` or `frame-init`) |
| `ec_result <- Some e;` | `Return`. At the entry frame its value is `e` (none for `Some tt`); in a callee it is the whole `Some e`, which is what the caller's `ec_r<N> : T option` receives. |
| `ec_done <- true;` | `Abort`, at exactly the point the Domino oracle aborted. |
| `if (!ec_done) { … }` | `Branch { exit_guard: DoneFlag }` with the literal condition `true` and no else. |
| `if (!(ec_rN = None)) { … }` | `Branch { exit_guard: CallResult }` with its real condition. |
| `x <- oget e;` | `Assign`: its guard `if (!(e = None))` is already a `Branch`. |
| `ec_rN <@ …` with an edge | `Call`. The line is the call as a comment, `(* ec_r1 <@ Pkg_Inst_KEM.d_ENCAPS(); *)`. |
| `ec_rN <@ O.p(…)` with no edge | `OpenCall`, with the import's `Maybe` type. Only in the package shape. |
| `ec_r1 <- ec_result_1;` (a callee's last line) | `Abort`: reached only when the callee fell off its end without returning, so it aborted. |
| the router's `abort_flag <- true;` | `Abort`, for the entry procedure falling off its end. |
| the router's `if (!abort_flag) {` and `if (ec_result = None) {` | nothing. Domino has no abort flag to decide them with. |

Why the done-flag guard's condition is `true`: every point that sets `ec_done` is already a
terminal on its IR path (an `Abort` or a `Return`), so every path that reaches the guard has the
flag false. The literal says that without inventing a place for the flag. The branch stays in the
IR, marked, because EasyCrypt shows a real `if` there and a proof has to step over it (`rcondt`).
Its *else* side is never feasible.

Similarly, a call-result guard's `None` side is never feasible in the IR: a callee that aborted has
already ended the path at its closing line.

**Fewer kinds of decision.** Because `oget` cannot fail in EasyCrypt, the EasyCrypt IR has no
`Unwrap` and no assert branches. Every fork is a plain `Branch` with `then` and `else`. The
`assert-*` and `unwrap-*` decisions exist only on the Domino listing.

Since story 18, `easycryptify` deletes every `ec_done <- true` that no guard reads. A path that
aborted at such a point now runs to the end of its frame and aborts at the frame's closing line
instead. The path count does not change; only the line the abort is reported at moves.

**Layout.**

- The `var` block comes first in an EasyCrypt procedure, but which locals it holds is known only
  after every frame is inlined. The lowering therefore runs twice (`lower_twice`): the first pass
  collects the declarations, the second lays the listing out with them in place.
- A callee local whose name is already used in the listing is renamed `<name>_<k>`
  (`ctxt_1`, `ec_result_1`). State is qualified with its instance module (`Pkg_Inst_KEM.pk`).
- The router's `ec_result` and the entry procedure's `ec_result` are one variable, because the
  router copies the result unchanged.
- **Router shape** (`inline_oracle_ec`): the router procedure around the entry procedure, as
  `domino easycrypt export` writes it.
- **Package shape** (`package_oracle_ec`): the package module's own procedure, with no router and
  no abort flag, and every unwired import an `OpenCall`. The package tree (symbolic-execution story
  29) walks this shape. Its last line, `return ec_result;`, is the `Abort` for falling off the end.

**Where it runs.** The listing comes from the EasyCrypt pipeline, but the executor runs it against
the **Domino** (`DebugTransform`) game instances. The state fields, sampling ids and return values
are therefore the ones the claims are written over, and verdicts on the EasyCrypt listing can be
compared with `domino prove`'s.

### 6.3 The two IRs side by side

| | Domino IR | EasyCrypt IR |
|---|---|---|
| Input | `DebugTransform` | `EasyCryptTransform` (ends in `easycryptify`) |
| Listing | Domino | EasyCrypt procedure that compiles |
| Unwrap | `Unwrap` node, forks `some`/`none` | guard `Branch` + plain `Assign` |
| `assert` | `Branch { is_assert: true }`, one line | an ordinary `Branch` |
| Exit guards | none | `DoneFlag`, `CallResult` |
| Where an abort is labelled | the `abort;`, `assert` or `unwrap` line | the `ec_done <- true;` line, or the frame's closing line |
| Callee `Return` value | `e` | `Some e` |
| Early return in a callee | `goto end_P_O;` | none (single exit) |
| Frame lines | `{` … `}` | call comment … `ec_r<N> <- ec_result_k;` |
| `listing.lines` / `frames` | empty | filled |

## 7. Example

The oracle `Run` of the game instance `H1_kem_correctness_real` in
`example-projects/simple-KEM-example` (theorem `KEM_Proof`, game hop 0). It calls one other
oracle. Print both listings with:

```sh
cd example-projects/simple-KEM-example
domino inline --theorem KEM_Proof --gamehop 0 --oracle Run              # Domino
domino inline --theorem KEM_Proof --gamehop 0 --oracle Run --easycrypt  # EasyCrypt
```

**Domino listing** (right-hand side):

```text
 3 |     ret <- invoke ENC_and_DEC()      // Corr_KEM.ENC_and_DEC
 4 |     {
 5 |         if ((Corr_KEM.sk == None)) {
 6 |             sk_ <-$ Bits(256) sample-name secret_key;
 7 |             Corr_KEM.sk <- Some(sk_);
 8 |             Corr_KEM.pk <- kgen(sk_);
 9 |         }
10 |         rand <-$ Bits(256) sample-name encaps_rand;
11 |         (ctxt, ksent) <- encaps(Corr_KEM.pk, rand);
12 |         unwrap-1 <- unwrap(Corr_KEM.sk);
13 |         kreceived <- decaps(unwrap-1, ctxt);
14 |         if (false) {
15 |             kreceived <- ksent;
16 |         }
17 |         ret <- (ctxt, ksent, kreceived);  // return from Corr_KEM.ENC_and_DEC
18 |     }
19 |     (ctxt, ksent, kreceived) <- ret;
20 |     Corr_reduction.SENTCTXT[Corr_reduction.ctr] <- Some(ctxt);
   …
25 |     return ctxt;
```

Its IR:

```text
Call 3  frame 1 = Corr_KEM.ENC_and_DEC, bind Local(Corr_reduction#0::ret), close_line 18
├─ Branch 5   cond Corr_KEM.sk == None          then_lines (6, 9)
│  └─ then: Sample 6 · Assign 7 · Assign 8
├─ Sample 10
├─ Assign 11  target Tuple(Local(Corr_KEM#1::ctxt), Local(Corr_KEM#1::ksent))
├─ Unwrap 12  target Local(Corr_KEM#1::unwrap-1), inner Corr_KEM.sk   ← forks; none aborts here
├─ Assign 13
├─ Branch 14  cond false   (a package constant; the listing folds it to `false`)
│  └─ then: Assign 15
└─ Return 17  value (ctxt, ksent, kreceived)    ← resumes after Call 3
Assign 19 · Assign 20 … 24
Return 25     value ctxt                         ← terminal
```

**EasyCrypt listing** of the same oracle:

```text
15 |   if (!Game_H1.abort_flag) {
16 |     (* ec_result <@ Pkg_Inst_Corr_reduction.d_Run(); *)
17 |     ec_result <- None;
18 |     (* ec_r1 <@ Pkg_Inst_Corr_KEM.d_ENC_and_DEC(); *)
19 |       ec_result_1 <- None;
20 |       if (Pkg_Inst_Corr_KEM.sk = None) {
21 |         sk_ <$ dbits_256;
22 |         Pkg_Inst_Corr_KEM.sk <- Some sk_;
23 |         Pkg_Inst_Corr_KEM.pk <- func_kgen sk_;
24 |       }
25 |       rand <$ dbits_256;
26 |       (ctxt_1, ksent_1) <- func_encaps Pkg_Inst_Corr_KEM.pk rand;
27 |       if (!(Pkg_Inst_Corr_KEM.sk = None)) {
28 |         kreceived_1 <- func_decaps (oget Pkg_Inst_Corr_KEM.sk) ctxt_1;
29 |         if (Pkg_Inst_Corr_KEM.isideal_kem_correctness) {
30 |           kreceived_1 <- ksent_1;
31 |         }
32 |         ec_result_1 <- Some (ctxt_1, ksent_1, kreceived_1);
33 |       }
34 |     ec_r1 <- ec_result_1;
35 |     if (!(ec_r1 = None)) {
36 |       ret <- oget ec_r1;
37 |       (ctxt, ksent, kreceived) <- ret;
38 |       Pkg_Inst_Corr_reduction.d_SENTCTXT.[Pkg_Inst_Corr_reduction.ctr] <- ctxt;
   …
43 |       ec_result <- Some ctxt;
44 |     }
45 |     if (ec_result = None) {
46 |       Game_H1.abort_flag <- true;
47 |     }
48 |   }
49 |   return ec_result;
```

Its IR:

```text
(15, 16: router-guard, 17: entry-init — no IR)
Call 18  frame 1 = Corr_KEM.ENC_and_DEC, bind Local(Corr_reduction#0::ec_r1), close_line 34
├─ (19: frame-init — no IR)
├─ Branch 20  cond Corr_KEM.sk == None
│  └─ then: Sample 21 · Assign 22 · Assign 23
├─ Sample 25
├─ Assign 26
├─ Branch 27  cond not (Corr_KEM.sk == None)    ← the unwrap's guard; a plain branch
│  └─ then: Assign 28 (rhs decaps(Unwrap(Corr_KEM.sk), ctxt) → maybe-get)
│           Branch 29 → then: Assign 30
│           Return 32  value Some((ctxt, ksent, kreceived))   ← resumes after Call 18
└─ Abort 34   ← the callee fell off its end: sk was None
Branch 35  cond not (ec_r1 == None), exit_guard CallResult
└─ then: Assign 36 · Assign 37 · Assign 38 … 42 · Return 43 value ctxt
Abort 46      ← the router's abort: the entry procedure fell off its end
```

Here you can see the differences of §6.3:

- the Domino `Unwrap 12` became `Branch 27` with a plain `Assign 28`;
- the abort for `sk = None` moved from the unwrap line to the callee's closing line, 34;
- the call result is checked by a marked exit guard, 35, whose *else* is infeasible.

## 8. Invariants

Code that builds or reads the IR relies on these:

1. **One label, one line.** Every IR statement has its own label, except the synthetic `Abort` of
   an assert, which shares the assert's. Labels are increasing in program order.
2. **No loops.** The tree is finite.
3. **`Abort` is global.** It ends the oracle from any frame depth. A `Return` ends only its frame.
4. **Every path ends in a terminal.** `returnify` guarantees this for Domino. On the EasyCrypt
   listing the closing `Abort` of every frame guarantees it.
5. **Places, sample ids and expressions are Domino's** on both listings, so a claim, a solver query
   or a joint-tree fingerprint means the same thing on either.
6. **Exit guards appear only on the EasyCrypt listing**, and their excluded side is never feasible.
   Lockstep decides them on one side alone, the folded listing never folds them, and the viewer can
   hide them.
7. **A path is a conjunction.** Pruning depends on this (§5).
8. **The executor mirrors the prover's SMT.** A change to the SMT writer's encoding of assignments,
   sampling, unwraps or the game-state write-back needs the same change in `exec.rs`.

## 9. Who reads the IR

| Reader | What it does with the IR |
|---|---|
| [`debug/exec.rs`](../src/debug/exec.rs) | `execute`, `execute_streaming`, `SideExec`: the meaning (§5). |
| [`debug/lockstep.rs`](../src/debug/lockstep.rs) | Lockstep execution: walks two sides jointly to build the joint tree. |
| [`debug/driver.rs`](../src/debug/driver.rs), [`debug/claims.rs`](../src/debug/claims.rs) | `domino debug`: terminal-pair claims, branch pruning. |
| [`debug/fold.rs`](../src/debug/fold.rs) | The folded listing (`--fold-trivial-branches`): replaces branches whose condition the constants decide, using `then_lines`/`else_lines`. Never folds an exit guard. |
| [`debug/render.rs`](../src/debug/render.rs) and the viewers | Paint executed lines from `TerminalPath::lines` and the line roles. |
| [`easycrypt/skeleton.rs`](../src/easycrypt/skeleton.rs), [`easycrypt/check.rs`](../src/easycrypt/check.rs) | Alignment: match EasyCrypt's decision skeleton of the oracle with the IR's. |
| [`debug/easycryptify_differential.rs`](../src/debug/easycryptify_differential.rs) | Runs an oracle through the treeified and the easycryptified pipeline and asks cvc5 whether they can disagree. |
| [`debug/package_run.rs`](../src/debug/package_run.rs), [`debug/pkg_run.rs`](../src/debug/pkg_run.rs) | Package runs, which have open calls. |

## 10. Where to look

| Topic | File |
|---|---|
| The IR types, the Domino front-end, `count_terminals` | [`src/debug/ir.rs`](../src/debug/ir.rs) |
| Early returns, end labels, tail positions | [`src/debug/inline_rules.rs`](../src/debug/inline_rules.rs) |
| The EasyCrypt front-end | [`src/writers/easycrypt/lower.rs`](../src/writers/easycrypt/lower.rs) |
| The single-exit shape the EasyCrypt front-end reads | [`src/transforms/easycryptify.rs`](../src/transforms/easycryptify.rs) |
| Meaning, SMT encoding, pruning protocol | [`src/debug/exec.rs`](../src/debug/exec.rs) |
| Lockstep and the joint tree | [`docs/easycrypt-symbolic-execution.md`](easycrypt-symbolic-execution.md) |
| History | stories 08 (EasyCrypt lowering), 16–18 (single-exit shape), 22 and 50 (exit guards), 49 (line roles), SE-27 (early returns as `goto`), ADR 0017 (open calls), in `docs/stories/` and `docs/adr/` |
