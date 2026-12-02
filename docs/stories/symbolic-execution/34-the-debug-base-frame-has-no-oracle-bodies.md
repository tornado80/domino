# Story 34 — The debug base frame has no oracle bodies

**Epic:** `epic-terminal-verdicts-on-a-fresh-solver.md` (read `00-overview.md` first).
**Branch:** `amir/easycrypt-export`
**Depends on:** nothing.
**Blocks:** nothing (story 35 is faster after it).
**Decisions:** grilling of 2026-10-28 to 2026-11-30, Questions 2 and 9.

A **debugger** story, Rust only. Test-first.

---

## 1. Why this story exists

The base frame of a debug run is built from the same emitters that `prove` uses.
`emit_game_definitions()` compiles **every** oracle of **both** games into one nested SMT function
(`<oracle-G-…-O>`), and `emit_constant_declarations` asserts, for every *other* oracle,

```smt2
(assert (= <return-G-NewKey> (<oracle-G-…-NewKey> <<game-state-G-old>> <<game-consts-G>> <arg-…>)))
```

with its helpers (`return-value-G-…-NewKey`, `<<game-state-G-new-NewKey>>`).

`prove` needs these: it does not walk paths, so it defines the return with the body. A debug run
walks the paths of its oracle and binds `<return-G-O>` itself, at the abort or return statement at
the end of the path. Nothing in a debug run reads the bodies or the other oracles' returns.

On hop 13 `Reveal` (Full4WHS) they are **1.40 MB of the 1.83 MB base (77%)**. Without them, all 91
verdicts of the J6 transcript stay the same, and a fresh query is 29% faster (22.8 s → 16.2 s for
the 91 queries; the goal 0.13 s → 0.08 s). Story 35 sends the base once for each terminal query, so
this saving occurs about 140 times on `Reveal`. SHAKE (Zhou et al., 2024) found that irrelevant
context causes 78% of SMT instability in verification queries.

## 2. Inherited

- `src/debug/driver.rs:1005` `shared_base_frame` (lockstep and sequential runs, both listings);
  `base_frame` (`:1025`) adds a single claim's dependencies.
- `src/game_invariant/free.rs:196` `base_frame` (`easycrypt debug --game`, `debug --game`) and
  `oracle_frame` (`prove --game`). Both call the private `frame(eqctx, oracle, unconstrained)`.
- `src/package_invariant/context.rs:367` `emit_tree_base_frame` (`easycrypt debug --package`,
  `debug --package`).
- `src/writers/smt/contexts/game_defs.rs:138` `emit_game_definitions` (the oracle bodies and the
  game-level definitions together: game invariants, `<<game-consts-…>>`).
- `emit_constant_declarations(unconstrained: Option<&str>)`: `Some(oracle)` means "the walk binds the
  return of `oracle`" (story 04).

## 3. Work to do

### 3.1 One rule

**When the walk binds the return, the debug base needs no oracle body.** The input that carries this
fact already exists: `unconstrained: Some(oracle)`. With it, the emitters leave out:

- every `<oracle-G-…-O'>` define-fun, for every oracle `O'` of both games;
- the return assertion of every other oracle and its helpers.

They keep the game-level definitions: the game invariants, the game and package constants, the
state relation `invariant`, the randomness mapping.

With `None` (`prove`, `prove --game`, `prove --package`) the output is **byte-identical** to today.

No caller passes a new flag. The emitter decides from the argument it already gets. If the narrowing
needs `emit_game_definitions` to split into "game definitions" and "oracle bodies", the split stays
inside `game_defs.rs`.

### 3.2 The three builders

- `shared_base_frame` (`driver.rs`): narrowed.
- `free.rs` `frame`: narrowed only on the `base_frame` path (`Some(oracle)`); `oracle_frame` keeps its
  bodies.
- `emit_tree_base_frame` (`context.rs`): narrowed. **Check first** that the package tree
  (`emit_call_records`, open calls) never reads an oracle body. If it does, keep the bodies there
  and write the reason in the implementation report.

### 3.3 A missing body fails loudly

If a project lemma or invariant ever refers to an oracle body or to another oracle's return, cvc5
stops with an undeclared-symbol error. That is the expected failure: it must not become a wrong
verdict. A test covers it (§5).

## 4. Rejected alternatives

- **A general pruning pass (SHAKE-like)** that keeps only the definitions the query's symbols reach,
  and deletes "dead" equalities `c = t`: deeper, but new code with a soundness rule that is subtle to
  get right, for a saving that the rule of §3.1 gets with less code.
- **Keep the bodies:** 29% slower for each fresh query in story 35, 4× larger `smt/` files, and 1.4 MB
  of terms that cvc5 can use for E-matching before the goal.
- **A separate debug-only emitter for each builder:** three copies of the rule
  (change amplification).

## 5. Tests first

- [x] Red: the base frame of `domino debug` on a test project with two oracles has no `<oracle-`
      define-fun and no `(assert (= <return-…-<other oracle>>` line. Same for `debug --lockstep`,
      `debug --game`, `debug --package`, and the EasyCrypt listing (`easycrypt debug`).
- [x] The game invariants, `invariant`, the randomness mapping and the constants are still in the
      base.
- [x] `prove`, `prove --game` and `prove --package` write byte-identical SMT before and after (an
      existing transcript test, or a new one with `--transcript`).
- [x] A project lemma that names `<oracle-…>` gives an undeclared-symbol error in `debug`, not a
      verdict.
- [x] Every verdict of every `debug` test in `crates/domino/tests` and `src/debug` is unchanged.

## 6. Acceptance criteria

- [x] All tests of §5 green.
- [ ] On Full4WHS hop 13, every verdict of the 13 oracles (both strategies) is unchanged, and
      `easycrypt debug` (relational and `--game H7`) gives the same verdicts.
- [ ] The base frame of hop 13 `Reveal` is at most 0.5 MB (today 1.83 MB). The report gives the
      before and after sizes and the wall time of the hop-13 runs.
- [ ] CRAP gate of `implement` on the diff: no touched function over budget.
- [x] `cargo build/test/clippy --workspace`, with and without `--features cvc5-lib`: clean.

## 7. How to verify

```bash
cd ~/Research/ec4whs/4WHS
$D debug --theorem Full4WHS --gamehop 13 --oracle Reveal --transcript
grep -c '(define-fun <oracle-' _build/debug/Full4WHS/H7_1_1_0-H7_1_1_1/Reveal/!all-claims!/transcript.smt2   # 0
$D prove --theorem Full4WHS --gamehop 13 --transcript   # SMT unchanged
```
