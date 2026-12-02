# Epic — debug: terminal verdicts come from a fresh solver

**Parent epic:** Symbolic-Execution Proof Debugger — read `00-overview.md` first.
**Branch:** `amir/easycrypt-export`
**Decisions:** owner's grilling session of 2026-10-28 to 2026-11-30, Questions 1′ to 10 (§6).
**Idea kept for later:** `docs/ideas/unsat-cores-replace-the-vacuity-checks.md`.
**Effort:** M.

---

## 1. Goal

`domino debug` on hop 13 of Full4WHS (`H7_1_1_0 == H7_1_1_1`, oracle `Reveal`) reports the claims
`game-invariant!dishonest-PRF-values!H7_1_1_0!` and `!H7_1_1_1!` as **inconclusive** (cvc5
`unknown`) on joint path J6 / pair 6.1. `domino prove` proves them, and a single-claim sequential
run verifies them. The split is single-claim against all-claims, not lockstep against sequential.

The cause is the **incremental solver state**, not the query:

- The base frame has 38 `forall`s (19 game invariants × 2 sides, on the old states). So a
  satisfiable query can only return `unknown`, never `sat`.
- The goal alone is `unsat` in 0.1 s. In an all-claims or lockstep run, the pair-vacuity check runs
  first on the same solver. It makes 176 E-matching instances, and after the goal push CEGQI makes
  no new instance, so the goal returns `unknown`. With `--simplification=none`, or with the
  dependencies in the base (a single-claim run), the same goal is `unsat`.
- The exported per-pair file is also wrong: it is flat (no `push` after the base), so a pair that the
  run verified can replay as `unknown`.

After this epic, every solver query at a terminal pair (the pair-vacuity check, each claim's negated
goal, the dependency-vacuity check, each part) runs on its **own fresh solver**, loaded with the live
stack of the exploration solver. The fork queries stay incremental. Each such query has its own
`.smt2` file that gives the run's answer when it runs alone.

### 1.1 Terms used in this epic

- **Exploration solver** — the one incremental cvc5 of an oracle run. It holds the base frame at
  level 0 and does the DFS with push/pop. It answers the fork queries.
- **Terminal query** — one solver query at a terminal pair: the pair-vacuity check, a negated goal,
  a dependency-vacuity check, or a part. A **check** (`CONTEXT.md`) can take several terminal
  queries.
- **Fresh solver** — a new solver from the same backend, with the same options, loaded with the
  exploration solver's live stack as flat assertions, and then one terminal query and one
  `check-sat`.

## 2. Measurements behind the decisions

All on hop 13 `Reveal` J6, cvc5 1.4.0, one process for each query. The lockstep transcript has 91
`check-sat`s and a 1.83 MB base frame.

| Experiment | Result |
|---|---|
| Each of the 91 queries on a fresh solver (live stack only) | 90 give the same answer as the incremental run. **Only the claim goal differs: `unknown` → `unsat` (0.13 s).** |
| CPU, incremental against fully fresh | 9.4 s against 22.8 s (2.4×) |
| Oracle bodies in the base (`<oracle-…>` define-funs, all 21 oracles × 2 games) | 1.40 MB of 1.83 MB (77%). Used only by 22 asserts that define the return of the *other* oracles; nothing else reads those. |
| Without them (68 commands) | All 91 verdicts unchanged. Fresh total 22.8 s → 16.2 s (−29%); goal 0.13 s → 0.08 s; base 1.8 MB → 0.42 MB. |
| Where the return is bound | `<return-G-Reveal>` is asserted only at the abort or return statement at the end of a path (stack levels 3–21), after the last fork. |
| All-claims run, Reveal | 10 pairs, about 140 goal queries (137 ok, 3 inconclusive); 280 "unreachable" verdicts use no solver. |

## 3. What the epic delivers

| Piece | Where | Story |
|---|---|---|
| The debug base frames have no oracle bodies and no return helpers of other oracles | `debug/driver.rs` (`shared_base_frame`), `game_invariant/free.rs` (`frame`), `package_invariant/context.rs` (`emit_tree_base_frame`), `writers/smt/contexts/game_defs.rs` | 34 |
| A recording solver with `fresh()`; every terminal query runs on its own fresh solver | `util/smtsolver`, `debug/claims.rs`, `debug/lockstep.rs`, `debug/driver.rs`, `debug/side.rs` | 35 |
| One `.smt2` file for each terminal query, written by the recorder | `debug/smtout.rs`, `debug/lockstep_report.rs`, the viewers' links | 36 |

## 4. Stories

| Order | # | Story | File | Depends on |
|---|---|---|---|---|
| 1 | 34 | The debug base frame has no oracle bodies | `34-the-debug-base-frame-has-no-oracle-bodies.md` | — |
| 2 | 35 | Every terminal query runs on a fresh solver | `35-every-terminal-query-runs-on-a-fresh-solver.md` | — (34 makes it faster) |
| 3 | 36 | One SMT file for each terminal query | `36-one-smt-file-for-each-terminal-query.md` | 35 |

Stories 34, 35 and 36 are done (implementation reports beside the stories).

Between 35 and 36, the old per-pair files are still written. They then disagree with the run more
often, because the run is fresh and the files are not. Story 36 closes that window. (Closed: since story 36 each terminal query has its own file, written from the
recorder's live stack.)

## 5. Out of scope

- **Running the fresh queries in parallel.** This becomes a follow-up story only if story 35 breaks
  the time budget (§7).
- **Unsat cores instead of the vacuity checks** — `docs/ideas/unsat-cores-replace-the-vacuity-checks.md`.
- **Solver options** (`--simplification=none`, `--decision=internal`). They fixed J6 in the
  experiments, but they need a performance study of their own, and the fresh solver fixes the cause.
- **An `smt/` tree for the one-sided runs** (`easycrypt debug --game`, `--package`). They write only
  `transcript.smt2` and `models/` today. This is a new feature, not part of the fault.
- **Where the dependencies go** (Question 3): no change. A single-claim run keeps its own
  dependencies in the base frame; an all-claims run keeps only the shared assumptions.
- `domino prove`, `domino prove --game`, `domino prove --package`: no change. Their SMT stays
  byte-identical.

## 6. Decisions and rejected alternatives

| Q | Decision | Rejected alternatives (and why) |
|---|---|---|
| 1′ | The fork queries stay on the incremental exploration solver. Every terminal query runs on its own fresh solver. | **Fresh for every query, like `prove`**: 2.4× CPU to fix a fault that only terminal queries have. **Keep incremental and retry an `unknown` goal on a fresh solver**: two code paths, the retry hides the first answer, and the file and the run can differ. **Fix only the files**: the false inconclusive verdicts stay. |
| 2 | The debug base does not emit the oracle bodies or the return helpers of the other oracles. One rule decides it: the walk binds the return (the existing `unconstrained: Some(oracle)` argument). | **A general SHAKE-like pruning pass**: more code, and the "dead equality `c = t`" rule is subtle to make sound. **Keep them**: 29% slower on each fresh query, 4× larger files, 1.4 MB of terms for E-matching. |
| 3 | The dependencies: keep today's behavior. | **Only the dependencies whose body does not read the return go into the base**, **dependencies that read the old state go into the base**, **no dependencies in the base**. The owner keeps the pruning that the current base gives. (Survey: of 152 `define-lemma`s, 101 read old state and return, 18 only the return, 33 neither, for example the GBLG case splits.) |
| 4 | A recording solver: it forwards and records its live stack, and `fresh()` gives a new solver loaded with that stack. `check_negated` uses it. | **The callers pass a `GoalQuery { backend, base_text, path_text }`**: 5 call sites in 4 files, and two copies of the "what is live" logic, which is the drift that made the files wrong. **`fresh_from(&solver)` in each backend**: the replay logic is copied into 2 backends and the test fake. |
| 5 | One fresh solver for each terminal query: the goal, the dependency-vacuity check, each part. | **One fresh solver for each claim, with push/pop for the follow-ups**: a polluted dependency-vacuity check gives a false "verified". **One fresh solver for each pair**: the bug comes back for the second claim. |
| 6 | The pair-vacuity check stays a separate query, on its own fresh solver (in `lockstep.rs`, `driver.rs` and `side.rs`). | **Keep it on the exploration solver**: it is the query that polluted the solver, and "pair infeasible" would be the only terminal verdict that is not first on its solver. **Goals first, and vacuity only after an `unsat` goal**: with quantifiers no goal is `sat`, so the saving is small and the order is conditional. **Unsat cores instead**: kept as an idea. |
| 7 | One `.smt2` file for each terminal query, with one `check-sat`, written by the recorder from the text that `fresh()` loads. Lockstep: `smt/base.smt2` + `smt/J<n>/<query>.smt2`. Sequential: `smt/<L>/<R>/<query>.smt2`. The four `--smt` modes stay. `--transcript` is the exact replay of the exploration solver only. Fork nodes get no files. | **One file for each pair with `(reset)` between queries**: about 0.4 MB × 41 claims ≈ 16 MB for each pair, and `(reset)` depends on the solver. **Keep one file for each pair with push/pop blocks and a note**: the shape that misleads today. |
| 8 | One epic, three stories, in the order 34 → 35 → 36. | **Two stories (34, then 35+36)**: one review across the solver seam, the claims seam and both report writers. **One story**: the gain of 34 cannot be measured alone. |
| 9 | The EasyCrypt debugger is in scope: story 34 covers all three base builders, story 35 covers `side.rs`, story 36 covers the relational lockstep tree. | **The Domino debugger only**: `check_claim` is shared, so this needs a "fresh or not" flag on the seam, which is state leaking out of its owner. **Also a new `smt/` tree for one-sided runs**: a new feature (§5). |
| 10 | Acceptance as in each story. Time budget: ratios to today's wall time, measured; parallel work is a follow-up only if the budget breaks. | **No slowdown allowed (parallel work in 35)**: a larger story (thread safety of the recorder, report order, `--threads`). **No budget**: a large slowdown of `easycrypt prove` would not block the merge. |

## 7. Done when

- [ ] Stories 34–36 are done, each with its implementation report.
- [ ] On hop 13 `Reveal`, `dishonest-PRF-values` for both games is verified on J6 / 6.1 in
      single-claim, all-claims and lockstep runs, on the Domino listing.
- [ ] No verdict of the 13 oracles of hop 13 (both strategies) goes from verified to another
      verdict. `easycrypt debug` (relational, `--game H7`) and `easycrypt prove` on Full4WHS give
      the same or better results.
- [ ] Time: all-claims `debug` on every oracle of hop 13 (both strategies) takes at most **1.5×**
      today's wall time; `easycrypt prove` on Full4WHS at most **1.2×**. Both measured before and
      after, on the same machine, and written in story 35's report.
- [ ] In `--smt all` mode on hop 13 `Reveal`, `cvc5 <file>` gives the answer in the header of
      every query file.
- [x] `docs/symbolic-execution-plan.md` or `00-overview.md` describes the exploration solver and the
      fresh solver as built. (`00-overview.md`, row **Solvers**, story 36.)

## 8. Complexity

**UNMEASURED.** During the grilling the code-intel index and the `sdlc` CLI were not available.
Each story must run `sdlc crap gate --since-ref <base> --threshold 15` and measure the symbols it
edits before it edits them. `check_claim` (`claims.rs:376`) is the main risk: it already has four
steps, and it needs a test at the seam before story 35 changes it.

## 9. Research

- Crux / Crucible: an online solver for path feasibility, an offline (fresh) solver for goals —
  <https://hackage.haskell.org/package/crux-0.7/docs/Crux-Config-Solver.html>,
  <https://hackage-content.haskell.org/package/crucible-0.9/docs/Lang-Crucible-Backend-Prove.html>
- what4: offline mode creates a new solver process for each query —
  <https://hackage.haskell.org/package/what4-1.4/docs/What4-Protocol-Online.html>
- Z3: the same assertion `unsat`, then `unknown` after a push —
  <https://kaweah.freedombox.rocks/kiwix/stackoverflow.com_en_all_2023-11/questions/29166588/different-check-sat-answers-when-asserting-same-property-in-between>
- KLEE incremental against fresh (median 5× for the stack-based approach) —
  <https://asa.iti.kit.edu/130_392.php>
- F* `--z3refresh` and `--log_queries` — <https://github.com/FStarLang/FStar/wiki/Profiling-Z3-queries>
- Dafny `isolate_assertions` and brittleness —
  <https://dafny.org/latest/VerificationOptimization/VerificationOptimization>,
  <https://dafny.org/blog/2023/12/01/avoiding-verification-brittleness/>
- Mariposa (SMT instability) — <https://par.nsf.gov//servlets/purl/10641864>
- SHAKE: irrelevant context causes 78% of instability; pruning makes cvc5 41% more stable —
  <https://www.andrew.cmu.edu/user/bparno/papers/shake.pdf>
- pySMT keeps the assertion stack inside the solver —
  <https://pysmt.readthedocs.io/en/stable/_modules/pysmt/solvers/solver.html>
- Boogie `/proverLog:@PROC@`: one log file for each verification condition —
  <https://manpages.debian.org/bookworm/boogie/boogie.1>
- cvc5 SMT-COMP 2024 system description —
  <https://homepage.divms.uiowa.edu/~hschrr/smtcomp2024/cvc5.pdf>
