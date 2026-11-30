# Story 36 — One SMT file for each terminal query

**Epic:** `epic-terminal-verdicts-on-a-fresh-solver.md` (read `00-overview.md` first).
**Branch:** `amir/easycrypt-export`
**Depends on:** 35.
**Blocks:** nothing.
**Decisions:** grilling of 2026-10-28 to 2026-11-30, Questions 7 and 9.

A **debugger** story, Rust only. Test-first.

---

## 1. Why this story exists

The `smt/` files are there so that the owner can run one query alone and get the run's answer.
Today they do not:

- The sequential writer (`smtout.rs`) writes `smt/<L>/<R>.smt2` = base ++ left ++ right ++ vacuity
  ++ the negated goals, with `(set-option :incremental true)` and several `check-sat`s. The lockstep
  writer (`lockstep_report.rs:592–730`) writes the same shape, flat: `smt/base.smt2` and
  `smt/J<n>.smt2`.
- The files are flat: there is no `push` between the base and the paths, but the run had one. On
  hop 13 `Reveal` the file of pair 6.1 replays as `unknown`, where the run verified it. With one
  `(push 1)` after the base, the file gives the run's `unsat`.
- Each writer composes the query again from its own pieces. That is a second copy of "what is live
  on the stack", and it drifted.

After story 35, each terminal query runs on its own fresh solver with one `check-sat`. A file with
several `check-sat`s is an incremental replay again, so it can give a different answer from the run.

## 2. Inherited

- Story 35: the recording solver and `fresh()`, which loads the live stack as flat assertions.
- `src/debug/smtout.rs`: `SmtOut` (`none`, `failures` (default), `all`, `deltas`), `SmtWriter`,
  `write_pair`, `covers`, `self_contained`, the header (`Meta`).
- `src/debug/lockstep_report.rs`: `LockstepSmtWriter`, `write_pair`.
- The viewers link to the pair files (`report.rs`, `lockstep_viewer.html`).
- The one-sided runs (`side_run.rs`) write no `smt/` tree. That does not change here.

## 3. Work to do

### 3.1 One file for each terminal query

The text that `fresh()` loads into the fresh solver, plus the query and its `check-sat`, is the file.
The recorder (or a writer that it calls) writes it, so the file is the query by construction, not a
second composition.

Each file has:

- one `check-sat`, no `:incremental`, and `produce-models` when the run asked for a model;
- a header: the run identity (as today's `Meta`), the pair, the query (vacuity, the claim, its
  dependency vacuity, or part `n`), and **the answer the run got** for it;
- the line to run it: `cvc5 --lang smt2 <file>`, or the `cat` line in `deltas` mode.

### 3.2 Layout

Lockstep (one directory for each joint path, one level deep):

```text
smt/
  base.smt2
  J6/
    vacuity.smt2
    game-invariant!dishonest-PRF-values!H7_1_1_0!.smt2
    game-invariant!dishonest-PRF-values!H7_1_1_0!.deps.smt2
    game-invariant!dishonest-PRF-values!H7_1_1_0!.part-2.smt2
```

Sequential: `smt/<L>/<R>/<query>.smt2`, with the same file names. The intermediate joint nodes and
the fork queries get no file: they run on the exploration solver, so a file could not give the run's
answer. `--transcript` keeps them.

### 3.3 Modes

- `failures` (default): self-contained files only for the queries whose verdict is `goal-fails` or
  `inconclusive`, and for their parts.
- `all`: a self-contained file for every terminal query.
- `deltas`: `smt/base.smt2` once, and for each query only what comes after the base frame
  (`cat smt/base.smt2 smt/J6/<query>.smt2 | cvc5 --lang smt2 -`).
- `none`: nothing.

### 3.4 The writers lose their own composition

`smtout.rs` and `lockstep_report.rs` no longer build the goal block. They keep the directory layout,
the headers and the modes. The viewers link to the new file of each query.

## 4. Rejected alternatives

- **One file for each pair, with `(reset)` and the base again between queries:** about
  0.4 MB × 41 claims ≈ 16 MB for each pair, and what `(reset)` keeps depends on the solver.
- **Keep one file for each pair, with push/pop blocks and a note "run each block alone":** the shape
  that misleads the owner today.
- **Solve the file (the writer composes the query and the run reads it):** couples the verdict to
  the report writer, and files are written only for some verdicts.
- **Files for the fork queries:** they are incremental, so their files could not give the run's
  answer.

Prior art: Boogie `/proverLog:query-@PROC@.smt2` (one file for each verification condition), F*
`--log_queries` (one `.smt2` for each query, options in the file), the Verus queries in SMT-LIB
(one query and one `check-sat` for each file).

## 5. Tests first

- [ ] Red: `--smt all` on a test project: every terminal query has its file, each with exactly
      one `check-sat` and no `:incremental`.
- [ ] Replay: for every file of that run, `cvc5 <file>` gives the answer in its header
      (`cvc5-lib` feature, or the process backend).
- [ ] `failures` writes files only for the failing or inconclusive queries and their parts; `none`
      writes no `smt/`; `deltas` + `cat` gives the same answers as `all`.
- [ ] Lockstep layout `smt/J<n>/<query>.smt2`; sequential layout `smt/<L>/<R>/<query>.smt2`.
- [ ] The viewer links of a failing claim open its own file.

## 6. Acceptance criteria

- [ ] All tests of §5 green.
- [ ] Full4WHS hop 13 `Reveal`, `--smt all`, both strategies: `cvc5 <file>` gives the header's
      answer for every file. The J6 / 6.1 goal files of `dishonest-PRF-values` give `unsat`.
- [ ] `easycrypt debug` (relational) on hop 13 writes the same layout.
- [ ] CRAP gate of `implement` on the diff: no touched function over budget.
- [ ] `cargo build/test/clippy --workspace`, with and without `--features cvc5-lib`: clean.

## 7. How to verify

```bash
cd ~/Research/ec4whs/4WHS
$D debug --theorem Full4WHS --gamehop 13 --oracle Reveal --lockstep --smt all
for f in _build/debug/Full4WHS/H7_1_1_0-H7_1_1_1/Reveal/!all-claims!/smt/J*/*.smt2; do
  echo "$f $(cvc5 --lang smt2 "$f" | head -1) $(grep -m1 '; answer' "$f")"
done
```
