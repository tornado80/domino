# Story 46 — An equivalence assumes the invariants; a theorem run checks them first

**Epic:** `epic-invariants-once-and-one-frame-shape.md`.
**Branch:** `amir/easycrypt-export`
**Depends on:** 45.
**Decisions:** ADR 0031 (read it first). Also ADR 0026 (free type parameters), ADR 0029.

---

## 0. Context (state after story 45)

- Theorem run, `Project::prove` in `src/project/mod.rs` (about line 255): it proves the package
  invariants first, once per **template**, with open calls (`required_package_invariants`,
  `prove_package_invariants`), then each theorem's hops.
- Inside each equivalence, the package and game invariants are claims of the hop:
  `ClaimKind::PackageInvariant { side }` and `ClaimKind::GameInvariant { side }`; subgame
  invariants are checked as game invariants on every oracle
  (`src/writers/smt/contexts/equivalence/emit.rs`, around lines 28, 364, 417 to 455, 569;
  `src/gamehops/equivalence/claims.rs`).
- Every other equivalence claim except `no-abort` and `equal-aborts` assumes all invariants on the
  new states (`assumes_new_state_invariants`, `emit.rs:28`), and the base frame asserts them on the
  old state. `claim_own_dependency_names` (`emit.rs:526`) names these assumptions for the debugger,
  so debug and prove send the same assumptions.
- After story 45, plain `--game C` (`src/game_invariant/prove.rs::prove_game`, resolver
  `src/game_invariant/scope.rs`) checks every invariant of `C`, with free parameters and free
  types as uninterpreted sorts.
- `debug --gamehop N` builds the hop tree and proves each claim on each path; the tree shows
  invariant marks (ADR 0030 point 4, `src/debug/invariant_marks.rs`).
- Siccegge's version: `git show 7c2b6d46:src/project/mod.rs` lines 120 to 165 (checks each
  composition before the theorems).

## 1. Why this story exists

Proving the invariants again inside each equivalence is slow, repeats work in each hop, gives
subgame invariants a second meaning, and fills the debugger's hop tree with invariant marks.

## 2. Work to do

1. **Equivalence:** remove the package, game and subgame invariant claims (both sides) from the
   claims of an equivalence, in `prove` and `debug`. Keep every assumption: the old-state
   assertions in the base frame and the new-state assumptions of the other claims. The relational
   `invariant` claim and all other equivalence claims stay.
2. **Theorem run** (`domino prove` with no `--gamehop`, `--oracle`, `--claim`, `--game`,
   `--package`): first, plain `--game C` for each composition that the selected theorems use
   (each composition once, sorted by name, only compositions with any invariant), then the hops.
   Remove the up-front template proofs of the package invariants from this path (they stay
   available as `--package P`).
3. **`prove --gamehop N`**: no invariant check by default. New flag `--check-invariants` on `prove`
   only: first plain `--game C` for the two compositions of hop `N`, then the hop. clap: needs
   `--gamehop`; conflicts with `--oracle` and `--claim`.
4. **`--oracle` / `--claim <equivalence claim>`**: no invariant check. `--claim <invariant name>`
   keeps the meaning of ADR 0029.
5. **Report line:** a run that assumes invariants it did not check prints (prove) or writes in
   `summary.txt` (debug) one line: `assumes N invariants, not checked in this run`, with a pointer
   to `--game C` or `--check-invariants`.
6. **Debugger:** the hop tree has no invariant marks after this (no invariant claims). Keep the
   marks in the one-sided trees (`--game`, `--package`). Remove code that only served hop
   invariant marks, if any.
7. EasyCrypt (`domino easycrypt …`) does not change. If EasyCrypt code reads the equivalence
   claim list, keep its input the same, and check its SMT and generated files byte for byte on a
   small fixture.
8. Update `--help`, `00-overview.md`, and `CONTEXT.md` if a term changes.

## 3. Tests first

- [x] The claims of an equivalence have no package, game or subgame invariant claims; the other
      claims still assume them (check the SMT on a small fixture).
- [x] A theorem run runs `--game C` for each used composition before the hops (a fixture where a
      game invariant fails: the run fails at the composition check).
- [x] `--gamehop N` alone does not check invariants and prints the line; with
      `--check-invariants` it checks the two compositions first.
- [x] clap rejects `--check-invariants` without `--gamehop`, or with `--oracle` / `--claim`.
- [x] `debug --gamehop N` has no invariant marks and writes the line in `summary.txt`.

## 4. Acceptance

- [x] All touched tests green (filtered runs only, 6 GB cap, skip `4whs`, `4WHS`, `yao`,
      `full4whs`; list a filter's tests with `--list` first). Never prove a 4WHS-size project.
- [x] Complexity: gate or hand count, as the epic says. `Project::prove` must not grow over CC 15.
