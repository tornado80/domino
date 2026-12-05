# The debugger checks a subgame invariant on the subgame's entry points

**Status:** accepted. Grilling of 2026-12-04 ("type support for debugging"), Question 4.

`domino-repo/keks/ty-params` (`1d6e6e94`, `08c9ffb2`) adds the subgame invariant:
`(define-game-invariant <name> packages (<inst> …) <body>)`. The body sees the state of the listed
package instances only. `prove` checks it on the entry points that `subgame_exports`
(`verify/gameinvariant.rs`) computes, in each composition, with the composition's parameters free.
Each check assumes `no-abort` and all of the game's invariants in the old state. In an
equivalence, every package, game and subgame invariant of both sides is a built-in dependency of
every claim: in the old state always, and also in the new state except for `no-abort` and
`equal-aborts`. A lemma cannot name one; today that is an `unreachable!` panic.

We decided:

1. **The debugger checks a subgame invariant as `prove` does.** For each entry point of the
   subgame, it walks a one-sided **subgame tree**: the entry oracle with the subgame below it
   inlined. It checks the invariant on each path.
2. **One function gives the entry points:** the prover's `subgame_exports`. The debugger does not
   have a copy of it.
3. **A game invariant is the subgame invariant of the whole composition.** The side tree is the
   subgame tree whose subgame is the whole composition.
4. **Dependencies follow the prover:** built-in for every claim, as above. A lemma that names one
   gets a normal error, not a panic.
5. **A subgame entry point is named `<instance>.<oracle>`**, for example `fwd2.Send` (owner
   review, 2026-12-05, decision 3). Two instances of one template can both be entry points with
   the oracle name `Send`; the instance name keeps them apart in SMT names, run directories and
   report rows. `--oracle` accepts the short `Send` when it is unique in the check. This replaces
   the `AmbiguousEntryPoint` error of story 41. A hop's exports keep their names.

Rejected:

- **Stop with `AmbiguousEntryPoint`** (story 41) when two entry points share an oracle name: it
  stops a valid project. **Siccegge's `<oracle>--<instance index>`**: the index is a position
  that the `.comp.ssp` file does not show, and it changes when an instance is added.

- **Check it on all oracles of the big game, like a game invariant.** That is sound, because the
  body reads only subgame state. But the debugger would walk oracles that `prove` does not check
  for this claim, and its verdicts would not match the prover's.
