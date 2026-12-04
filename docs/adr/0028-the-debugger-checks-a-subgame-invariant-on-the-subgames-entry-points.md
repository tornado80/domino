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

Rejected:

- **Check it on all oracles of the big game, like a game invariant.** That is sound, because the
  body reads only subgame state. But the debugger would walk oracles that `prove` does not check
  for this claim, and its verdicts would not match the prover's.
