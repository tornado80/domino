# A game hop assumes the invariants, and a theorem run checks them first

**Status:** accepted. Owner review of the open decisions of stories 37 to 44, 2026-12-05
(decisions 2, 2a, 2b, 2c and 4). It replaces the rule that an equivalence proves the package, game
and subgame invariants on each of its oracles. Not implemented yet: a new story does it.

Now, a theorem run proves each package invariant once, as a template with open calls. Each
equivalence then proves the game and subgame invariants again on each of its oracles, with the
constants of the two game instances bound. This is slow, it repeats the same work in each hop,
and in the debugger it fills the tree with one invariant mark for each node. `keks/ty-params`
(siccegge, `src/project/mod.rs` at 7c2b6d46) checks the invariants once for each composition,
with free constants, before the theorems, and the equivalences only assume them.

We decided:

1. **An equivalence assumes the package, game and subgame invariants. It does not prove them.**
   It still proves its own claims, the relational `invariant` claim included. This applies to
   `domino prove` and `domino debug`.
2. **A whole theorem run checks the invariants first.** For each composition that the theorem
   uses, it does plain `--game C` (ADR 0029 as changed by decision 4): every game, subgame and
   package invariant of `C`,
   with the parameters of `C` free and each free type parameter an uninterpreted sort
   (ADR 0026). Package invariants get the composition meaning here (the subgame of one package).
   Then it proves the hops.
3. **A run of one hop assumes the invariants.** `domino prove --gamehop N --check-invariants`
   first does plain `--game C` for the two compositions of hop `N`. The option is only on
   `prove`, and clap rejects it with `--oracle` or `--claim`.
4. **A run of one oracle or one claim checks no invariant**, unless `--claim` names an
   invariant: then it checks only that invariant (ADR 0029).
5. **A run that assumes invariants it did not check says so** in one line of its report
   ("assumes N invariants, not checked in this run"), so that a green hop does not look like a
   full proof.
6. `--package P` alone (the template with open calls) stays as an explicit, stronger check. The
   theorem run does not do it.

Rejected:

- **Keep proving game and subgame invariants inside each equivalence** (with bound constants).
  It is sound, but slow, it repeats work in each hop, and a subgame invariant then has two
  meanings: at game-oracle boundaries with the game's arguments, and at subgame entry points
  with any argument (ADR 0028).
- **Check the invariants for each game instance, with its constants bound.** Weaker: a game
  invariant must hold for every value of the parameters and for infinite types.
- **Check the package templates before the hops, and only game and subgame invariants for each
  composition.** `--game C` in the theorem run would then differ from `--game C` on the command
  line.
- **Check entry points inside the equivalence.** A third meaning, between the two others.
- **No `--check-invariants` option** (the user runs `--game` twice), or **the option on
  `debug` too** (the debugger would again prove invariants on each node).
