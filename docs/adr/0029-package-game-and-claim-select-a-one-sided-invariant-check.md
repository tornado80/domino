# `--package`, `--game` and `--claim` select a one-sided invariant check

**Status:** accepted. Grilling of 2026-12-04 ("type support for debugging"), Questions 5 to 8.
The same rules apply to `domino prove` and `domino debug`. The EasyCrypt commands do not change.

A package invariant has two meanings now. On this branch, it holds for the package **template**,
and each import call is an open call. On `keks/ty-params` (siccegge), it holds **in each
composition** that has the package, as the subgame of one package (ADR 0028), with the imports
inlined. The second meaning can succeed where the first fails, when the invariant depends on how
an import behaves. We want to run both and compare them.

We decided:

1. **The flags choose the meaning:**

   | Flags | Check |
   |---|---|
   | `--package P` | template `P`, imports are open calls (as now) |
   | `--game C` | every invariant of composition `C`, parameters free: game and subgame invariants, and the package invariants of each instance as one-package subgames (owner review, 2026-12-05, decision 4) |
   | `--game C --package inst` | only the package invariants of instance `inst` of `C`, as a one-package subgame |
   | add `--claim n` | only the invariant `n` of that scope |

   With `--game`, `--package` takes an **instance** name of `C`; without it, a **template** name.
   A wrong name gets an error that lists `C`'s instances with their templates.
2. **There is no `--subgame` flag.** A subgame invariant declares its subgame, so `--claim`
   already selects it.
3. **`--claim` accepts the short name and the full name.** The short name is the declared name.
   The full name is what siccegge's `prove` prints (`SmtStatementKind::name()`), for example
   `subgame-invariant!<name>!<game>!<inst>-<inst>!`. The resolver generates both names for each
   invariant in scope and compares. It does not parse a name. In `prove`, the wildcard applies to
   both names.
4. **A full name names its game.** Without `--game`, a full name finds its claim in that
   composition, so a failed claim can be copied from `prove` output. With `--package P` alone
   there is no full name, because the template is in no game: the error says to add `--game`.
5. **EasyCrypt keeps its meaning:** the package-invariant lemma is for the template, with open
   calls, until we decide how the EasyCrypt proof changes.
6. **The assumption set follows the scope** (Question 9). `--package P` alone assumes only `P`'s
   own invariants: an open call sees nothing else. Each `--game C` form assumes **all** invariants
   of `C` in the old state (package invariants of its instances, game and subgame invariants)
   plus `no-abort`, and proves the selected one: mutual induction, as siccegge's `prove` does. The
   induction is complete only when every invariant of `C` is checked: plain `--game C` does that,
   and a run narrowed by `--package inst` or `--claim` says so in its report. So
   `--game C --claim <full name of a package invariant>` finds that invariant.

Rejected:

- **`--package` and `--game` conflict (the state before).** Then the per-composition meaning
  cannot be run.
- **`--package` with `--game` takes a template and checks each instance of it.** One command
  would give several runs, and a single instance could not be selected.
- **`--package` accepts an instance name or a template name, whichever matches.** A new instance
  in the `.ssp` file could change what a saved command does.
- **`--subgame <instances>` or `--subgame <invariant name>`.** It adds a flag that `--claim`
  already covers, and one flag would hold two kinds of name.
- **The modular rule everywhere** (`--game C` assumes package invariants that a separate
  `--package` run proves, and no subgame invariants). A `--game C` verdict could then differ from
  siccegge's `prove`.
- **Plain `--game C` checks only the game and subgame invariants** (the first version of this
  ADR). A plain `--game C` run then assumes package invariants that it does not prove, and the
  theorem run of ADR 0031 would need a second form to complete the induction.
- **Assume only `no-abort`.** Invariants that need each other (SPQXDH `keys-kem-honesty` reads
  `kem`) would fail.
- **Parse the full claim name.** Names can contain `-` and `!`, and the format would be copied
  from an experimental branch that can change it.
