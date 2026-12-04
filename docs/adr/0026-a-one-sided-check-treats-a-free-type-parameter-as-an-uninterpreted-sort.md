# A one-sided check treats a free type parameter as an uninterpreted sort

**Status:** accepted. Grilling of 2026-12-04 ("type support for debugging"), Questions 1 and 3.

A game invariant or a package invariant must hold for every type that a type parameter can take.
The debugger checks these invariants in two modes. Inside an equivalence, the two game instances
bind every type parameter to a concrete type. In one-sided execution, the parameters of the
composition or of the package are free, and the check is the stronger claim. `keks/ty-params` has
only the monomorphic mode: it puts the concrete types of an instance into the sort names
(`fd9c1363`, `24420d14`). No code declares a sort for a free type parameter.

We decided:

1. **In a one-sided check, each free type parameter is one uninterpreted sort**,
   `(declare-sort TypeParam_<Owner>_<Name> 0)`, with no cardinality constraint. SMT-LIB reads an
   uninterpreted sort as a non-empty set of any size. An `unsat` result therefore proves the
   invariant for every non-empty type: `()`, `Bool`, `Integer`, and tuples and tables of them.
   The owner is the composition or the package (ADR 0021).
2. **Cardinality changes only the counterexample, not soundness.** A model where the sort has one
   element is a real failure at `T = ()`. It is not a false failure.
3. **The check is sound only while `T` is opaque.** The code and the invariant may move values of
   `T` and compare them with `=`. They may not use an operation that only some types have, such as
   `<`. This is parametricity (Reynolds, Wadler). The type checker must enforce it.
4. **Inside an equivalence, nothing changes.** The instance binds `T`, and the mangled concrete
   sort of `keks/ty-params` is the correct sort.
5. **The invariant file always uses the parameter name** (`Domain`). `SmtRewrite` owns the map
   from a parameter name to a sort. In an equivalence, the instance fills that map. In a one-sided
   check, the owner's free sorts fill it. Only the code that fills the map knows the mode. No
   caller learns it.

6. **A query with a free sort runs with finite model finding** (story 39). Without it, cvc5
   answers `unknown` where a small model exists, so a wrong invariant has no counterexample. The
   base declarations add `(set-option :finite-model-find true)` when they declare a free sort. An
   `unsat` answer stays a proof for every size. An equivalence has no free sort and no option.

Rejected:

- **Monomorphize the one-sided check** for each instantiation that the project uses. It proves
  less than "for every type", it repeats mode 1, and the number of checks grows with the number
  of game instances.
- **Bounded enumeration** (`T ∈ {(), Bool}`, or finite model finding with `|T| ≤ k`). It proves
  nothing for infinite types. It can come back later, as an aid to find counterexamples only.
- **A polymorphic invariant through SMT-LIB 2.7 `declare-sort-parameter`.** The standard is a
  draft, solver support is not stable, and mode 1 would still need the monomorphic rewrite. The
  same claim would have two encodings.
- **The author writes the mangled sort name.** That leaks Domino's internal naming into user
  files, and the same invariant would need different text in each mode.

EasyCrypt export of typed games is out of scope. An abstract `type t.` in a theory that is cloned
for each instance is the likely shape later.
