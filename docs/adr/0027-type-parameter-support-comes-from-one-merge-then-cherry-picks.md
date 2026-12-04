# Type parameter support comes from one merge, then cherry-picks

**Status:** accepted. Grilling of 2026-12-04 ("type support for debugging"), Question 2.

The type parameter work (parser, type checker, instantiation, sort name mangling) lives on
`keks/ty-params`. A teammate develops it and often rebases it onto `main`. This branch
(`amir/easycrypt-export`) has the debugger and must not grow a second copy of that work. We cannot
change `main`, and the type work will not go to `main` soon.

We decided:

1. **Merge `domino-repo/keks/ty-params` into this branch once.** This is the base of the type
   support.
2. **Cherry-pick the three mangling fixes** that exist on `myorigin/keks/ty-params` and not on
   `domino-repo/keks/ty-params`:
   - `fd9c1363` mangle package consts datatype by params and types,
   - `24420d14` mangle game consts and game state datatypes by types,
   - `9116635d` resolve consts to their theorem values in instance names.
3. **After that, take new commits of `keks/ty-params` by cherry-pick**, one by one, when a story
   needs them. We do not merge that branch again.
4. **New type code on this branch stays behind one seam:** the map from a type parameter to a
   sort (ADR 0026, point 5). That keeps the area of conflict with the teammate's code small.

Rejected:

- **A merge at each sync.** The branch gets rebased, so each merge brings in a new copy of the
  same commits, and the earlier merge gives Git no better merge base.
- **A squash-sync script with `rerere`, a tag for each synced tip and a `range-diff` review.** It
  works, but it is more process than we need now. If cherry-picks become hard, we can come back
  to it.
- **A branch based on `keks/ty-params`.** Our debugger work would then depend on a base that gets
  rewritten.
- **Our own type support.** That is the second copy that we want to avoid.
- **Ask for the type core to go to `main` first.** It is not possible now.
