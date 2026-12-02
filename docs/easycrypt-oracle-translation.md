# Translating oracle bodies to EasyCrypt

This document describes how a Domino oracle body becomes the body of an EasyCrypt procedure, and
the rules that keep the result short and close to the source. It covers the body only. For packages,
games, routers, invariants and proofs see [easycrypt-export.md](easycrypt-export.md). For how the
debugger reads the result back see [inlined-oracle-ir.md](inlined-oracle-ir.md).

Most of the work is done by one Domino→Domino transform, `easycryptify`
([`src/transforms/easycryptify.rs`](../src/transforms/easycryptify.rs)). The EasyCrypt writer
([`src/writers/easycrypt/package.rs`](../src/writers/easycrypt/package.rs)) then translates its
output one statement at a time and makes no control-flow decisions of its own.

## 1. The problem

Domino and EasyCrypt differ in two ways that matter here.

- **Early exit.** A Domino oracle can `return` or `abort` anywhere. It aborts on an `abort`
  statement, on an `assert` whose condition is false, and on `Unwrap(e)` when `e` is `None`. An
  EasyCrypt procedure has exactly one exit: one `return`, at the end.
- **Abort.** EasyCrypt has no abort. The export encodes it in the return type: an oracle returning
  `T` becomes a procedure returning `T option`, where `None` means abort and `Some v` means a
  return of `v`. An oracle with no return value returns `unit option`, and its return is `Some tt`.

The SMT writer has a similar problem and solves it with `treeify`: it pushes the rest of a block
into both arms of every `if`. That suits SMT, where an `ite` term has no sequencing. EasyCrypt has
sequencing; it only limits the number of exits. `treeify` would cost a lot here: on `Send3` of the
4WHS `KX_noprfkey` package it produced 4 copies of the tail, 12 levels of nesting and 16 empty
branches (story 16). So the EasyCrypt pipeline does not run it.

## 2. Where the translation runs

`EasyCryptTransform` runs the pipeline every theorem transform shares, with `easycryptify` as its
last step ([`src/transforms/theorem_transforms.rs`](../src/transforms/theorem_transforms.rs)):

```text
type_extract → deconstructinvoke → samplify → unwrapify → resolveoracles
→ returnify → loopunroll → sample_max_counter_extractor
→ [treeify: SMT only] → tableinitialize → [easycryptify: EasyCrypt only]
```

`easycryptify` runs after `tableinitialize`, because `tableinitialize` looks for the shape
`T[k] <- invoke …`, which `easycryptify` rewrites.

`DebugTransform`, which the Domino listing of the debugger and `domino inline` use, never runs
`easycryptify`. So the Domino listing still shows `assert (…)`, and only the EasyCrypt listing
shows the `if` that EasyCrypt has. The difference is on purpose.

### 2.1 What `easycryptify` receives

- **`assert c` is not a statement.** The parser desugars it to `if c {} else { abort }`, with an
  empty *then*. The TeX, pseudocode and debug writers recognise this shape and print it back as
  `assert`, so the parser must not change it.
- **Every `Unwrap(e)` has its own statement.** `unwrapify` hoists each one into
  `unwrap-N <- Unwrap(e)` just before the statement that uses it, with a counter per oracle. It
  does not deduplicate: `First[Unwrap(sid)]` in a condition and in the write below it give two
  bindings.
- **Every path ends in a `return` or an `abort`** (`returnify`).
- **No loop survives** except one `loopunroll` could not unroll, which is a hard error.

### 2.2 What `easycryptify` produces

After `easycryptify`, every oracle body satisfies:

1. it contains no `abort`, and exactly one `return`, as its last statement;
2. that `return` returns the local `ec_result`;
3. the signature's return type is `Maybe(T)` where it was `T`.

The output is ordinary Domino that typechecks and behaves like the input. Every copy of a
signature is rewritten together: the oracle's own, its callers' imports, the composition's edges
and exports, and the `Edge` inside every resolved `invoke`. If one copy were missed, a caller's
`None` check would disagree with its callee's type.

An oracle that already returns `Maybe(T)` becomes `Maybe(Maybe(T))`, that is `T option option`.
The outer option is the abort and the inner one is the value.

The transform introduces three locals. They are `Identifier::Generated`, and the writer prints them
as they are:

| Local | Type | Role |
|---|---|---|
| `ec_result` | `Maybe(T)` | The value the oracle returns: `None` until a `return` sets it to `Some v`. |
| `ec_done` | `Bool` | Set when a `return` or an `abort` has happened. Read only by `if (not ec_done)` guards. |
| `ec_r1`, `ec_r2`, … | `Maybe(T')` | The result of an `invoke`, numbered per oracle from 1. |

## 3. The three passes

`lower_oracle` translates one oracle body in three passes:

1. **`guard_unwraps`**: decides which unwraps need a guard, and removes temporaries and duplicate
   guards (stories 17, 18 part B, 70).
2. **`Lowerer::lower`**: produces the single-exit shape without copying any code (story 16).
3. **`prune_done`**: removes every write to `ec_done` that nothing reads, and turns over every
   `if` whose *then* is empty (story 18 part A).

It then wraps the body: `ec_result <- None; ec_done <- false;` at the top and `return ec_result`
at the bottom. The `ec_done <- false` is removed in pass 3 when nothing reads it.

### 3.1 Pass 1: `guard_unwraps`

`x <- Unwrap(e)` does two things: it **aborts** when `e` is `None`, at that exact point, and it
**names a value**. The abort has to stay where it is. The name can go.

So pass 1 turns each unwrap's abort into an explicit `assert`, placed exactly where `unwrapify`
bound the value:

```text
if (not (e == None)) {} else { abort }
```

After that, the `Unwrap` only names a value, and pass 2 never has to handle unwraps: it sees only
asserts. (Story 16 planned a separate lowering case for unwraps. The code does it this way
instead.)

#### Facts

The pass walks the body with a list of **facts**: the operands known to be `Some` at the current
point.

A fact comes from:

- **a guard the pass emits** for an unwrap. It holds for the rest of the block.
- **a `Some` test in the user's code** (story 18): `if (not (e == None))`, `if (e != None)` or
  `assert not (e == None)`. The fact holds inside the *then* branch. It also holds after the `if`,
  when the *else* always ends the oracle and the *then* writes nothing `e` reads. That is the
  `assert` case.
- **the *else* branch of `if (e == None)`** (story 70).

`some_test` and `none_test` recognise only the exact form `e == None`: two operands, `None`
second. Expressions are compared by structure (they carry no span), so the `State[ctr]` of an
`assert` equals the `State[ctr]` of the unwrap after it.

A fact is removed (`kill`) by:

- a write to a local or state field it reads;
- **any** write to a table `T`, for every fact that reads `T[…]`. Keys are not compared;
- for an `invoke`, only a write to the local it binds. An invoke cannot write the caller's state:
  compositions are acyclic, an oracle cannot call its own package, and packages share no state;
- in a `for` body, every write of the body, before the body is walked.

**A fact never leaves the block that made it.** A guard in one branch of an `if` does not cover the
other branch, or the code after the `if`. Moving a guard earlier, above an enclosing `if`, would
abort on a path that never unwrapped.

#### The three rules

1. **Replace the name with the value, and keep the guard.** Delete `unwrap-N` and write
   `Unwrap(e)` at each use. The writer prints it as `oget e`. This is allowed only when
   `inlining_is_sound` finds no write to anything `e` reads between the binding and a use.
2. **Drop a covered guard.** When `e` is already a fact, emit no guard. This turned the four
   `Unwrap(sid)` of `Send3` into one `if (!(sid = None))`, and removed the second `State[ctr]` test
   after `assert not (State[ctr] == None)`.
3. **Keep the temporary when it helps.** It stays when rule 1's check fails, or when `e` has more
   than `MAX_INLINED_UNWRAP_SIZE` (6) expression nodes. No example project reaches that size.
   - A kept temporary is renamed after its operand, `sid_v` for `Unwrap(sid)`, when the operand is
     a plain name and no other kept temporary gets the same name. Otherwise it keeps `unwrap_N`.
   - If that name is already used in the oracle or the package, the export fails with
     `TemporaryNameCollision` and a span. It does not rename silently.

Rules 1 and 2 only delete. No guard is ever created or moved.

#### Table writes whose value is unknown

`T[k] <- e`, where `e : Maybe(V)` is neither `Some(_)` nor `None`, either stores or removes. Before
story 70 this became one EasyCrypt line, `T <- if e = None then rem T k else T.[k <- oget e]`,
which hid a case split inside an expression. `branch_table_write` now writes the two cases out
(ADR 0015):

- when `e` is a fact: `T[k] <- Some(Unwrap(e))`, with no branch;
- otherwise:

  ```text
  if (not (e == None)) { T[k] <- Some(Unwrap(e)) } else { T[k] <- None }
  ```

Neither branch can end the oracle, so pass 2 adds no guard after it. Lockstep can decide this
branch like any other.

### 3.2 Pass 2: `Lowerer::lower`

#### Can a statement end the oracle?

`term_stmt` and `term_block` answer that question with `Never`, `Maybe` or `Always`:

| Statement | Answer |
|---|---|
| `abort`, `return` | `Always` |
| `invoke`, bound or bare | `Maybe` |
| any other assignment or sample, `Unwrap` included | `Never` |
| `if` | `Always` if both branches are `Always`, `Never` if both are `Never`, `Maybe` otherwise |

For a block, the first `Always` makes the block `Always`: what follows it never runs. Otherwise the
block is `Maybe` if any statement is `Maybe`.

#### The walk

`lower` walks a block from left to right. `REST` is the list of statements after the current one.

- **`abort`**: emit `ec_done <- true`. Drop `REST`, which cannot run.
- **`return v`**: emit `ec_result <- Some(v); ec_done <- true`. A return without a value gives
  `Some(())`. Drop `REST`.
- **`x <- invoke O(args)`** or a bare `invoke`: emit

  ```text
  ec_rN <- invoke O(args)
  if (not (ec_rN == None)) {
      x <- Unwrap(ec_rN)        // omitted for a bare invoke
      lower(REST)
  } else {
      ec_done <- true
  }
  ```

  `REST` is **moved** into the guard, not copied. A table target `T[k]` stores
  `Some(Unwrap(ec_rN))`.
- **`if c { A } else { B }`**: four cases, by what `A` and `B` can do.
  - **Both `Always`**: lower both branches and drop `REST`.
  - **`A` is `Always`**: only `B` continues, so move `REST` into the *else*:
    `if c { lower(A) } else { lower(B ++ REST) }`.
  - **`B` is `Always`**: move `REST` into the *then*. This is the `assert` case:
    `assert c; REST` becomes `if (c) { REST } else { ec_done <- true }`, with one branch and no
    empty block.
  - **Neither is `Always`**: lower `A` and `B` separately.
    - If either can end the oracle, this `if` **joins two live paths**, and one of them may already
      have ended. This is the only place the flag is used: emit `if (not ec_done) { lower(REST) }`
      after the `if`.
    - Otherwise leave `REST` where it is: no guard, no nesting.
- **Anything else** (an assignment, a sample): emit it unchanged and continue.

This gives three properties:

- **No statement is copied.** `REST` is always moved.
- **No abort moves.** Every guard is where the aborting statement was. A state write before an
  abort still happens, and a write after it still does not.
- **The flag appears only at a real join.** Most oracles have none.

### 3.3 Pass 3: `prune_done`

Before story 18, one `if (not ec_done)` anywhere in an oracle kept every `ec_done` write in it.
Pass 3 now computes, backwards over the tree (which has no loops), whether the flag can still be
read:

- a write `ec_done <- v` is kept only when a later done guard can read it, and after it the flag
  is no longer live;
- a done guard makes the flag live before it;
- an ordinary `if` is live before it when either branch is.

The pass starts with "not live" at the end of the body, because `return ec_result` does not read
the flag. An oracle with no done guard therefore loses `ec_done` entirely: every write and its
`var` line. A debug assertion, `ec_done_is_only_read_by_done_guards`, checks that nothing else
reads the flag. Without it, the pruning would not be safe.

In the same pass, `flip_if_then_empty` turns any `if` with an empty *then* and a non-empty *else*
into `if (not c) { else }`, and writes `not (not c)` as `c`. An `if` with two empty branches is
kept. Nothing is needed for an empty *else*, because the writer leaves it out. This fixes an
`assert` at the end of a block inside a join, for example `MAC` in `Pkg_CR`:

```ec
if (!(d_MACinverse.[y] = None \/ d_MACinverse.[y] = Some (k, nonce, i))) {
  ec_done <- true;
}
```

Measured in story 18: the number of `ec_done <- true` lines went from 158 to 58 over the Full4WHS
packages, and from 31 to 8 in `Pkg_KX.ec`.

## 4. Checks

- **`every_unwrap_is_guarded`** (a debug assertion): every `Unwrap(e)` left in the body is inside
  the *then* of an `if (not (e == None))` or the *else* of an `if (e == None)`. This is what rule 2
  and the `assert` facts rely on. The assert facts hold because the "`B` is `Always`" case of pass 2
  moves `REST`, and every unwrap in it, into the *then* of that same `if`.
- **`ec_done_is_only_read_by_done_guards`** (a debug assertion): see §3.3.
- **The differential test**,
  [`src/debug/easycryptify_differential.rs`](../src/debug/easycryptify_differential.rs)
  (`#[ignore]`, needs cvc5). It runs each oracle through the treeified pipeline and through the
  easycryptified one, symbolically, and asks cvc5 whether the two can disagree. They agree when:
  - one aborts exactly when the other returns `None`;
  - one returns `v` exactly when the other returns `Some v`;
  - the package state afterwards is the same.

  This test matters most for the dangerous kind of bug. A wrongly dropped guard makes an oracle
  abort less often, which never shows up as an EasyCrypt compile error.
- **`easycrypt compile`** on every golden file under `testdata/easycrypt/`.

## 5. The writer

`build_proc` and `OracleTranslator` in
[`src/writers/easycrypt/package.rs`](../src/writers/easycrypt/package.rs) translate the
easycryptified body.

**Statements.**

- One Domino statement becomes one EasyCrypt statement. `abort`, a `return` before the end and
  `for` cannot occur (`unreachable!`). The last `return` becomes the procedure's
  `return ec_result;`.
- An `if` with an empty *else* is printed with no `else`.
- `x <- Unwrap(e)` becomes `x <- oget e;`. An `Unwrap` inside an expression becomes `oget e` in
  place.
- `x <- invoke O(args)` was bound to `ec_rN` by `easycryptify`, and becomes
  `ec_rN <@ O.d_<import>(args);`. The module is always the functor parameter `O`, and the name is
  the caller's import name; the composition's adapter maps it to the callee.

**Table writes.** By now a table write's value is always `Some(_)` or `None`:

- `T[k] <- Some(v)` becomes `T.[k] <- v;`, without the `Some`;
- `T[k] <- None` becomes `T <- rem T k;`.

**Samplings** (`translate_sample`). `x <-$ Bits(n)` becomes `x <$ dbits_n;`. Two kinds of target
go through a temporary `ec_s<N>`, declared with the other locals:

- **a table entry**, which EasyCrypt cannot sample into: `ec_s1 <$ dbits_n; T.[k] <- ec_s1;`;
- **a name that already holds a value** (story 112): an oracle argument, a state field, or a local
  some earlier statement writes, on any branch. The prover's `seq` post at a sampling is
  `#pre /\ …`, and `#pre` can hold a fact about the old value (`key{2} = kmac{2}`). Sampling
  straight into the name would make that post false. With the temporary, the old value's facts
  stay true until the copy, which `sp` takes.

A local that nothing has written yet is sampled into directly.

**Locals.** `collect_locals` declares each local once, keyed by its EasyCrypt name. A state field
is a module variable and gets no `var`. An argument the body writes is not declared again, since
EasyCrypt rejects a `var` with the name of a parameter (story 96).

**Names** ([`src/writers/easycrypt/names.rs`](../src/writers/easycrypt/names.rs)).

- `easycryptify`'s locals (`ec_result`, `ec_done`, `ec_r<N>`) and the `ec_s<N>` temporaries are
  printed as they are. The `ec_` prefix is reserved for them: a user name that starts with it is
  escaped (`ec_foo` → `d_ec_foo`), so the two cannot collide.
- Other names get a `d_` prefix when they start with a capital letter, are an EasyCrypt keyword,
  or are a bare `_`: `LTK` → `d_LTK`, `NewKey` → `d_NewKey`, `return` → `d_return`. A `-` becomes
  `_`.

**Expressions** ([`src/writers/easycrypt/render.rs`](../src/writers/easycrypt/render.rs)).

- `None` is printed without its type (story 12). The type stays in the AST, for the debugger.
  Before this change, `KX.ec` had 65 annotations like `None<:…>`, some with an 11-element tuple
  type. Every position the export writes a `None` in has a known type; if a new one does not,
  `easycrypt compile` on its golden fails.
- Parentheses are added only where operator precedence needs them.

## 6. Abort across oracles

Only the router (`Game_<Comp>`) has an abort flag; package modules have none. Inside a package, a
callee's abort reaches its caller through the `ec_rN` guard of §3.2. The router passes each
exported oracle through
([`guarded_export_proc`](../src/writers/easycrypt/game.rs)):

```ec
proc d_NewKey(ltk : bits_n option) : int option = {
  var ec_result : int option <- None;
  if (!abort_flag) {
    ec_result <@ Pkg_Inst_KX.d_NewKey(ltk);
    if (ec_result = None) {
      abort_flag <- true;
    }
  }
  return ec_result;
}
```

So once one oracle call has aborted, every later call returns `None`, as Domino's abort requires.

## 7. Example: `KX::Send4`

Domino source (`example-projects/4WHS/packages/KX.pkg.ssp`):

```text
assert not (State[ctr] == None);
state <- Unwrap(State[ctr]);
return <- invoke Run4(state,msg);
(state,msg_) <- parse return;
State[ctr] <- Some(state);
(_U,_u,_V,_ltk,acc,_k,_ni,_nr,_kmac,sid,_mess) <- parse state;
if (acc == Some(true)) {
    if (First[Unwrap(sid)] == None) {
        First[Unwrap(sid)] <- Some(ctr);
    } else {
        if (Second[Unwrap(sid)] == None) {
            Second[Unwrap(sid)] <- Some(ctr);
        }
    }
}
return msg_;
```

Generated EasyCrypt
([`testdata/easycrypt/story03/4WHS/Pkg_KX.ec`](../testdata/easycrypt/story03/4WHS/Pkg_KX.ec),
`var` lines left out):

```ec
ec_result <- None;
ec_done <- false;
if (!(d_State.[ctr] = None)) {             (* the assert; its fact covers Unwrap(State[ctr]) *)
  state <- oget d_State.[ctr];             (* unwrap-1 replaced by its value; no second guard *)
  ec_r1 <@ O.d_Run4(state, msg);
  if (!(ec_r1 = None)) {                   (* call-result guard; the rest moved inside *)
    d_return <- oget ec_r1;
    (state, msg_) <- d_return;
    d_State.[ctr] <- state;                (* T[k] <- Some(v) is T.[k] <- v *)
    (_U, _u, _V, _ltk, acc, _k, _ni, _nr, _kmac, sid, _mess) <- state;
    if (acc = Some true) {
      if (!(sid = None)) {                 (* one guard for the four Unwrap(sid) *)
        if (d_First.[oget sid] = None) {
          d_First.[oget sid] <- ctr;
        } else {
          if (d_Second.[oget sid] = None) {
            d_Second.[oget sid] <- ctr;
          }
        }
      } else {
        ec_done <- true;                   (* kept: the guard below reads it *)
      }
    }
    if (!ec_done) {                        (* the only join: the acc branch may have aborted *)
      ec_result <- Some msg_;              (* its ec_done <- true was pruned *)
    }
  }
}
return ec_result;
```

The two outer guards have no `else { ec_done <- true; }`: those writes were never read, and pass 3
removed them. `Send1`, which has no join, has no `ec_done` at all and follows the Domino source line
for line.

`Send3` of `KX_nochecks`, measured in the reports of stories 16 and 17:

| | lines | `if`s | depth | empty branches | copies of the tail | `unwrap_N` |
|---|---|---|---|---|---|---|
| before story 16 | 79 | 10 | 9 | 7 | 4 | 5 |
| after story 17 | 56 | 8 | 7 | 0 | 1 | 0 |

## 8. Not done

These were decided against or deferred:

- **Conjunctions.** `AtLeast` tests `!(d_First.[sid] = None)` inside an `/\` and then again on its
  own. Treating one conjunct as a fact would also need a change to `every_unwrap_is_guarded`.
- **Conditions implied by earlier ones** in general, **merging adjacent guards**
  (`if c1 { if c2 { … } }` into `if (c1 /\ c2)`), and **reasoning that two table keys differ**
  (story 16 §7).
- **The fact after `if (e == None) { abort }`.** A fact comes from the *else* of `if (e == None)`,
  but only the `not (e == None)` form gives a fact for the code after the `if`. So
  `if (x == None) { abort } y <- Unwrap(x)` still gets a second guard. This comes from reading the
  code; no test covers it yet.

## 9. History

| Story | What it added |
|---|---|
| 03 | The first oracle translation: early return and abort by nesting, the `T option` encoding. |
| 12 | `None` printed without its type. |
| 16 | `easycryptify`: the single-exit shape without copying code. |
| 17 | `unwrap_N` temporaries replaced by their values; duplicate unwrap guards removed. |
| 18 | Dead `ec_done` writes removed; empty *then* branches turned over; the user's `None` tests as facts. |
| 70 (ADR 0015) | A table write with an unknown value becomes a branch. |
| 96 | An argument the body writes is not declared again. |
| 112 | A sampling into a name that already holds a value goes through a temporary. |

The stories and their implementation reports are in [`stories/easycrypt/`](stories/easycrypt/).
