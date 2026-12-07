---
name: code-structure
description: Use when adding, moving, splitting or reviewing NumLean files and declarations — where a definition, theorem or instance goes, how API files and lemma files are split, the `Lemmas` namespace, file sizes, docstrings and imports. Also the rubric to grade a topic folder's layout (the reference is `NumLean/Tensor/`).
---

# How to structure NumLean code

NumLean is read by people who want to know **what they can call**, and searched by people (and
`simp`) who need **what is true about it**. The two audiences get different files. `NumLean/Tensor/`
is the reference layout; when in doubt, copy what it does.

The three tiers (tier 1 `X.lean` and `X/Y.lean`, tier 2 `XLemmas.lean`/`Bridge/`/`Instances/`, tier 3
`Internal/`) are defined in `docs/design/overview.md`; this rubric says how to use them.

## The rules

### 1. API files hold the functions, not the theorems

A tier-1 file `X.lean` contains what a user calls or names: structures, classes, `def`s, notation,
and the instances of the types it declares (`GetElem`, `Inhabited`, `ToString`, …). Reading it is
enough to know what the topic offers.

Theorems go to `XLemmas.lean` next to it. The only theorems allowed in a tier-1 file are the ones its
own definitions cannot do without:

* proof obligations of definitions (bounds, size proofs): `Tensor.Lemmas.lt_size_data`,
  `Lemmas.Offsets.start_add_segmentLength_le`, `Lemmas.NDArray.pushShape_eq`;
* `@[csimp]` lemmas, which must be imported wherever the code is compiled (`Lemmas.get_eq_getImpl`);
* `@[grind]`/`@[simp]` lemmas that later definitions' `by grind`/`by simp` side conditions need
  (`Lemmas.InjectiveView.injective_flatLayout`).

Put them in a short block headed `/-! ### Proof obligations … -/` right before their first use, and
give each a docstring saying which definition needs it. The module docstring names them.

### 2. Theorems are in the `Lemmas` namespace

Every theorem about a type `T` is named `T.Lemmas.foo`, and nested types go **below** `Lemmas`:

```lean
NumLean.Tensor.Lemmas.getElem_ofFn          -- about `Tensor`
NumLean.Tensor.Lemmas.View.getElem_extract  -- about `Tensor.View`, not `Tensor.View.Lemmas.…`
```

Why: dot completion (`x.`) lists exactly the declarations whose name prefix is the type's name, so
`T.Lemmas.*` is hidden and `x.` shows functions to call. Nesting the types below `Lemmas` means one
`open NumLean.Tensor.Lemmas` gives back every short name (`getElem_ofFn`, `View.getElem_extract`).

This applies to proof obligations kept in tier 1 too (write `theorem Lemmas.foo`, or
`theorem _root_.NumLean.Tensor.Lemmas.View.foo` inside a nested namespace). Exceptions that cannot be
moved: structure fields of `Prop` type (`size_data`, `valid`), generated lemmas (`mk.injEq`, the
`…_iff` of `@[mk_iff]`), `Prop`-valued instances. Lemmas stated about another type keep that type's
namespace (`Idx.getElem_eq_getElem_val`, `HasFlatRepr.getElem_toVector_tensor`).

A lemma file is laid out as

```lean
@[expose] public section

namespace NumLean.Tensor.Lemmas

variable …

theorem getElem_ofFn … := …

namespace View

open NumLean.Tensor.View   -- so `extract`, `index`, … resolve by their short names

theorem getElem_extract … := …

end View

end NumLean.Tensor.Lemmas
```

Consequences to keep in mind:

* A theorem used with dot notation (`xs.lt_size_data hk`) must be called as `lt_size_data xs hk`.
* Inside `namespace …Lemmas.View`, a short name that exists both in `Tensor` and in `Tensor.View`
  resolves to the outer one (`set` is `Tensor.set`): write `InjectiveView.set`.
* `open …Lemmas` can make a name ambiguous with a root Mathlib lemma (`zsmul_eq_smul`): write
  `Lemmas.zsmul_eq_smul`.

### 3. Group functions by level, not one file per function

A file with one function and two theorems is too small. Group the functions of a topic into a few
API files by level of abstraction, each with its lemma file:

| `Tensor/` file | level |
|---|---|
| `Basic.lean` | the type: access, construction, conversion, `reindex`/`reshape` |
| `Operations.lean` | functions built on it: tensors of tensors, growing, `transpose`, maps and reductions, real/imaginary parts |
| `Indirect.lean` | access through index maps: gather, scatter, ragged tensors, bucketing |
| `LinAlg.lean` | products, of tensors and of views |

A **type** with its own API gets its own file (`View.lean`, `Lookup.lean`, `NDArray.lean`), and so does
anything that a lower layer imports (`Lookup.lean`: `Interface/` uses `LookupMap`, so it cannot live
in `Indirect.lean`, which imports `Interface/`).

A type or subject whose API spans several files gets a **folder named after it, next to its core
file**, as in Mathlib: `Foo.lean` holds the type and its basic API, and `Foo/Bar.lean` builds on it,
each with its lemma file beside it (`Foo/BarLemmas.lean`). The files of `Foo/` are tier 1 like any
other API file. In `Index/`:

```
HTuple.lean  HTupleLemmas.lean      -- the type
HTuple/      Notation, Map, Algebra, Order, Refines, Range  (+ …Lemmas)
FinHTuple.lean  FinHTupleLemmas.lean
FinHTuple/   Map (+ MapLemmas)
Idx.lean  IdxLemmas.lean
Idx/         Machine, Instances (+ …Lemmas)
```

Prefer the folder to a run of prefixed names (`HTupleAlgebra.lean`, `HTupleOrder.lean`, …): when
several files of a topic share a prefix, they want a folder. The module names follow
(`NumLean.Index.HTuple.Algebra`); the namespaces do not change.

Inside a grouped file, each former topic is a section with a heading and the old module docstring
as its text, and its own `variable`s:

```lean
/-! ## Growing a tensor along its leading axis

`Tensor.push` adds one element to a vector, … -/

section Append

variable …

def push … := …

end Append
```

### 4. Declarations live with what they are about

* A definition goes next to the definitions it is about, in the lowest folder whose concepts it
  uses. `IndexTypeOfShape` (shape → index type) lives in `Index/Shape.lean` next to
  `indexTypeOfShape`, not in `Tensor/`.
* **Instances of data classes are declared in a public (tier-1) file**, never only in `Internal/`
  or in an `Instances/` folder, and never just announced by a docstring over an `import` of an
  internal file. The declaration may be a single call into `Internal/` when the construction is
  long (`instance instModule … := Bridge.instModuleOfOps`, `instance : SMul R (Tensor X I) :=
  ⟨Internal.realScal⟩`): the reader sees *that* the instance exists, and where it comes from. Native
  or specialised versions (`instSMulRealComplex64`) are declared next to the generic one.
* **Instances of `Prop`-valued classes** (laws: `LawfulSetElem`, `LawfulModuleOps`, `LawfulAxpy`) are
  theorems, so they may live in the lemma file, next to the lemmas their proofs use
  (`LawfulSetElem (Tensor X I) I` in `BasicLemmas.lean`, `instLawfulModuleOps` in
  `Algebra/ModuleLemmas.lean`). The public file says where they are. A data instance built from
  them (`AddCommGroup` from the lawful ops) is still declared in the public file, which then imports
  the lemma file.
* Helper definitions used only by proofs stay with the proofs (lemma file or `Internal/`, often
  `private`).
* Run-time bodies (`@[implemented_by]`, `unsafe`, `@[extern]`) and long proofs go to `Internal/`.

### 5. Docstrings say what is offered and where the rest is

* Every file starts with a module docstring: a `#` heading (it becomes the line in `docs/STRUCTURE.md`),
  then a bullet list of what the file offers, then where the theorems are ("The theorems are in
  `Tensor/OperationsLemmas.lean`, in the namespace `Tensor.Lemmas`") and the proof obligations kept
  here.
* A lemma file's docstring lists its main lemmas by name.
* Every public `def` has a docstring.
* The topic umbrella (`NumLean/Tensor.lean`) has a short map of the folder.

### 5a. Notation

Write the types with the library's notation, in code and in docstrings: `R^[m, n]` for
`Tensor R (Fin m × Fin n)`, `R^⟦m, n⟧` for `SmallTensor R h(m, n)` (nested shapes `R^⟦(m, n), k⟧`).
Both are printed that way, so the source reads like the goals. `R^⟦…⟧` binds like an exponent:
`List ℝ^⟦n⟧` is `List (ℝ^⟦n⟧)`.

### 6. Sizes

There is no hard line limit: a file is split because it has more than one subject, not because it
reached a number. As a rule of thumb, a file past about 1000 lines deserves a look and one past
2000 most likely wants splitting (an API file by level, a lemma file into a folder `XLemmas/`).
`scripts/lint-layout.sh` lists the files over 1000 lines as candidates, not as violations. Never
cut documentation to make a file shorter.

### 7. Imports

* `XLemmas.lean` imports `X.lean` and lemma files of lower levels. An API file may import lower
  lemma files when its proof obligations need them.
* Replacing an import of `X` by `XLemmas` never creates a cycle, because `XLemmas` imports only `X`
  and what `X` imported. Moving a declaration *up* (into a file that imports more) can: check who
  imports its old file.
* Keep the simp set of importers stable: if a file used the simp lemmas of `X` and they moved to
  `XLemmas`, import `XLemmas`.
* `scripts/fix-imports.sh` maintains the umbrellas; run it after adding or removing files.

## The rubric

Grade a topic folder (or a change) against these checks. Each is pass/fail; a folder in good shape
passes all of them, and every failure needs a stated reason.

**API files (tier 1)**
1. Contain no theorem except proof obligations, `@[csimp]` and side-condition lemmas, each named
   `Lemmas.…`, documented, and listed in the module docstring.
2. No file holds just one or two functions; small topics are sections of a grouped file.
3. Each file is one level of abstraction; a reader can say in one sentence what it is for.
   Several files of one type or subject sit in a folder named after it (`HTuple/`), next to its core
   file (`HTuple.lean`), not as a run of prefixed names.
4. Every public `def` has a docstring; the module docstring lists the functions and says where the
   theorems are.
5. Not oversized: a file past about 1000 lines has one subject, and one past 2000 has a stated
   reason not to be split.

**Lemma files (tier 2)**
6. Every theorem about the topic's types is in `T.Lemmas` (nested types as `T.Lemmas.Sub`).
7. Each API file `X.lean` has its lemmas in `XLemmas.lean` (or `XLemmas/`), and nowhere else except
   `Internal/` proofs.
8. The docstring names the main lemmas; a lemma file past about 2000 lines is a folder `XLemmas/`
   or has a stated reason not to be.

**Placement**
9. Each declaration is in the lowest folder whose concepts it uses (nothing Index-only under
   `Tensor/`).
10. Every instance of a data class is declared in a public file (a one-line call into `Internal/`
    is fine); instances of `Prop`-valued classes are in the public file or the lemma file. No
    `Instances/` folder, no instance announced only by importing an internal file.
11. Run-time bodies and long proofs are in `Internal/`.

**Health**
12. `lake build NumLeanAll Tests` passes with no new warnings.
13. `scripts/fix-imports.sh` changes nothing, and `scripts/lint-layout.sh --structure` reproduces
    `docs/STRUCTURE.md`.
14. No theorem other than the exceptions of rule 2 is directly under a type's namespace. Check it
    with a script like the one below.

15. Types are written `R^[…]` and `R^⟦…⟧`, not `Tensor R (Fin …)` or `SmallTensor R h(…)` (rule 5a).

```lean
import NumLean.Tensor
open Lean in
#eval show MetaM Unit from do
  for t in [`NumLean.Tensor, `NumLean.Tensor.View, `NumLean.Tensor.NDArray] do
    let thms := (← getEnv).constants.toList.filterMap fun (n, ci) =>
      if n.getPrefix == t && !n.isInternalDetail && ci matches .thmInfo _ then some n else none
    IO.println s!"{t}: {thms}"   -- expect only fields, `…_iff` of `@[mk_iff]` and instances
```

## Migrating an existing folder

The `Tensor/` migration went in this order, building after each step:

1. Bottom layer first (`Basic` + its lemmas), then each level that imports it.
2. For each level: write the grouped API file and its lemma file, keep the proof obligations,
   delete the old files, redirect their importers (`import X` → the new file; when unsure, the lemma
   file), and update references to moved theorems everywhere: `T.foo` → `T.Lemmas.foo`, dot calls
   `x.foo` → `foo x`, and `open NumLean.T.Lemmas` where short names are used.
3. Files that are already all lemmas or all `Internal/`: rename the theorems into `Lemmas` in place.
4. Update docstrings that name moved files, the umbrella, `docs/design/overview.md` if a convention
   changed, and regenerate `docs/STRUCTURE.md`.
5. Run the checks of the rubric.

Expect, and fix: ambiguous short names after `open …Lemmas`, simp sets that lost lemmas when a file
stopped importing them, and sections left open at the end of a moved file (`section X` with no `end`
works only at the end of a file).
