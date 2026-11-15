# Naming convention

  - `XOps A` means that type `A` provides the same operations as `X`
  - `XArrayOps As` means that `As` provides array bulk `X` operations
  - `XTensorOps As` means that `As` provides tensor bulk `X` operations
  - `XOps` classes carry the data and only the laws of the data, stated literally with default
    proofs `by intros; rfl`, like `ArrayType`, which has no `LawfulArrayType` (e.g.
    `RCOps.re_make`, `ROps.im_eq_zero`). Laws of arithmetic functions are never fields of an
    `XOps` class, even where they hold literally: they fix an evaluation, and signed zeros make
    them differ between real and complex scalars.
  - `LawfulXOps A` classes carry the arithmetic laws of an exact model, order, and anything NaN or
    `±∞` breaks (e.g. `LawfulRCOps.toComplex_mul`). `LawfulRoundingXOps A` classes carry the
    laws of floating-point evaluation, including the ones that hold exactly (e.g.
    `LawfulRoundingRCOps.re_add`, `LawfulRoundingROps.star_eq`).
  - Laws that hold for every instance of a subfamily go in a small Prop mixin, e.g.
    `ComplexPairOps` (`im (make a b) = b`, true for complex pairs, false on real scalars).
  - A law is never a hypothesis of a theorem: if a theorem needs it, it belongs in one of the
    classes above.

# How the class families fit together

* **Programs take `XOps`** (`ROps`, `RCOps`, `TensorRingOps`, …): the data and the literal laws that hold at floats.
* **`ToReal R`** is the noncomputable `toReal : R → ℝ`. It is a parameter of the law classes, never a parent, so
  a program never depends on it.
* **`LawfulXOps`** is the exact model: `toReal` is a bijective homomorphism (`LawfulROps`, `LawfulRCOps`,
  `LawfulTensorRingOps`). Instances exist at `ℝ`, `ℂ` and `Array` storage (`instLawfulTensorRingOpsArray`), never
  at float storage.
* **`LawfulRoundingXOps`** holds the laws of float evaluation: bounds against `toReal`, plus the operations that
  are exact. The exact models are rounding models with `u = η = 0` (`LawfulROps.toLawfulRoundingROps`), so a
  bound stated under `LawfulRoundingROps` covers `ℝ` as well as the floats.
* **`LawfulTensorKernelOps`, `LawfulComplexTensorKernelOps`** are lawful on every storage, floats included: their
  laws only fix the evaluation order of the maps and reductions.
* **`ElementaryFnAccuracy R`** (`exp`, `log`, `sin`, …) is an assumption a theorem takes as an instance
  hypothesis. It has no float instance, because core calls libm; at `ℝ` its budget is `0`.

| class | instances |
|---|---|
| `LawfulROps` | `ℝ` |
| `LawfulRCOps` | `ℝ`, `ℂ` |
| `LawfulTensorRingOps` | `Array` storage |
| `LawfulRoundingROps` | `Float64`, `Float32`, and every `LawfulROps` |
| `LawfulRoundingRCOps` | `Complex64`, `Complex32`, `ℂ` |
| `LawfulRoundingTensorRingOps` | `Buffer Float64`, `Buffer Float32`, `Array ℝ` |
| `LawfulRoundingComplexTensorRingOps` | `Buffer Complex64`, `Buffer Complex32`, `Array ℂ` |
| `LawfulTensorKernelOps`, `LawfulComplexTensorKernelOps` | every storage |

**What a float fact may say.** It must hold for every IEEE evaluation, in any order, with or without FMA: bounds
against `toReal`, the exactness of `neg`, `abs`, `max`, `min`, the comparisons, `floor`, `ceil`, `round` and
`0 + a`, and finiteness. Never an identity that fixes the evaluation, not even `axpy a x y = a * x + y`.

**Binders.** A program, an exact theorem and a bound:

```lean
def prog {R : Type} [ROps R] (x : R) : R := ...                           -- computation only
theorem exact {R : Type} [ROps R] [ToReal R] [LawfulROps R] ...          -- exact at ℝ
theorem bound {R : Type} [ROps R] [ToReal R] [LawfulRoundingROps R] ...  -- floats and ℝ
```

# Layout

NumLean is organised by topic. A folder `NumLean/<Topic>/` holds everything the library offers on that
topic, in three tiers, and `NumLean/<Topic>.lean` imports all of it. The file map is `AGENTS.md`, generated
by `scripts/lint-layout.sh --agents`.

## The three tiers

* **Tier 1, to read: `X.lean`.** The classes, types, definitions and notation of one topic, with the
  statements that say what they mean or guarantee. A file is at most about 300 lines. Reading tier 1 is
  enough to know what a topic offers; each file starts with what it offers and where its lemmas are.
* **Tier 2, to search: `XLemmas.lean`** next to `X.lean` (a folder `XLemmas/` when it grows past about 500
  lines). Public lemmas used by name or by `simp`, and routine instances. Other tier-2 forms are the
  folders `Bridge/` (connections to Mathlib's structures), `Instances/`, and a folder named after a tier-1
  file that has content of its own (`Index/HTuple/`, `Storage/HasFlatRepr/`, `Scalar/AdaptiveFloat/`).
* **Tier 3, not to read: `Internal/`.** Proofs, loop bodies and their invariants, unsafe and native
  run-time code, proof toolkits, per-type tables. It can be imported and reused, but nothing there is
  needed to understand the API.

`scripts/lint-layout.sh` prints the tier of each file by these rules, the files over the size limits, and
the lines per topic.

## What goes where

* A tier-1 theorem with a long proof keeps its statement and docstring in tier 1 and reads
  `:= Internal.<name> …`; the proof is a theorem of the same name in `Internal/`.
* The logical definition of an operation is in tier 1; its run-time body (`@[implemented_by]`, `@[extern]`,
  unsafe code) is in `Internal/`. Generated code is checked by the IR tests and `scripts/codegen_check.py`.
* Tier 1 lists, in one line each, the instances a reader should know about (a scalar satisfies a contract,
  `Tensor` is a module); the constructions are in tiers 2 and 3.
* Imports follow the folders, not the tiers: any file may import an `Internal/` file.
* `scripts/fix-imports.sh` generates the umbrella `Topic.lean` of each topic, which imports every module
  of the folder, and `NumLean.lean`, which imports the topics. Import `NumLean` or a topic umbrella.

## The folders

* `Algebra/`: the operation classes of groups, rings, fields, modules, norms and matrix products, and their
  bridges to Mathlib.
* `Scalar/`: the scalar classes (`ROps`, `RCOps`, `ToReal`, the model bundles) and the scalar types:
  `Float64`, `Float32`, `Complex64`, `Complex32`, `ℝ`, `ℂ`, the integers, `DoubleDouble`, `AdaptiveFloat`.
* `Rounding/`: all rounding material, the laws of floating-point evaluation and the error bounds, so that
  the rest of the library reads as exact arithmetic. The IEEE layer is in `Rounding/Internal/IEEE/`.
* `Index/`: index types, hierarchical tuples (`HTuple`), shapes, layouts, ranges and orders.
* `Loop/`: the `Fold` class, range folds and the `for_all` loop notation.
* `Storage/`: packed arrays of scalars: `ByteRepr`, `HasFlatRepr`, `Buffer`, `SetElem`, `CopyInto`.
* `Interface/`: the contract between `Tensor` and an implementation of storage and compute: `ArrayType`,
  `TensorType`, `TensorAlgebra`, `TensorKernel`, `TensorScatter`. `Spec/` has the `Vector` reference
  definitions that the laws are stated against; `Host.lean` lists the host CPU instances, which are in
  `Host/Internal/`. A class belongs here only if the author of an implementation has to provide or read it.
* `Kernel/`: kernel expressions, their C printers and the `compile_kernel` tactic.
* `Tensor/`: `Tensor`, its notation, views, reshapes, gathers, scatters and maps, and under `Algebra/` its
  products and its module and normed structures.
* `SmallTensor/`: tensors of static shape that live in registers, with determinant, permanent and cross
  product.
* `Algorithms/`: example algorithms written once for every scalar (`linearInterp`, `logsumexp`, `softmax`).
* Not tiered: `Mathlib/` (results that Mathlib does not have, in Mathlib's folder structure and with no
  NumLean type), `Meta/` (metaprogramming helpers) and `Tactic/` (tactics).
