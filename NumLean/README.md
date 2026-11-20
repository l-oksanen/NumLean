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

# Integer indices

`Fin n` is the default index type (`R^[n]`). `Idx lo hi` is an `Int` with `lo ≤ i < hi`, so a tensor can be indexed
by a range that does not start at `0` (`R^[Idx lo hi]`, `R^[Idx (-1) (n + 1), Idx 0 m]`). `Idx.equivFin` is the
bijection with `Fin`, and `Idx.sum_eq_sum_fin` and `Idx.sum_eq_sum_Ico` move sums over `Idx` to `Fin` and to `Finset.Ico`.

`Idx64 lo hi` and `Idx32 lo hi` are the notations for `IdxOf Int64 lo hi` and `IdxOf Int32 lo hi`. They are indices
*into* tensors, not index types (there is no `IndexType`), and they are unboxed (`u64`, `u32`).

`x[·]` accepts raw indices through `UntypedIndex`:
* on `Fin n`: `Nat`, `Int`, `Int64`, `Int32`, `USize`;
* on `Idx lo hi`: `Int`, `Nat`, `Int64`, `Int32`;
* an `Idx` or `IdxOf` of other bounds, through its value.

The bounds are proved by `get_elem_tactic` through `idx_bounds`. Overflow is a hypothesis of the signature
(`n < 2^63`), never part of the type. The simp normal form is raw `Nat` on `Fin` tensors and raw `Int` on `Idx`
tensors; a tensor's own typed index stays typed.

There are two loops over integer ranges (`Loop/Range/Idx.lean`). Form 1, `for_all (i : Idx64 lo hi) in a...b`, has a
static proof `hfits` that the range fits the width. Form 2, `for_all (i : Idx lo hi) in a...b`, does one run-time check.

Run-time advice:
* write reverse access as `x[n.toInt64 - 1 - i]` or `x[i.rev]`, not `x[i.rev64]`: each `rev64` call computes
  `lo + hi - 1` in `Int` and is about 2.6× slower;
* a read of an `Idx`-indexed tensor computes its offset in `Int`;
* element access by integer index is for code that is index arithmetic by nature (stencils, assembly); whole-array
  work stays in the kernels.

Files to read: `Index/Idx.lean`, `Index/Idx/Machine.lean`, `Index/Idx/InstancesLemmas.lean`,
`Index/UntypedIndex.lean`, `Tactic/IdxBounds.lean`, `Loop/Range/Idx.lean`, and the tests
`Tests/Index/Idx.lean`, `Tests/Index/RawIndex.lean`, `Tests/Loop/IdxForAll.lean`, `Tests/IR/IdxIR.lean`.

# Sparse formats

`NumLean/Sparse/` has the sparse vectors, tensors and matrices. Each format has a dense meaning and its operations are checked
against it.

* **The formats.** `SparseVector X I` stores entries at some positions, with the positions in `SparseVector.Pattern n`
  (strictly increasing, bounded). `CooTensor X I` is a list of entries, duplicates allowed, and `CooTensor.compress` sums
  duplicates and sorts. `CsrMatrix X I J` and `CscMatrix X I J` are one compressed layout read by rows or by columns, with the
  three arrays of SuiteSparse (the pointers, the inner indices, the values): `CompressedPattern` and `CompressedLayout` in
  `Tensor/Compressed.lean`.
* **The index arrays.** `IndexArray n` (`Storage/IndexArray.lean`) stores its entries in 32-bit words, 64-bit words or
  `Nat`s, chosen from the bound. A kernel is written once over `IndexInteger` (`Storage/IndexInteger.lean`) and dispatched
  once on the storage. The 32- and 64-bit storages are one class `IndexArray.IndexWord` (`UInt32`, `UInt64`): `set` and `push`
  (`Storage.setWord`, `pushWord`), the raw buffers (`IndexArray.ofBuffer`, `toBuffer W`, and `pointersBuffer W`, `indicesBuffer W`,
  `ofBuffers` of the compressed layouts) are written once over the width. The proofs about a store that is pushed onto read it
  as a list, `IndexInteger.toList` (`Storage/IndexIntegerLemmas.lean`: `toList_push`, `toList_foldl_push`).
* **The segment walk.** The scalar product `x *ᵥ A`, the products with a dense matrix, the block products and the
  mirrored fold run one loop, `CompressedPattern.Internal.segmentWalk` (`Tensor/Internal/Compressed/SegmentLoop.lean`), with a
  `load` of the data of a segment and a `step` per stored entry; its theorems give `foldSegment` and `foldInner`. The scalar row
  product `A *ᵥ x` keeps its own loop, which holds the sum of a row in a register (the walk was 10 to 25 % slower on `spmv`).
* **The dense meaning.** Every format has a `toDense`. The `getElem_…` theorems state what each operation does to the entries.
* **Element access.** `A[i, j]` of a `CsrMatrix`/`CscMatrix` and `v[i]` of a `SparseVector` are a binary search. Compiled code
  reads through `getImpl` (`@[csimp]`): the indices as machine words (`IndexType.toUSize`), one match per index array, a bisection
  on `USize` positions over the unboxed 32- or 64-bit entries, one `HasFlatRepr.uget`, no allocation, and the matrix only read, so
  a `for_all` loop over `A[i, j]` counts no references to it (`Tests/IR/SparseAccessIR.lean`). The sizes of the arrays are tested
  by `fitsWord`; the inner dimension, the size of no array, by `fitsUSize`, one comparison, and from `2 ^ 63` (`2 ^ 31` on 32 bits)
  on the `Nat` search runs. An element loop pays a search per entry: whole-matrix work stays in the kernels (`A *ᵥ x`).
* **The operations, by file** (in `Sparse/`; each file has its lemma file `XLemmas.lean` next to it):
  * `CsrMatrix.ofDense`, `ofCoo`, `toCoo` and `CscMatrix.ofDense`, `ofCoo`, `toCoo` are in `CsrMatrix.lean` and `CscMatrix.lean`
    (with the raw-buffer accessors `pointersBuffer`, `indicesBuffer`, `valuesData`, `ofBuffers` for foreign code);
    `transpose` (which moves no data), `toCsc` and `toCsr` are in `CsrCscConversion.lean`;
  * the products `A *ᵥ x`, `x *ᵥ A` and `matMul` (with a dense matrix) are in `SparseMatrixProduct.lean`; the first lemma
    of `SparseMatrixProductLemmas.lean` for each is its sum, `(A *ᵥ x)[i] = ∑ j, A[i, j] * x[j]`;
  * `CsrMatrix (SmallTensor R h(m, n)) I J` has the same products, and `expandBlocks` gives its scalar matrix
    (`BlockMatrixProduct.lean`);
  * `diagonal` (`SparseMatrixDiagonal.lean`), `submatrix` and `submatrix?` (`SparseMatrixSubmatrix.lean`), and `IsSymmetric`,
    `isSymmetric` and `symmetryDefect` (`SparseMatrixSymmetry.lean`; `symmetryDefect` is a norm, `symmetryDefect_eq_norm`);
  * `Compressed.lean` reads a compressed layout as sparse vectors (`CompressedPattern.toLinear`, `CompressedLayout.ofLinear`,
    `segment`, `compressByInner`); the generic layout itself is in `Tensor/Compressed.lean`;
  * `Bridge/Matrix.lean` and `Bridge/PosDef.lean` are the bridge to Mathlib (tier 2): the matrix of `A` is
    `Tensor.matrixEquiv (toDense A)`, and `matVecMulLinearMap` is `A *ᵥ ·` as a linear map.
* **The lemmas.** The theorems of a type are in `SparseVector.Lemmas`, `CooTensor.Lemmas`, `CsrMatrix.Lemmas`, `CscMatrix.Lemmas`
  (also those of `CompressedPattern.Lemmas`, `CompressedLayout.Lemmas`, `IndexArray.Lemmas`), so that completion on a value offers
  the functions. The API files keep only proof obligations: the `@[csimp]` lemmas and the side conditions of their definitions.
* **The shared machinery is in other topics.** The radix sort `Tensor.radixSort?` (`Tensor/RadixSort.lean`, specification
  `Tensor.Lemmas.radixSort?_spec`), the offsets `Tensor.countOffsets` (`Tensor/Indirect.lean`), the gather through an index table
  `Tensor.gatherAt` and `gatherAt?` (`Tensor/Indirect.lean`), and the scatters `ArrayType.scatterBlocks` and
  `ArrayType.scatterAddBlocks` (`Storage/Scatter.lean`, loops in `Storage/Internal/Scatter.lean`).
* **The kernel rule.** The definition is the formula: `A *ᵥ x`, `diagonal`, `submatrix`, `toDense`, `add` have their entry-wise or
  fold definition as body, which is what a reader checks. The kernel is attached by `@[csimp]` to its run-time body `…Impl`
  (`matVecMulImpl`, `diagonalImpl`, …), proved equal; there is no `implemented_by`, and the IR tests (`Tests/IR/`) check that the
  compiled code is the kernel. The only trusted code is the view `IndexArray.unsafeStorage` for foreign code and tests; the element
  reads branch on `fitsWord` (`Storage/HasFlatRepr.lean`) as the reads of a `Tensor` do.
  `python3 -I scripts/check_trusted.py` lists the trusted sites of all of `NumLean/` and compares them with the allow-list `scripts/trusted_allowlist.txt`; `scripts/lint-layout.sh` runs it.
* **Tests and benchmarks.** The sparse-format tests are in `Tests/Sparse/`; the tests of `IndexArray` and `IndexInteger` are in `Tests/Storage/`, those of gather, the compressed pattern and the segment loop in `Tests/Tensor/`, the block layout in `Tests/SmallTensor/`. The IR tests, which check the generated code, are in `Tests/IR/`. The run-time tests are registered in `Tests.lean` and run under `lake test`.
  The benchmarks are `sparseBenchmark` (the products, the diagonal and the submatrices) and `sparseIndexBench` (the element access `A[i, j]` and `v[i]`, and a loop of element reads against the `A *ᵥ x` kernel), run by `scripts/bench_sparse.sh <spmv|bsrmv|select|access>` against the C baselines of `Benchmarks/CBaseline/sparse/`.

# Layout

NumLean is organised by topic. A folder `NumLean/<Topic>/` holds everything the library offers on that
topic, in three tiers, and `NumLean/<Topic>.lean` imports all of it. The file map is `AGENTS.md`, generated
by `scripts/lint-layout.sh --agents`.

## The three tiers

* **Tier 1, to read: `X.lean`, and `X/Y.lean`.** The classes, types, definitions and notation of one topic, with the
  statements that say what they mean or guarantee. There is no hard size limit; a file past about
  1000 lines deserves a look and one past 2000 most likely wants splitting. Reading tier 1 is
  enough to know what a topic offers; each file starts with what it offers and where its lemmas are.
  A type whose API spans several files has a folder named after it next to its core file, as in
  Mathlib: `Index/HTuple.lean` is the type, `Index/HTuple/Algebra.lean` builds on it.
* **Tier 2, to search: `XLemmas.lean`** next to `X.lean` (a folder `XLemmas/` when it grows too
  large, usually past about 2000 lines). Public lemmas used by name or by `simp`, and routine instances. Another tier-2 form is the
  folder `Bridge/` (connections to Mathlib's structures).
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
* Theorems about a type are in the namespace `<Type>.Lemmas`, with nested types below it
  (`Tensor.Lemmas.getElem_ofFn`, `Tensor.Lemmas.View.getElem_extract`), so that `x.` completion offers the
  functions to call, not the theorems; `open NumLean.Tensor.Lemmas` gives back the short names. A tier-1
  file keeps only the theorems its own definitions need (bounds, `@[csimp]`, `@[grind]` side conditions),
  also in `Lemmas`. `Tensor/` is the model: its tier-1 files `Basic`, `Operations`, `Indirect`, `LinAlg`, `View`,
  `Lookup`, `NDArray` hold the functions, each `…Lemmas.lean` next to them the theorems.
  The full rules and a rubric to check a folder against are in `ai/skills/code-structure/SKILL.md`.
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
* `Index/`: index types, hierarchical tuples (`HTuple`), shapes, layouts, ranges and orders, and the integer
  indices `Idx`, `Idx64`, `Idx32`.
* `Loop/`: the `Fold` class, range folds, the `for_all` loop notation and loops over integer index ranges.
* `Storage/`: packed arrays of scalars: `ByteRepr`, `HasFlatRepr`, `Buffer`, `SetElem`, `CopyInto`, and the index
  arrays `IndexArray` and `IndexInteger`, and the scatter of blocks (`Scatter.lean`).
* `Interface/`: the contract between `Tensor` and an implementation of storage and compute: `ArrayType`,
  `TensorType`, `TensorAlgebra`, `TensorKernel`, `TensorScatter`. `Spec/` has the `Vector` reference
  definitions that the laws are stated against; `Host.lean` lists the host CPU instances, which are in
  `Host/Internal/`. A class belongs here only if the author of an implementation has to provide or read it.
* `Kernel/`: kernel expressions, their C printers and the `compile_kernel` tactic.
* `Tensor/`: `Tensor`, its notation, views, reshapes, gathers, scatters, maps and reductions, linear
  interpolation, `logsumexp` and `softmax`, the compressed layout of CSR and CSC (`Compressed.lean`) and the
  radix sort (`RadixSort.lean`, with `RadixSortLemmas.lean`), and under `Algebra/` its module and normed structures.
* `SmallTensor/`: tensors of static shape that live in registers, with determinant, permanent and cross
  product.
* `Sparse/`: sparse vectors, COO tensors and CSR and CSC matrices, with their conversions, products, diagonal,
  submatrix and symmetry checks, each with a lemma file, the Mathlib bridge in `Bridge/` (see `# Sparse formats`).
* Not tiered: `Mathlib/` (results that Mathlib does not have, in Mathlib's folder structure and with no
  NumLean type), `Meta/` (metaprogramming helpers) and `Tactic/` (tactics).
