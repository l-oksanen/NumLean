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

`NumLean/Sparse/` has the sparse vectors, tensors and matrices. Each format has a dense meaning (`toDense`) and its operations are
checked against it (the `getElem_…` theorems).

* **The files** (each has its lemma file `XLemmas.lean`, with the theorems in `T.Lemmas`). `SparseVector.lean` and
  `SparseVector/Pattern.lean`: `SparseVector X I` and its positions `SparseVector.Pattern n` (strictly increasing, bounded).
  `CooTensor.lean`: a list of entries, duplicates allowed, that `compress` sums and sorts. `Compressed.lean`: the compressed layout
  of `Tensor/Compressed.lean` (`CompressedPattern`, `CompressedLayout`) read as sparse vectors. `SparseMatrix.lean`:
  one type `SparseMatrix o X I J`, that layout read by rows (`CsrMatrix`) or by columns (`CscMatrix`), with the three arrays of SuiteSparse (the pointers are a `Tensor.Offsets`, the indices a `Tensor.LookupMap`). `Operations.lean`, in sections: `transpose`, `toCsc`,
  `toCsr`; `diagonal`; `submatrix`; `IsSymmetric`, `symmetryDefect`. `LinAlg.lean`, in sections: the products `A *ᵥ x`, `x *ᵥ A`,
  `A *ᵥ B`, and those of a block matrix `CsrMatrix R^⟦m, n⟧ I J`; each product is written once, one call of a segmented operation per orientation of `Tensor.Ragged` on `A.layout.toRagged` (`segmentGatherDot`, `scatterAddScaled` in `Tensor/Indirect.lean`, kernels in `Tensor/Internal/Ragged/`; the block forms in `SmallTensor/Ragged.lean`). `Bridge/` (tier 2): a sparse matrix as a Mathlib matrix.
* **The index arrays.** `IndexArray n` (`Storage/IndexArray.lean`) is the only index storage of the host: the table of a `LookupMap`
  (with its bound), of an `Offsets` (the offsets of `Ragged` and `Bucketed`, the pointers of a compressed pattern), the keys of
  `bucket?` and `radixSort?`, and the indices of the sparse formats. Its entries are in 32-bit words, 64-bit words or `Nat`s, chosen
  from the bound, and the width stays hidden: a kernel is written once over `IndexInteger` (`Storage/IndexInteger.lean`) and an
  operation splits on the storage once, at its top level (`Storage/Internal/IndexArray/WithStorage.lean`). Foreign code wraps or reads
  the words with `IndexArray.ofBuffer`, `toBuffer` and `toBuffer64Wrapping`.
* **Element access.** `A[i, j]` and `v[i]` are a binary search, compiled through `getImpl` (`@[csimp]`): machine-word indices, one
  match per index array, a bisection on `USize` positions, no allocation, and the matrix only read, so a `for_all` loop over `A[i, j]`
  counts no references to it (`Tests/IR/SparseAccessIR.lean`; `Tensor/Internal/Compressed/Get.lean`). The sizes are tested by
  `fitsWord`, as the reads of a `Tensor` do. An element loop pays a search per entry: whole-matrix work stays in the kernels.
* **Shared machinery in other topics.** `Tensor.radixSort?` (`Tensor/RadixSort.lean`), the lookup maps `LookupMap m n` on an
  `IndexArray` and their composition `LookupMap.comp` (`Tensor/Lookup.lean`), `Tensor.countOffsets` and `Tensor.bucket?` (one counting kernel, `Tensor/Internal/Bucket/`), the segments of an
  `Offsets` (`Offsets.segment`, `Offsets.segmentOf`, `Offsets.positions`, the search in one segment, the segmented
  selection: `Tensor/Internal/Offsets/`), the runs of equal keys (`Tensor/Internal/Runs/`) and the gather through a
  `LookupMap`, `Tensor.gather` (`Tensor/Indirect.lean`; its dispatch `Tensor.Internal.gatherBlocks`, `Tensor/Internal/Gather/`), the scatters `ArrayType.scatterBlocks` and `scatterAddBlocks` (`Storage/Scatter.lean`), and the
  segment walk `Tensor.Offsets.Internal.segmentWalk` (`Tensor/Internal/Offsets/Walk.lean`).
* **The kernel rule.** The definition is the formula (the entry-wise or fold definition, which is what a reader checks). The kernel is
  attached by `@[csimp]` to its run-time body `…Impl`, proved equal; there is no `implemented_by`, and the IR tests (`Tests/IR/`) check
  that the compiled code is the kernel. The only trusted code is `IndexArray.unsafeStorage`; `python3 -I scripts/check_trusted.py`
  lists the trusted sites and compares them with `scripts/trusted_allowlist.txt`.
* **The internal family.** An `Internal/` folder has `Kernels.lean` (the loops), `KernelsSpec.lean` (what they compute),
  `Dispatch.lean` (the dispatch on the storage, with the equation `…_eq` that tier 1 restates) and `Formula.lean` (the logical
  definition, if it is not in tier 1). A folder with several families prefixes each file with its family (`RowsKernels`,
  `ScatterDispatch`, `MergeFormula`); the other files are named by their subject (`Segment`, `FoldLaws`, `WithStorage`).
  `Storage/Internal/IndexArray/WithStorage.lean` has the template of an operation.
* **Tests and benchmarks.** The tests are in `Tests/Sparse/` (run-time), `Tests/IR/` (generated code), `Tests/Storage/` and
  `Tests/Tensor/`, registered in `Tests.lean` and run by `lake test`. The benchmarks `sparseBenchmark` and `sparseIndexBench` run
  through `scripts/bench_sparse.sh <spmv|bsrmv|select|access>` against the C baselines of `Benchmarks/CBaseline/sparse/`.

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
  radix sort of `IndexArray` keys (`RadixSort.lean`, with `RadixSortLemmas.lean`), and under `Algebra/` its module and normed structures.
* `SmallTensor/`: tensors of static shape that live in registers, with determinant, permanent and cross
  product.
* `Sparse/`: sparse vectors, COO tensors and the one sparse matrix type `SparseMatrix o X I J`, read by rows (`CsrMatrix`) or by columns (`CscMatrix`), with `Operations` (conversions, diagonal,
  submatrices, symmetry) and `LinAlg` (products, block products), each file with a lemma file, and the Mathlib bridge in
  `Bridge/` (see `# Sparse formats`).
* Not tiered: `Mathlib/` (results that Mathlib does not have, in Mathlib's folder structure and with no
  NumLean type), `Meta/` (metaprogramming helpers) and `Tactic/` (tactics).
