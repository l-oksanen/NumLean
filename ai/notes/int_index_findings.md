# Replacing `Fin n` by `Idx 0 n` in `R^[n]`: findings (2026-11-16)

Purpose: the input for Tomáš's decision on `R^[n] := Tensor R (Idx 0 n)` (today `R^[n]` is `Tensor R (Fin n)`).
The plan is `ai/notes/int_index_plan.md` (Phase 4 lists the six questions; the sections below answer them in order).
The note reports measurements and gives a recommendation; it changes no code. Sections 1 to 5 answer the first five
questions, the section "Run-time findings from Phase 3" carries in the four findings of the Phase 3 record, and
section 6 is the recommendation with the phases of a replacement plan.

## Summary

* **Recommendation (section 6): replace partly, and flip `R^[n]` last.** Only the user-facing layer (`R^[n]` and the
  loops) moves to `Idx 0 n`; generic-in-`I` code, flat `Fin` positions, the `Vector` specifications, the `FinHTuple`
  layouts, `SmallTensor` and Mathlib's own `Fin` objects stay. Seven phases; the first four pay off with both
  spellings kept, so the decision to flip can be taken on their numbers.
* **1. Inventory:** of 5366 declarations, 1480 mention `Fin`: 165 generic in the index type, 131 mechanical, 866 redesign
  (only 170 of them state something at a `Fin` tensor; 425 are `SmallTensor`), 318 not a tensor index.
* **2. Trial:** every statement is the `Fin` statement with `Idx 0 n`; the proofs that are generic in the index type are
  unchanged. What is lost is `Fin` API: numerals, `![…]`, `Fin.sum_univ_succ` (6 missing lemmas, 2.9).
* **3. Normal form:** 28 simp lemmas restated (24 are kernel entry formulas that stay with a partial replacement),
  43 declarations simpler (shifts), 8 boundary statements with a cast; Phases 1 and 2 already paid 28 lemmas, 225 lines.
* **4. Downstream:** 8648 `Fin`-as-index sites in six repositories, 4656 of them `R^[n]` types that keep their text;
  about 800 raw `Nat` tensor reads; 0 uses of the class that Phase 2 changed.
* **5. Stored indices:** one `toInt` class merges 56 per-width declarations of NumLean into 25; NumLeanSparse has
  137 declarations in 44 files on `IndexInteger`; two-step option recommended.
* **Run-time:** an `Idx` read does 2 `Int64.toInt` and 3 `Int.toNat`; the `Idx`-over-`Int` style is 4.2× (1D) and
  2.1× (2D) the others; the `Nat` row-major offset puts every style at 15 to 53 times C in 2D. The replacement
  inherits the first unless the `Idx` offset path is fixed before the flip.

## 1. Inventory

**Question.** Which declarations of `NumLean` mention `Fin` as a tensor index, by name and count, and how many of
them already hold at `Idx 0 n`, how many only need to be restated, how many need a new design?

**Answer in one paragraph.** Of 1480 declarations that mention `Fin` (of 5366 declarations written in `NumLean/`, leaving
out `NumLean/Mathlib/` and generated names), **165 are already generic in the index type (G)**, **131 are mechanical (M)**,
**866 need redesign (R)** and 318 use `Fin` for something that is not a tensor index (X). 80 % of (R) is not
statements about `R^[n]` at all: 696 of the 866 (R) declarations mention only `FinHTuple`, `Tensor.Layout`
or `SmallTensor` and never `Tensor _ (Fin n)`, and 265 of them are the generated per-size accessors of
`SmallTensor` (`Float32.T2x3.get_const`, ...). The (R) declarations that do state something at `Fin` tensors
are 170: the kernel interfaces with their `Vector` specifications and `Fin.foldl` laws, the strided host
implementations, `Tensor.atLayout`, `append`/`push` with `Fin.castAdd`/`natAdd`/`last`, and the fold specifications of the
reductions (table 1b).

### 1.1 What was counted

The scan walks the environment (`env.constants`), keeps the constants whose module is under `NumLean.`, drops
`NumLean.Mathlib.*` (no `NumLean` types), and drops internal and auxiliary names (`Name.isInternalDetail`,
`_proof_`, `match_`, `eq_<n>`/`eq_def`, `_unfold`, `_sunfold`, `.proof_`, `noConfusion`, `rec`/`casesOn`/`below`/`brecOn`,
`injEq`, `sizeOf_spec`, structure projections). Private names are read through `privateToUserName?`. A structure or class is
counted once, through its constructor (`X.mk`); its projections are not counted. That leaves 5366 declarations.

A declaration is *in scope* when its type, or its value for a `def`/`instance`/`abbrev`, mentions the constant `Fin` (or a
`Fin.*` function), `IndexType.instFin`/`toFin`/`fromFin`/`equivFin`, or the `FinHTuple`/`FinHTupleMap`/`Tensor.Layout` family.
Proof terms inside statements and values are not read (`Meta.isProof`; a `by simp` proof may mention anything).
1480 declarations are in scope: 889 theorems and 591 definitions, instances and structures.

### 1.2 Counts

Table 1a: declarations by area and class. (G) generic in the index type already; (M) mechanical; (R) needs redesign;
(X) `Fin` is not a tensor index. Every declaration is counted once; the Mathlib bridge is its own row (`Tensor/Algebra/{Equiv,ToRn,Normed*,RealImag}`,
`SmallTensor/Equiv*`, `Algebra/Bridge/`) and is not part of the `Tensor` or `SmallTensor` row.

| area | G | M | R | X | total |
|---|---:|---:|---:|---:|---:|
| `Tensor` (with `Tensor/Algebra`) | 103 | 70 | 44 | 18 | 235 |
| `SmallTensor` | 8 | 0 | 425 | 38 | 471 |
| `Index` | 21 | 12 | 177 | 27 | 237 |
| `Interface` (kernels, `Spec/`, host) | 0 | 12 | 183 | 13 | 208 |
| `Kernel` | 0 | 0 | 0 | 102 | 102 |
| `Loop` | 0 | 0 | 6 | 16 | 22 |
| `Storage` | 0 | 0 | 0 | 91 | 91 |
| `Rounding` | 5 | 28 | 15 | 5 | 53 |
| `Algorithms` | 0 | 9 | 3 | 1 | 13 |
| Mathlib bridge | 28 | 0 | 13 | 0 | 41 |
| other (`Scalar`, `Algebra`, `Meta`, `Tactic`) | 0 | 0 | 0 | 7 | 7 |
| **total** | **165** | **131** | **866** | **318** | **1480** |

Notes to the table.

* **`SmallTensor` (R) is mostly generated.** 265 of the 425 are the per-size accessor and conversion lemmas of
  `SmallTensor/Internal/Scalars/Float32.lean`, `Float64.lean` and `Real.lean` (`T3x2.get_const`, `T11.get_ofFn`, ...): one pattern, 132 copies per scalar. The hand-written (R) part of `SmallTensor` is 160.
  Its shapes are `h(m, n)` (`FinHTuple`), so none of it changes when `R^[n]` changes; it changes only if the shape language itself moves from `Nat` to `Int` bounds.
* **(X) is the `Fin` that is not a tensor index**: 102 in `Kernel` (the variable and parameter slots
  `Fin nvar → K` of `KernelExpr`), 91 in `Storage` (positions of `Buffer`, `ArrayType`, `HasFlatRepr`, `Fin m → K` functions
  that fill a buffer), the `Fin`-function parts of the determinant and permanent (`detFn`, `permFn`, `succAboveNat`, `unrolledSum_eq_sum_of_le`),
  `Fin` ranges of loops (`Fold.FinRangeView`), `Fin` cell indices of floats, and 25 declarations on the `Idx` side (`Idx.equivFin`, `Fin.toIdx_toFin`, ...: the bridge that Phase 1 added; they are counted but are not work).
* **The Mathlib bridge.** 28 of the 41 bridge declarations are (G): `toRn`, `toCn`, `fromRn`, `flatEquiv`, `toRnIsometryEquiv` and their lemmas are polymorphic in the
  index type and land in `EuclideanSpace ℝ (Fin N)` with `N = numel`. That `Fin N` is a flat position, it stays, and Mathlib's own `Matrix`/`EuclideanSpace`
  keep their `Fin` indexing (plan, rule 5). The 13 (R) are `SmallTensor.equivFun`, `linearEquivFun`, `matrixEquiv`, `vecEquiv` and their `apply`/`symm_apply` lemmas: they go from `FinHTuple` shapes to `Matrix (Fin m) (Fin n)`.
* **Instances.** Instances of the index classes at `Fin n` (`IndexType.instFin`, `instUntypedIndexFinNatLt`, `instRowMajorFinLeafLeafNat`, ...) are (M): the `Idx` instance already exists (Phase 1), so they are restated, not redesigned.

Table 1b: where the (R) declarations stand relative to `R^[n]`.

| area | R at `Fin` tensors (statement or definition uses `Fin` as a tensor index) | R without `Fin` tensors (`FinHTuple`, `Layout`, `SmallTensor` only) | R total |
|---|---:|---:|---:|
| `Tensor` (with `Tensor/Algebra`) | 42 | 2 | 44 |
| `SmallTensor` | 0 | 425 | 425 |
| `Index` | 1 | 176 | 177 |
| `Interface` (kernels, `Spec/`, host) | 116 | 67 | 183 |
| `Loop` | 0 | 6 | 6 |
| `Rounding` | 8 | 7 | 15 |
| `Algorithms` | 3 | 0 | 3 |
| Mathlib bridge | 0 | 13 | 13 |
| **total** | **170** | **696** | **866** |

"(R) at `Fin` tensors" is the part that a replacement of `R^[n]` actually has to redesign: 170 declarations. The rest of (R) does not mention a tensor over `Fin n`; it
mentions the shape machinery (`FinHTuple`, `Layout`, `SmallTensor`), which `Idx` tensors already reach through `TensorIndexType.tensorEquiv : I ≃ FinHTuple shape`.
Which features put a declaration in (R) (a declaration can have several): `FinHTuple`/`FinHTupleMap`/`Layout`/`View`: 645; `SmallTensor`: 425; `Vector`/`Array`/`List` specification: 130 (4 only through this);
Mathlib `Matrix`/`EuclideanSpace`: 39; `Fin.succ`/`castSucc`/`last`/`cons`/`snoc`/`castAdd`/`natAdd`/`clamp`/modular numerals: 27; `Fin.foldl`/`foldr` order and `Fold.FinRange*`: 14.

### 1.3 Classification rules

The script assigns the class by syntactic features of the type and of the value (proofs left out). Features:

* `poly`: the type binds (or, for an instance or constructor, returns) `IndexType I n`, `TensorIndexType I ..` or `UntypedIndex I ..` with `I` built from a bound variable (`I`, `I × J`, `I ⊕ J`) and containing no `Fin`.
* `flat`: every `IndexType.instFin k` in the type (that is, every `Tensor _ (Fin k)`) has `k` equal to the size `n` of such an `I`, or `n * m`: `Fin` is only a flat position.
* `idxFin`: `IndexType.instFin`, `TensorIndexType.instFin*`, `instUntypedIndexFin*` occurs in the type or the value, or the declaration is an instance of an index class at an index type containing `Fin`: `Fin` is a tensor index type (this is what `R^[n]` and `R^[m, n]` elaborate to).
* `tens`: the declaration uses a tensor type or class (`Tensor`, `SmallTensor`, `IndexType`, `FinHTuple`, ..., a `*Tensor*` structure or class or a function of its namespace, `Vector.tensor*`).
* `idxSide`: the name contains `Idx`, or `Idx`/`IdxOf` occur (the Phase 1 to 3 side and its bridges).
* the (R) features: `fold` (`Fin.foldl`/`foldr`/`foldlM`/`foldrM`, `Fold.FinRangeView`), `fin` (`Fin.succ`, `castSucc`, `last`, `cons`, `snoc`, `clamp`, `rev`, `pred`, `succAbove`, `castAdd`, `natAdd`, `cast`, modular `add`/`sub`/`mul`/numerals; numerals that are only `KernelExpr.var`/`param` slots do not count),
  `htuple` (`FinHTuple`, `FinHTupleMap`, `Tensor.Layout` other than `Layout.id`, `Tensor.View`, `InjectiveView`, `BijectiveView`), `small` (`SmallTensor`, `SmallTensorOps`, a generated per-size type), `vec` (`Vector`, `Array`, `List`, `ByteArray`, `Subarray`), `bridge` (`EuclideanSpace`, `PiLp`, `WithLp`, `Matrix` except `Matrix.vec*`).

The decision, in order: **(X)** if `idxSide`, or if there is neither `tens`, `poly` nor `idxFin`; **(G)** if `poly` and (not `idxFin` or `flat`): it holds at `Idx 0 n` unchanged, whatever it does with flat positions inside;
**(R)** if one of the (R) features occurs; **(M)** if `idxFin`, or it is a stored container indexed by `Fin` (`Tensor.Ragged`, `Tensor.LookupMap`); otherwise **(X)**.
So a declaration that is polymorphic in the index type and uses `Fin.foldl` over its flat positions is (G), as the specification asks, while the same fold over `Tensor _ (Fin n)` is (R).
`Tensor.Layout.id` is neutral, because `Layout.id` is only the identity argument of a kernel call.

### 1.4 The most consequential (R) declarations

Of the 170 (R) declarations at `Fin` tensors and the 696 without, these are the ones that decide the shape of a replacement. Counts are of this inventory.

1. **`LawfulTensorKernelOps.mk`** and **`LawfulComplexTensorKernelOps.mk`** (`Interface/TensorKernel.lean`, `ComplexTensorKernel.lean`): the laws `tensorMapSum`, `tensorMapMax` and friends are stated as `Vector.tensorSum` and `Fin.foldl`. The evaluation order is trusted by the kernel instances (AGENTS.md, "Trusted run-time code"). The order is the `Fin.foldl` order, with no `Idx` counterpart; at `Idx 0 n` the law would state the same order through `IndexType.toFin`, so this is a restatement with a new proof of agreement, not a free renaming.
2. **`TensorKernelOps.mk`**, **`ComplexTensorKernelOps.mk`**, **`TensorRingOps.mk`**, **`LawfulTensorRingOps.mk`**, **`TensorType.mk`**, **`TensorScatterAddOps.mk`** (with `LawfulTensorScatterAddOps.mk`): the classes whose fields are stated at `K^[n]` with `Layout` arguments. Every instance (`Array`, `Buffer`, `Complex64`) and every client that is not generic inherits the index type from them. This is where `R^[n]` enters the kernel layer.
3. **`Tensor.Layout`** (a `def`) and **`FinHTupleMap`** (`Index/Layout.lean`, `LayoutConstructors.lean`): affine `Nat` maps between `FinHTuple` shapes (`eval`, `Injective`, `Bijective`, `range`, `rangeNat`, `rangeNatInv`, `rowMajorMap`, `colMajorMap`, `linearizeRowMajor`, `strided1D`, `unitBatch`, `comp`, `prod`, ...: 65 declarations). Offsets and strides are `Nat`; there is no signed stride and no `Int` offset (Phase 3, "Findings carried into Phase 4"). Nothing in it mentions `Fin n` as a tensor index, but all strided kernels and views are written over it.
4. **`FinHTuple`** (structure, `equivFin`, `ofFin`, `toFin`, `leafEquiv`, `prodEquiv`, `ofEntry`, `ofNatLt`; `Index/FinHTuple.lean`, `FinHTupleLemmas.lean`: 44): bounded `Nat` coordinates. `TensorIndexType.tensorEquiv : I ≃ FinHTuple shape` is the door by which every index type, `Idx 0 n` included, reaches the kernels, so `Idx` tensors already go through `Fin` here.
5. **`TensorIndexType.finHTupleIndexType`, `instFinHTupleNumel`** (`Index/Instances/TensorIndexType.lean`): `FinHTuple shape` as an index type of tensors. It stays.
6. **`Vector.tensorSum`, `tensorDot`, `tensorGemm`, `tensorGemv`, `tensorGer`, `tensorAxpy`, `tensorMul`, `tensorScal`, `tensorMap`, `tensorZip`, `tensorScatterAdd`, `copySlice`, `copyGather`, `swapSliceSelf`** (`Interface/Spec/*.lean`: 66 (R) declarations with their lemmas): the `Vector` specifications at flat `Nat` positions through a `Layout`. Every refinement theorem (`ArrayType.toVector_tensorGemm`, ...) and every rounding bound rests on them.
7. **`Vector.tensorSum_eq_foldl`, `tensorDot_eq_foldl`, `getElem_tensorGemm_eq_foldl`, `getElem_tensorGemv_eq_foldl`** (`Interface/Spec/TensorAlgebraFoldl.lean`) and **`Tensor.mapSum_eq_foldl_fin`, `maxEntry_eq_foldl`, `minEntry_eq_foldl`, `cmapMax_eq_foldl`, `Tensor.sumExpSub_eq_foldl`** (`Tensor/`, `Algorithms/LogSumExp`): the `Fin.foldl` order that the floating-point error bounds are proved for (`Rounding/`). The bounds are about an order of summation, and the order is the order of `Fin n`. An `Idx` version must state the same order as a fold over `Int` from `lo` to `hi`, or go through `toFin`.
8. **The strided host implementations** (`Interface/Host/Internal/*`: 83 declarations: `ArrayType.tensorGemm`, `tensorGemmImpl`, `gemmRun`, `gemmWithBeta`, `tensorSumImpl`, `copySliceImpl`, `layoutGatherImpl`, `Complex64.tensorGemmNative`, `Buffer.tensorMapImpl`, ...): `Nat`/`USize` offsets and strides computed from a `Layout`. They are the run-time code that the rounding bounds and the C baseline depend on, and they are `unsafe`/`@[extern]` in part. A replacement must not touch them; it can only keep them behind the `Layout` interface.
9. **`Tensor.atLayout`, `atLayout_def`, `atLayout_id`, `sum_id_atLayout`, `Tensor.Layout.map`, `getElem_map`, `fold_layout_ext`** (`Tensor/Convert.lean`, `Tensor/BasicLemmas.lean`, `Interface/Spec/LayoutMap*.lean`): reading a tensor through a layout, and the `Vector` specification of a layout update.
10. **`Tensor.getElem_append_castAdd`, `getElem_append_natAdd`, `getElem_push_castSucc`, `getElem_push_last`, `getElem_appendRows_castAdd`, `getElem_appendRows_natAdd`** (`Tensor/Append.lean`): growth along the leading axis, stated with `Fin.castAdd`, `natAdd`, `castSucc`, `last`. `Idx.addInt` and `Idx.rev` have the shifted bounds, so the ports exist in principle, but each lemma changes shape.
11. **`Tensor.linearInterp`, `Tensor.linearInterp_error_le`, `linearInterp_error_le_of_perturb`** (`Algorithms/LinearInterp.lean`, `Rounding/Algorithms.lean`): `x[i]`, `x[i + 1]` on `R^[n + 1]` written with `Fin.castSucc` and `Fin.succ`. The natural `Idx` form is `x[i]`, `x[i + 1]` with `i : Idx 0 n` and no `castSucc`; this is where `Idx` should make the statement shorter, and a candidate for the trial of Section 2.
12. **`Tensor.maxEntry_spec`, `minEntry_spec`, `Tensor.sumExp`** (`Rounding/TensorLemmas.lean`, `Algorithms/LogSumExp.lean`): reductions specified by a `Fin.foldl` and by `∀ i : Fin (n + 1)`.
13. **`Tensor.getElem_gemmOut*`, `getElem_gemvOut*`, `Tensor.View.getElem_viewGemmOut_eq_sum`, `getElem_flat_rowMajor_cast`, `getElem_flat_colMajor_cast`** (`Tensor/Internal/ProductEntries.lean`, `Tensor/Algebra/ViewProductsLemmas.lean`): entries of products through row-major layouts, with `Fin` sums over the contracted axis.
14. **`Tensor.Ragged.segment`, `segment_layout`, `Tensor.scatterAdd`, `Tensor.View.scatterAdd`**: ragged segments and scatter through `Nat` offsets of stored `UInt64` tables (see Section 5).
15. **`SmallTensor.get`, `SmallTensor.ofFn`, `SmallTensor.packedOps`, `SmallTensor.Float32.T2x3.*`, `SmallTensor.Float64.T2x3.*`** (`SmallTensor/Basic.lean`, `Internal/Packed.lean`, `Internal/Scalars/*`: 425 (R) declarations, 265 generated): small tensors of static shape `h(m, n)`, indexed by `FinHTuple` and by flat `Fin (m * n)`. The size-by-size copies cannot be renamed mechanically; they would be generated again from the new definition.
16. **`SmallTensor.det`, `SmallTensor.perm`, `SmallTensor.cross`, `SmallTensor.matrixEquiv`, `vecEquiv`, `snocRow`** (`SmallTensor/Det.lean`, `Perm.lean`, `Cross.lean`, `Equiv.lean`; the `Fin`-function helpers `detFn`, `permFn` are (X)): minors with `Fin.succAbove` and `snoc`, and the equivalences to `Matrix (Fin m) (Fin n)` (Mathlib's side stays `Fin`).
17. **`FinHTuple.zeroRangeEquivFin`, `sum_zeroRange_eq_fin`, `sum_map_entries_zeroRange`** (`Loop/HTupleRangeLemmas.lean`): loops over `HTuple` ranges against `Fin` sums. `Loop/IdxRange.lean` (Phase 3) has the `Idx` loops, so this is the `Fin` side that stays next to it.
18. **`ComplexTensorKernelOps.getElem_tensorMap`, `getElem_tensorZip`, `TensorKernelOps.getElem_tensorMap`, `getElem_tensorZip`, `TensorType.getElem_copySlice`, `getElem_copySliceSelf`, `getElem_swapSliceSelf`** (`Interface/*.lean`): the entry formulas of the class fields. They are the simp lemmas of every kernel call.
19. **`LawfulRoundingTensorRingOps.mk`**, **`LawfulRoundingComplexTensorRingOps.mk`**, **`ArrayType.gemvEntry_error_le`** (`Rounding/Interface.lean`, `ComplexInterface.lean`): the rounding laws of the kernels, stated at `Fin` tensors with layouts.
20. **`Tensor.getElem_of_toVector_eq_tensorMap`, `getElem_of_toVector_eq_tensorZip`, `Tensor.atLayout_eq_getElem_toVector`, `getElem_nat_eq_getElem_toVector`** (`Tensor/BasicLemmas.lean`, `Tensor/Internal/KernelEntries.lean`): the boundary between a tensor and its `Vector` specification (this is the set counted in Section 3).

### 1.5 The (X) and (G) classes in one line each

(G): `IndexType.mk`, `toFin_fromFin`, `IndexType.equivFin`, `IndexType.instSum`, `TensorIndexType.RowMajor.mk`, `Tensor.ofFn`, `Tensor.map`, `Tensor.sum`, `Tensor.flatEquiv`, `Tensor.toVector`, `Tensor.View.mk`, `Tensor.matMul`, `Tensor.transpose`, `Tensor.toRn`, `Tensor.fromRn`, `Tensor.norm_toRn`, `Tensor.rnorm_error_le_complex`: the whole generic tensor API, the views, the products, the bridge to `EuclideanSpace`. (X): `Buffer.ofFnBlocks`, `HasFlatRepr.writeFlat`, `KernelExpr.eval`, `RealKernelExpr.compile_*`, `IsKernel₁`, `Fold.FinRangeView`, `SmallTensor.detFn`, `Idx.equivFin`.

### 1.6 Sampling check of the script

After each rule change the same procedure: draw a random sample of at least 20 declarations per class from the lists, read each statement (and the value of a `def`) with the signature printer of the appendix, judge the class by hand, and count the disagreements. Four rounds were made; the rules in 1.3 are the ones after the fourth.

| round | seed | sample | disagreements | what they showed, and what changed |
|---|---|---|---|---|
| A | 20261116 | 25 per class (100), + 5 generated | 3 (R 2, X 1) | `tensorDot_id_error_le` was (R) only because it passes `Layout.id`; `Tensor.sumExpSub` was (R) because of proof terms and kernel slots; `LookupMap.Valid.mk` was (X). Changed: proofs are not read, `Layout.id` is neutral, `Ragged`/`LookupMap` containers are (M). |
| B | 7 | 25 per class (100) | 6 (R 1, X 5) | `SmallTensor.unrolledAltSum_eq_sum_of_le` is a `Fin`-function lemma (not a `SmallTensor`); five `Ragged`/`LookupMap` accessors were (X) before the (M) rule. Changed: only types, and members of a `*Tensor*` type's namespace, count as tensor vocabulary. |
| C | 11 | 25 per class (100), + 5 generated | 3 (M 2, X 1) | `Tensor.sum` and `Tensor.map` are generic and use `Fin nI` only as a flat position (they are (G)); `Vector.tensorSum_id_eq_foldl` is a `Fin.foldl` specification and was (X). Changed: the `flat` rule, `Vector.tensor*` is tensor vocabulary. |
| D | 5 | 20 per class (80) | 4 (M 2, R 1, X 1) | `get_data_eq_getElem_flat` and `uget_eq_getElem_flat` should be (G) (a bug in the `flat` rule: the bare constant `instFin` matched as an application), `Tensor.sumExpSub` still (R) because of the numerals of kernel slots and `![…]`, `instUntypedIndexFinInt64_eq_impl` (X) should be (M). Fixed in the final script. |

Disagreements per round: 3 of 100, 6 of 100, 3 of 100, 4 of 80: **16 of 380 judged declarations (4.2 %)**, and 0 of the 10 per-size `SmallTensor` families checked.
By class, over the four rounds: (G) 0 of 95, (M) 4 of 95, (R) 4 of 95, (X) 8 of 95. Round D, which ran on the rules as they stood before its fixes, is the best estimate for the final script: **4 of 80, 5 %**, all of them borderline cases
((M) versus (G) at flat positions, (R) versus (M) for a `Fin` numeral that is only a kernel slot, (X) versus (M) for an equation between two index-class instances of `Fin`). The class that the final script gives to the declarations found wrong (each is the class I judged correct by hand):
`LawfulRoundingTensorRingOps.tensorDot_id_error_le` M, `Tensor.sumExpSub` M, `Tensor.LookupMap.Valid.mk` M, `SmallTensor.unrolledAltSum_eq_sum_of_le` X, `Tensor.Ragged.segmentIndex` M, `Tensor.LookupMap.get_bound` M, `Tensor.Ragged.finish` M, `Tensor.Ragged.start_le_finish` M, `Tensor.Ragged.start` M, `Tensor.sum` G, `Tensor.map` G, `Vector.tensorSum_id_eq_foldl` R, `Tensor.get_data_eq_getElem_flat` G, `Tensor.uget_eq_getElem_flat` G, `instUntypedIndexFinInt64_eq_impl` M. The final script was not sampled again after the last fixes. Rerunning after the fixes of round C changed the class of 35 declarations; rerunning after the fixes of round D (proofs skipped by `Meta.isProof`, kernel slots, the `flat` bug, the equations between index-class instances of `Fin`) changed 1 (left the scope) + 4 + 15 + 2 more. I read the lists of the 35, the 15 and the 2 and found them right; the 4 are the `KernelExpr.var 0`-style definitions, (R) to (M), which I did not list.
The counts of the table should therefore be read as correct to within about 5 % of the declarations, in either direction; the conclusions of 1.7 do not depend on a few dozen declarations moving between (G), (M) and (R).

### 1.7 What this says for the decision

* The index-polymorphic part of the library (165 declarations; plus the generic tensor API that does not mention `Fin` at all and so is not counted) holds at `Idx 0 n` with no change. The (M) part (131) is statements at `X^[n]` that restate with `Idx 0 n`; 90 of them are theorems.
* (R) is where the cost is, and it is concentrated: the kernel classes and their `Vector` specification (about 100 declarations apart from the host implementations), the `Layout`/`FinHTuple` shape machinery (177) and `SmallTensor` (425).
* The shape machinery and `SmallTensor` do not depend on the index type of `R^[n]`. What does depend on it is the 170 (R) declarations at `Fin` tensors, the 131 (M), and the `Fin.foldl` order specifications. Sections 3 and 4 count what the `Int` index adds at these boundaries and downstream.

## 2. Trial

**Question.** What do the statements and the proofs look like when `R^[n]` is `Tensor R (Idx 0 n)`, and which
`Fin` API of Mathlib is missed? The trial is `Tests/Index/IdxTrial.lean` (builds with `lake build Tests.Index.IdxTrial`; no
`NumLean/` file changed, no unproved goals or added axioms). Part 1 (2.1 to 2.5) is the matrix-vector product against
Mathlib's `Matrix` and `EuclideanSpace`. Part 2 (2.6 to 2.9) is one iterative algorithm of `Algorithms/`, `sumExp` and
`logSumExpNaive`, with its exact value. 2.10 is the conclusion of both parts.

### 2.1 The notation

```lean
local notation:max R "^ᶻ[" n "]" => Tensor R (Idx 0 (n : Int))
local notation:max R "^ᶻ[" m ", " n "]" => Tensor R (Idx 0 (m : Int) × Idx 0 (n : Int))
```

`R^ᶻ[n]` is a vector and `R^ᶻ[m, n]` a matrix over `Idx`; `ᶻ` is the `ℤ` of the integer index. The name `R^[…]` cannot be reused: it is
a term elaborator over its own syntax category (`Tensor/Internal/Notation/Elab.lean`) that reads `n` as `Fin n`, and a second
meaning would depend on which one is open. The elaboration is pinned by `#check` under `#guard_msgs`: `ℝ^ᶻ[n]` and `ℝ^ᶻ[m, n]` print as `ℝ^[Idx 0 ↑n]` and
`ℝ^[Idx 0 ↑m, Idx 0 ↑n]` (the `Tensor` unexpander prints every index type as `X^[I]`) and are `rfl` to `Tensor ℝ (Idx 0 n)` and `Tensor ℝ (Idx 0 m × Idx 0 n)`.
What the notation buys is small: `R^[Idx 0 m, Idx 0 n]` already works with the library notation, so the local one only drops `Idx 0` and
inserts the cast `(n : Int)`. A replacement would not need a new tensor-type notation, only a new meaning of `R^[n]`; the cast `↑n`
in every type is what a reader of goals would see.

### 2.2 The statements side by side

All at `R` generic (`[CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]`, as in `Tensor/Algebra/ProductsLemmas.lean`) unless said otherwise.
Every `Fin` statement is an `example` at `R^[m, n]`, the `Idx` one stands under it at `R^ᶻ[m, n]`.

| statement | `Fin` | `Idx 0 _` | proof |
|---|---|---|---|
| entries | `(A *ᵥ x)[i] = ∑ j : Fin n, A[i, j] * x[j]` | `(A *ᵥ x)[i] = ∑ j : Idx 0 n, A[i, j] * x[j]` | the same term, `getElem_matVecMul A x i` |
| entries at a raw index | (a `Nat`, `x[i]` with `i < m` found by `get_elem_tactic`) | `(A *ᵥ x)[i]` with `i : Int`, `hi : 0 ≤ i ∧ i < m` | `getElem_matVecMul A x (Idx.ofInt i hi)` |
| sum over `Fin` | (itself) | `∑ k : Fin n, A[i, k.toIdx] * x[k.toIdx]` | `rw [getElem_matVecMul, Idx.sum_eq_sum_fin]` |
| sum over `Finset.Ico` | `∑ k ∈ Finset.range n, …` (not stated) | `∑ k ∈ Finset.Ico (0 : ℤ) n, if h : 0 ≤ k ∧ k < n then A[i, k] * x[k] else 0` | `rw [getElem_matVecMul, Idx.sum_eq_sum_Ico]; rfl` |
| Mathlib specification | `linearEquivFun (A *ᵥ x) = (matrixEquiv A).mulVec (linearEquivFun x)` | the same, in `Matrix (Idx 0 m) (Idx 0 n) R` and `Idx 0 n → R` | the same term, `matrixEquiv_mulVec A x` |
| entries of the Mathlib objects | `matrixEquiv A i j = A[i, j]`, `linearEquivFun x j = x[j]` | the same | `matrixEquiv_apply`, `linearEquivFun_apply` |
| Euclidean form | `(A *ᵥ x).toEuclidean = toLp 2 ((matrixEquiv A).mulVec (linearEquivFun x))` | the same | `rw [toEuclidean_eq_toLp_linearEquivFun, matrixEquiv_mulVec]` |
| Euclidean, Mathlib's `toEuclideanLin` (`RCLike`, so at `ℝ`) | (not stated) | `(A *ᵥ x).toEuclidean = Matrix.toEuclideanLin (matrixEquiv A) x.toEuclidean` | the same `rw`s, then `rfl` |
| exact real image | `toRealMatrix A i j = toReal (A[i, j])`, `toRealVec x j = toReal (x[j])` | the same; `toRealMatrix A = matrixEquiv (ofFn …)` | `toRealMatrix_apply`, `toRealVec_apply`, `toRealMatrix_eq_matrixEquiv`, `toRealVec_eq_linearEquivFun` |
| against a `Fin`-indexed `Matrix (Fin m) (Fin n) ℝ` | (that is Mathlib's own type) | `(Matrix.reindex (Idx.equivFin m) (Idx.equivFin n) (matrixEquiv A)).mulVec (linearEquivFun x ∘ (Idx.equivFin n).symm) = linearEquivFun (A *ᵥ x) ∘ (Idx.equivFin m).symm` | `funext k; simp [Matrix.mulVec, dotProduct, Idx.sum_eq_sum_fin]` |
| the same entry by entry | | `hB : ∀ i j, B i j = A[i.toIdx, j.toIdx]` gives `B.mulVec (fun j => x[j.toIdx]) k = (A *ᵥ x)[k.toIdx]` | `simp [Matrix.mulVec, dotProduct, hB, Idx.sum_eq_sum_fin]` |

The result in one sentence: **every statement and every proof that is generic in the index type is the same text at `Idx`**, because `getElem_matVecMul`,
`matrixEquiv_mulVec`, `toEuclidean_eq_toLp_linearEquivFun` and the `toReal` lemmas take `[IndexType I nI]`. What changes is
only where a statement has to leave the index type: the sums, and a `Fin`-indexed Mathlib object.

### 2.3 The concrete 2 × 2 example

`A = [[1, 2], [3, 4]]`, `x = [1, 2]`, `A x = [5, 11]`, at `ℝ` and at `Float64` (`namespace Real2x2`, `Float2x2` of the file).

* `Fin 2`. The entries are `![![1, 2], ![3, 4]] i j` and `![1, 2] j`, the entry `(A *ᵥ x)[(0 : Fin 2)] = 5` is
  `rw [getElem_matVecMul, Fin.sum_univ_two]; simp [AFin, xFin]; norm_num`. `Fin 2` has the numeral `0`, so the index is written as itself.
* `Idx 0 2`. There is no `![…]` for `Idx`, so the entries are a function of the integer indices, `((2 * i.val + j.val + 1 : Int) : ℝ)`, with a cast
  to `ℝ`. There is no numeral of `Idx 0 2` (Phase 1 record: no `OfNat`), so the index is a raw `Int`, `(A *ᵥ x)[(0 : Int)]`, and the statement is first moved to the typed
  index by `getElem_int_eq_getElem_idx _ 0 ⟨by decide, by decide⟩`. Then `Idx.sum_eq_sum_Ico`, `simp [AIdx, xIdx]`, and the interval is spelled out:
  `rw [show Finset.Ico (0 : Int) 2 = {0, 1} by decide, Finset.sum_pair (by decide)]; norm_num`. The second entry
  goes through `Idx.sum_eq_sum_fin` and `Fin.sum_univ_two` instead (`erw`, see below), which is as short as the `Fin` proof.
* `Float64`: `#guard (A *ᵥ x)[(0 : Int)] == 5.0` and `== 11.0` for the same tensors over `Idx 0 2`, with `Float64` entries `(2 * i.val + j.val + 1).toNat.toFloat`.
  Nothing in the kernel call changes: `*ᵥ` is the `TensorRingOps` gemv on the flat storage, whatever the index type is.

### 2.4 Which `Fin` API of Mathlib was missed, and what replaced it

| `Fin` API | at `Idx 0 n` |
|---|---|
| `Fin.sum_univ_two` (and `Fin.sum_univ_succ`) | Not available for `Idx`; there is no `Idx.sum_univ_succ`. Replacements: (1) `Idx.sum_eq_sum_fin` first, then the `Fin` lemma, the cost being `k.toIdx` in every summand and a lemma per use; (2) `Idx.sum_eq_sum_Ico`, then `Finset.Ico` over `ℤ`: Mathlib has no simp lemma that unrolls `Finset.Ico (0 : ℤ) 2` (`Finset.sum_Ico_eq_sum_range` and `Finset.sum_Ico_succ_top` are about `ℕ`; `simp [Finset.sum_Ico_succ_top]` and `rw [Finset.sum_Ico_eq_sum_range]` both failed), so the interval is rewritten by `decide` to `{0, 1}` and `Finset.sum_pair` applied. `Fin.sum_univ_succ` was not exercised in part 1 (the recursion on the size is part 2). |
| `![…]`, `Matrix.vecCons` | No analogue for `Idx`. The entries become a function of `i.val` with a cast (`((… : Int) : ℝ)`), or the literal is written over `Fin` and reindexed. |
| `Matrix.of`, `Matrix (Fin m) (Fin n) ℝ` | `matrixEquiv` (generic in `I`, `J`) replaces `Matrix.of` for tensors; for a Mathlib matrix over `Fin` (`det_fin_two`, `Matrix.mulVec` lemmas about `Fin`) the matrix is reindexed along `Idx.equivFin` and the entries are read at `Fin.toIdx`. |
| numerals of `Fin n` (`(0 : Fin 2)`) | `Idx` has no `OfNat` (Phase 1 record); the index is a raw `Int` literal and the typed form is reached by `getElem_int_eq_getElem_idx` (`fin_cases` on `Idx` was not tried). A simp normal form `x[i]` with `i : Int` (the plan, rule 5) is what makes `x[(0 : Int)]` the natural spelling. |
| `decide` | Still works for what is decidable: `Idx` has `DecidableEq`, `Fintype` and an order, `decide` proved the bounds `0 ≤ 1 ∧ 1 < 2` and `Finset.Ico (0 : ℤ) 2 = {0, 1}`; it cannot compute a sum over `ℝ` on either side. |

Two smaller costs. (1) A literal bound is `Idx 0 2` with `2 : ℤ`, not `Idx 0 ↑(2 : ℕ)`, so `rw [Idx.sum_eq_sum_fin]` does not find `∑ i : Idx 0 ↑n`; it needs `erw [Idx.sum_eq_sum_fin (n := 2)]` (the two are defeq but not syntactically equal at reducible transparency). With a variable `n` (the generic statements above) there is no problem. (2) Every `Fin`-indexed Mathlib statement has to go through
`Fin.toIdx`/`Idx.equivFin`; the reindexed `mulVec` is one `simp` call, but it is a call per Mathlib lemma one wants to use.

### 2.5 The Mathlib-bridge set (there is no `@[numlean_transfer]`)

The plan speaks of the `@[numlean_transfer]` set; the attribute does not exist in NumLean (it occurs only in the plan). What the trial used instead is the set of bridge lemmas of
`Tensor/Algebra/Equiv.lean`, `ToRn.lean`, `ProductsLemmas.lean` and `Index/IdxLemmas.lean`. Which of them needed an `Idx` counterpart or a reindexing:

| lemma | used for | at `Idx 0 n` |
|---|---|---|
| `linearEquivFun_apply` | entries of `Idx 0 n → R` | unchanged (generic in `I`) |
| `matrixEquiv_apply` | entries of `Matrix (Idx 0 m) (Idx 0 n) R` | unchanged |
| `matrixEquiv_mulVec` | the Mathlib specification | unchanged |
| `toRealVec_apply`, `toRealMatrix_apply` | the real image of the entries | unchanged |
| `toRealVec_eq_linearEquivFun`, `toRealMatrix_eq_matrixEquiv` | the real image as `linearEquivFun`/`matrixEquiv` of the entrywise `toReal` | unchanged |
| `toEuclidean_eq_toLp_linearEquivFun` | the Euclidean form | unchanged |
| `Idx.sum_eq_sum_fin` | sum over `Fin` | already the `Idx` counterpart (Phase 1); used wherever a `Fin` lemma is wanted, and for the reindexed `Fin` matrix |
| `Idx.sum_eq_sum_Ico` | sum over `Finset.Ico` | already the `Idx` counterpart (Phase 1); the summand has a `dite` for the bounds |

**None of the bridge lemmas needed a new `Idx` version.** The two that touch the index type itself were added in Phase 1. The only new
work is outside the set: a `Fin`-indexed Mathlib object is reached by reindexing along `Idx.equivFin`. A replacement of `R^[n]` would keep this set and would have to supply
reindexing lemmas for the Mathlib results that are stated at `Fin` (`Fin.sum_univ_succ`, `Matrix.det_fin_two`, `![…]`), as many as are used.

### 2.6 Part 2: `sumExp` and `logSumExpNaive` over `Idx 0 n`

The port of `NumLean/Algorithms/LogSumExp.lean` (section `LogSumExp` of the trial file), with the same scalar binders
`[ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]`, and the exact values at `[ToReal R] [LawfulROps R]`.

**The loop.** The original is `Fin.foldl n (fun s i => s + ROps.exp x[i]) 0`. The port is

```lean
@[inline] def sumExp {n : ℕ} (x : R^ᶻ[n]) : R :=
  Fold.fold (0...(n : Int) : Std.Rco Int) (init := (0 : R))
    fun k (h : k ∈ (0...(n : Int) : Std.Rco Int)) s => s + ROps.exp x[(⟨k, h.1, h.2⟩ : Idx 0 n)]

def logSumExpNaive {n : ℕ} (x : R^ᶻ[n]) : R := ROps.log (sumExp x)
```

I chose `Fold.fold` over `Std.Rco Int`, not form 2 of `Loop/IdxRange.lean` (`for_all (i : Idx 0 n) in 0...n`). The original
is a pure fold, and `Fold.fold` is its like-for-like replacement. It is also the specification-level branch of form 2 itself.
Form 2 elaborates to `if hfits then (loop over IdxOf.rcoInt64 0 n with i : Idx64) else (loop over 0...n with i : Idx)`, a
monadic `for_all` with a mutable accumulator. A proof about it would need the `LawfulForAllIn'` instance of the `Id` loop,
and in the machine branch the entries of `rcoInt64 0 n` mapped by `Int64.toInt` identified with `Finset.Ico 0 n`. NumLean
has neither lemma for `Int64` ranges; `IdxOf.mem_rcoInt64` is only the membership, not the enumeration. So form 2 would
cost two proofs of the 2.8 lemma, one per branch, plus a lemma that the two branches agree. Its run-time advantage (an
`Int64` counter rather than an `Int` counter) is the Phase 3 benchmark question, not this trial's.

Two writing costs of the loop, both small. (1) The membership binder has to be typed,
`(h : k ∈ (0...(n : Int) : Std.Rco Int))`. With a bare `h` the elaborator has not yet chosen the `Membership` instance
(it is an `outParam` of `FoldEntries`) when it reads `h.1`, and fails with "invalid projection". (2) The index is built
by hand, `⟨k, h.1, h.2⟩`. That is the price of a loop over `Int` handing out an `Int`, not an `Idx`. A `Fold` instance
on a range of `Idx lo hi` (a `Std.Rco (Idx lo hi)` or a `Fold (Finset.univ : Finset (Idx lo hi))`) would hand out the
index directly; none exists.

### 2.7 The statements and the proofs side by side

| | `Fin` (`Tensor.sumExp`, `Algorithms/LogSumExp.lean`) | `Idx 0 n` (the trial) |
|---|---|---|
| loop | `Fin.foldl n (fun s i => s + ROps.exp x[i]) 0` (2 lines) | `Fold.fold (0...(n : Int) : Std.Rco Int) (init := 0) fun k (h : …) s => s + ROps.exp x[⟨k, h.1, h.2⟩]` (3 lines) |
| exact value of the sum | `toReal (Tensor.sumExp x) = ∑ i : Fin n, Real.exp (toRealVec x i)` | `toReal (sumExp x) = ∑ i : Idx 0 n, Real.exp (toRealVec x i)` |
| proof | 11 lines (the `example` in the trial file, which is `toReal_foldl_add` of the original inlined): the loop for an arbitrary function and start value by induction on the length, `Fin.foldl_succ`, `toReal_add`, `Fin.sum_univ_succ`, `ring`; then the summands | 11 lines: map the loop through `toReal` (`LawfulFold.fold_eq_foldl` twice, `List.foldl_hom`, the summand by `toReal_add`, `exp_eq_ofReal`, `toReal_ofReal`), then `Fold.fold_eq_sum`, then the index set by the private lemma below |
| helper | none (the original's `toReal_foldl_add`, 7 lines, is counted in the row above) | `sum_entries_rco_eq_sum_idx`, 13 lines (statement 4, proof 9 by `Finset.sum_bij'`): the `Finset` of the entries of `lo...hi` is `Idx lo hi` |
| exact value of `logSumExpNaive` | (not stated in the original for the unshifted function) | `toReal (logSumExpNaive x) = Real.logSumExp (toRealVec x)`, 2 lines: `log_eq_ofReal`, `toReal_ofReal`, `toReal_sumExp`, `Real.logSumExp` |
| total for the sum's exact value | 11 lines | 11 + 13 = 24 lines; 11 once the helper is library API |

**The statements are the same text with `Fin n` replaced by `Idx 0 n`.** `toRealVec`, `toRealVec_apply`, `Real.logSumExp` and the `LawfulROps` lemmas
are generic in the index type, so nothing in the exact-value statements is specific to `Idx`. The statement of
`toReal_logSumExpNaive` is the one `logSumExp_eq` has at `Fin`. The proofs differ in structure. The `Fin` proof is an
induction on `n`. The `Idx` proof has no induction: it maps the loop to `ℝ` and uses `Fold.fold_eq_sum`, the loop
library's lemma that a lawful fold of additions is `init + ∑` over the entries.

**The run.** `#guard (sumExp xIdx).toBits == (Tensor.sumExp xFin).toBits` and the same for `logSumExpNaive`, at `Float64`, on
`xᵢ = 0.1 i - 0.37` for `i < 5`, built once over `Fin 5` and once over `Idx 0 5`. Both loops add from `0` in the order
`0, 1, …, n - 1`, so the results are equal bit for bit. Nothing in the run depended on the index type.

### 2.8 Which `Fin` API was missed, and what replaced it

| `Fin` API in the original | at `Idx 0 n` |
|---|---|
| `Fin.foldl` | `Fold.fold` over `0...(n : Int)`, with the index built from the counter and its membership proof. There is no `Idx.foldl`. |
| induction on `n` with `Fin.foldl_succ` | Not available. `Idx` has no `succ`/`castSucc` maps and no fold with a `foldl_succ` law, and `Std.Rco Int` has no lemma that splits `0...(n + 1)` into `0` and `1...(n + 1)` (`rcoNativeEntries_nat_map_val` exists only for `Nat`). Replaced by the non-inductive route `LawfulFold.fold_eq_foldl` + `List.foldl_hom` + `Fold.fold_eq_sum`. |
| `Fin.sum_univ_succ` | Not needed on that route. An `Idx.sum_univ_succ` (`∑ i : Idx 0 (n + 1), f i = f ⟨0, …⟩ + ∑ i : Idx 0 n, f ⟨i + 1, …⟩`) is still missing; an inductive proof would need it. |
| `∑ i : Fin n` as the index set of the loop | `(NumLean.entries (0...n : Std.Rco Int)).toFinset`, a `Finset` of the subtype `{k : Int // k ∈ 0...n}`. Moving it to `∑ i : Idx 0 n` is the private lemma `sum_entries_rco_eq_sum_idx` (`Finset.sum_bij'`, membership from `LawfulFold.mem_entries`). `Idx.equivIco` and `Idx.sum_eq_sum_Ico` did not help: they are about `Finset.Ico`, not about the entries of a `Std.Rco`. |

The route is not specific to `Idx`. The `Fin` proof could also avoid the induction: `Fin.foldl_eq_foldl_finRange`,
`List.foldl_hom`, then `List.foldl_add_eq_add_sum`. The shorter `Idx` proof comes from the loop library being written
for every lawful fold (`Fold.fold_eq_sum`), not from the integer index. What `Idx` adds is the missing identification of
the loop's index set with the index type.

Two frictions in the proof, beyond the missing lemma:

* `Fold.fold_eq_sum` is stated under `open Classical`, so its `Finset` carries the decidable equality
  `Classical.propDecidable`. The lemma about the entries, stated with the computable `DecidableEq Int`, then does not
  close the goal by `exact` or `rw` (the instances differ). It took `convert`, or an instance argument
  `[DecidableEq {k // k ∈ lo...hi}]` in the helper.
* `LawfulFold.mem_entries` has a universe parameter that is not fixed by its argument: `LawfulFold.mem_entries.{0, 0, 0}`,
  as in `Loop/HTupleRangeLemmas.lean`.

### 2.9 Missing lemmas (part 2), by intended name

| intended name | home | statement |
|---|---|---|
| `Fold.sum_entries_rcoInt_eq_sum_idx` | `Loop/RangeLemmas.lean` (or a new `Loop/IdxRangeLemmas.lean`) | `∑ k ∈ (entries (lo...hi : Std.Rco Int)).toFinset, f ⟨k.1, k.2.1, k.2.2⟩ = ∑ i : Idx lo hi, f i`, for any `DecidableEq` instance. The trial's private `sum_entries_rco_eq_sum_idx`. |
| `Fold.finViewInt` | `Loop/RangeLemmas.lean` | a `FinRangeView` of `(lo...hi : Std.Rco Int)` of size `(hi - lo).toNat`, the counterpart of `finViewNat`. With it, `FinRangeView.fold_eq_fin_sum` and `sum_entries_eq_fin_sum` give the `Fin` form of every `Int` loop for free. |
| `Fold.fold_rcoInt_eq_sum_idx` | the same | `Fold.fold (lo...hi : Std.Rco Int) init (fun k h a => a + f ⟨k, h.1, h.2⟩) = init + ∑ i : Idx lo hi, f i`, the composition of `fold_eq_sum` and the first row. This is the lemma the port wanted; with it and `Fold.fold_hom` (next row) the exact value would be a few `rw`s. |
| `Fold.fold_hom` | `Loop/FoldLemmas.lean` | `g (Fold.fold xs init f) = Fold.fold xs (g init) f'` when `g (f a h s) = f' a h (g s)`: `List.foldl_hom` lifted through `LawfulFold`. This one is not specific to `Idx`; the trial wrote it as two `fold_eq_foldl` rewrites. |
| `Idx.sum_univ_succ` | `Index/IdxLemmas.lean` | `∑ i : Idx 0 (n + 1), f i = f ⟨0, …⟩ + ∑ i : Idx 0 n, f ⟨i + 1, …⟩` (and `Idx.sum_univ_castSucc`), for proofs that induct. Not needed by this trial. |
| an `Idx` range loop | `Loop/` | a `Fold` (and `for_all`) instance that hands out `i : Idx lo hi` directly, with lawfulness, so that the body does not build `⟨k, h.1, h.2⟩`. |

### 2.10 Conclusion of the trial

* **Simpler.** The statements: every statement of both parts is the `Fin` statement with `Idx 0 n` in place of `Fin n`,
  because the bridge lemmas (`getElem_matVecMul`, `matrixEquiv_mulVec`, `toRealVec_apply`, `Real.logSumExp` over any
  `Fintype`) are generic in the index type. The run: the kernels and the loop order do not change, and the `Float64`
  results are equal bit for bit. Proofs that go through `Fold.fold_eq_sum` need no induction on `n`.
* **Harder.** Everything that leaves the index type: numerals (`Idx` has no `OfNat`; indices are written as `Int` and moved
  by `getElem_int_eq_getElem_idx`), literals (`![…]`), unrolling small sums (`Fin.sum_univ_two` gives way to `Finset.Ico`
  and `decide`, or to `Idx.sum_eq_sum_fin` first), every Mathlib result stated at `Fin` (reindexing along
  `Idx.equivFin`), and, in part 2, the loop's index set (`entries (0...n)` against `Idx 0 n`, which had to be proved),
  with the hand-built `⟨k, h.1, h.2⟩` in every loop body. The `Fin` induction (`Fin.foldl_succ`, `Fin.sum_univ_succ`)
  has no `Idx` counterpart.
* **What a library-wide port needs first.**
  1. The loop API at `Idx`: `Fold.finViewInt`, `Fold.fold_rcoInt_eq_sum_idx`, and a range loop that hands out
     `Idx lo hi` (2.9). Every `Fin.foldl` specification of a kernel (`mapSum_eq_foldl_fin`, the `Fin.foldl` order of
     `LawfulTensorKernelOps`, section 1) would be restated on it.
  2. The `Fin` bridge at `Idx`: `Idx.sum_univ_succ`/`castSucc`, numerals (`OfNat (Idx 0 n) k` for `k < n`), and a
     literal syntax replacing `![…]` (or a documented reindexing idiom), so that small concrete examples stay short.
  3. A simp set that moves between `Idx 0 n` and `Fin n` (`Idx.sum_eq_sum_fin`, `Fin.toIdx`, `Idx.equivFin`), applied by
     `simp`, so that Mathlib's `Fin` results stay one rewrite away. Today the literal-bound case needs `erw` (2.4).

  Statements generic in the index type port for free. So the cost of the port is in the (R) declarations of section 1,
  the kernel order specifications and the shape machinery, and in the `Fin`-specific proof steps above. Section 3
  counts them.

## 3. Simp normal form

**Question.** If `x[i]` with `i : Int` became the simp normal form of `R^[n]` (plan, rule 5, which today holds for `Idx`-indexed tensors only), what is restated, what gets simpler, and how many lemmas sit at the boundary between a tensor and its `Vector`/`Array` specification, where an `Int` index meets a `Nat` position?

**Method.** A scratch scan of the environment (`/tmp/SimpCost.lean`, source in A.6; run `lake env lean /tmp/SimpCost.lean`, about 90 s). It keeps the theorems and definitions of `NumLean` (same filter as section 1: no `NumLean/Mathlib/`, no internal names). Which theorems are `simp` lemmas comes from `getSimpTheorems` (`isLemma (.decl n)`), which are `@[grind]` lemmas from `Grind.grindExt`. For each statement it finds the `GetElem.getElem`, `NumLean.SetElem.setElem`, `getElem?` and `getElem!` applications and classifies the container (`Tensor` over `Fin`, over `Idx`, generic in the index type, `SmallTensor`, `Vector`/`Array`) and the index type (`Nat`, `Fin`, `Int`, `Int64`/`Int32`/`USize`, `FinHTuple`, products); it lists the `Fin` operations of (b) in the statement, in the body of a definition, and in the term of a proof. The TSV has 2269 rows; the counts below are computed from it by the script of A.7. The scan sees terms, not tactics: a proof that uses `Fin.cast` only inside a `simp` call is not counted.

### 3.1 (a) Lemmas to restate

The simp lemmas that change if `R^[n]` reads at `Int` are those that read or write a `Tensor` over `Fin n` at a `Fin` or raw `Nat` index (or through a `FinHTuple`). Of the 735 simp theorems of `NumLean`, 40 read or write a `Tensor` over `Fin`; 12 of those are already the template of Phases 1 and 2, and **28 have to be restated**. They are in 6 files:

| file | simp lemmas at `Fin` tensors to restate |
|---|---:|
| `Interface/TensorAlgebraLemmas.lean` (`TensorRingOps.getElem_tensorGemm`, `getElem_tensorAxpy`, …) | 12 |
| `Interface/TensorKernel.lean` (`TensorKernelOps.getElem_tensorMap`, `getElem_tensorZip`, `_id`) | 4 |
| `Interface/ComplexTensorKernel.lean` (`ComplexTensorKernelOps.getElem_tensorMap`, …) | 4 |
| `Interface/TensorType.lean` (`TensorType.getElem_copySlice`, `getElem_copyGather`, …) | 4 |
| `Tensor/BasicLemmas.lean` (`head_eq_getElem`, `last_eq_getElem`, `atLayout_id_ofFin`) | 3 |
| `Tensor/Gather.lean` (`getElem_gather`) | 1 |
| **total** | **28** |

Twenty-four of the 28 are the entry formulas of the kernel classes: mostly `x[(m i : Nat)]`, a read at the `Nat` position that a `Layout` gives. At `Idx 0 n` the position would be `((m i : Nat) : Int)`, and the formula would carry a cast (`Tensor.getElem_nat_eq_getElem_int` is the simp lemma that takes such a `Nat` read of an `Idx` tensor to the `Int` read). These are the lemmas of 1.4 (items 2 and 18), and they are (R) in section 1 for the kernel reason, not for the index reason. The other 4 are short: `Tensor.head_eq_getElem` (`x.head = x[0]`), `last_eq_getElem` (`x.last = x[n]`), `atLayout_id_ofFin`, `Tensor.getElem_gather`.

**The template that exists.** The 12 simp lemmas of `Tensor/BasicLemmas.lean` section `Fin` are the normal form of a `Fin` tensor, and each has an `Idx` twin in section `Idx`. The pairs, Fin side then `Idx` side: `getElem_ofFn_nat`/`getElem_ofFn_int`, `getElem_replicate_nat`/`getElem_replicate_int`, `getElem_setElem_nat_eq`/`getElem_setElem_int_eq`, `getElem_setElem_nat_ne`/`getElem_setElem_int_ne`, `getElem_int_eq_getElem_nat`/`getElem_nat_eq_getElem_int`, `getElem_int64_eq_getElem_int_fin`/`getElem_int64_eq_getElem_int`, `getElem_int32_eq_getElem_int_fin`/`getElem_int32_eq_getElem_int`, `setElem_int_eq_setElem_nat`/`setElem_nat_eq_setElem_int`, `setElem_int64_eq_setElem_int_fin`/`setElem_int64_eq_setElem_int`, `setElem_int32_eq_setElem_int_fin`/`setElem_int32_eq_setElem_int`, and the non-simp bridges `getElem_nat_eq_getElem_fin`/`getElem_int_eq_getElem_idx`: **11 pairs already exist** (10 simp, 1 bridge). Two lemmas have no twin because `Idx` has no `USize` index (`getElem_usize_eq_getElem_nat`, `setElem_usize_eq_setElem_nat`), and one is `Fin`-only (`getElem_fin_eq_getElem_nat`).

**Not simp, but restated all the same.** 88 theorems that are not simp read a `Fin` tensor at a `Fin`, `Nat` or `FinHTuple` index; they are the lemmas of the entry computations and of the rounding bounds. By file: `Tensor/Internal/ProductEntries.lean` 12, `Rounding/AlgorithmsLemmas.lean` 9, `Rounding/Algorithms.lean` 8, `Rounding/TensorLemmas.lean` 8, `Tensor/Append.lean` 6, `Tensor/BasicLemmas.lean` 6, `Rounding/Internal/LogSumExp.lean` 5, `Tensor/Internal/Flat.lean` 5, `Tensor/MapLemmas.lean` 4, then 11 files with 3 or fewer. Whether these must be restated depends on the statements, not on the normal form: a lemma that reads `x[i]` with a typed `i : Fin n` becomes `x[i]` with `i : Idx 0 n` (section 2.2, the same text), and only those that read at a raw `Nat` change. The scan does not separate the two cases for the non-simp theorems.

**What does not change.** 54 simp lemmas read a container at an index `i : I` generic in the index type (`getElem_ofFn`, `getElem_add`, `getElem_map`, …): they hold at `Idx 0 n` as they are. `@[grind]` lemmas: 77 of `NumLean`, none of which reads a container by `getElem` (they are mostly order and layout lemmas of `Index/`), so the grind set is not affected. `rfl` lemmas were not counted separately.

**`SmallTensor`.** 70 simp lemmas read a `SmallTensor` at a `Nat`, `Fin` or `FinHTuple` index (`SmallTensor/Ops.lean` 19, `GetElemLemmas.lean` 14, `Elementwise.lean` 9, `Map.lean` 6, `Convert.lean`, `Cross.lean`, `Equiv.lean`, `LinAlg.lean` 4 each, `CrossLemmas.lean` and `Notation.lean` 2 each, `Internal/HasFlatRepr.lean` and `RealSpec.lean` 1 each). They are not part of the cost of `R^[n] := Tensor R (Idx 0 n)`: a `SmallTensor` is indexed by a `FinHTuple` of a static shape `h(m, n)`. They would change only if the same normal form were extended to `SmallTensor`.

### 3.2 (b) Lemmas that become simpler

The scan looks, among the 1832 tensor declarations that are not on the `Idx` side, for `Fin.cast`, `Fin.succ`, `Fin.castSucc`, `Fin.castAdd`, `Fin.natAdd`, `Fin.last`, `Fin.clamp`, `Fin.succAbove`, `Fin.divNat`/`modNat`, `finProdFinEquiv`, `Nat` `%` and a truncating `Nat` `-` with a non-numeral subtrahend. **76 declarations use at least one**: 33 in the statement (the part a user sees), 12 in the body of a definition, 31 in the term of a proof only. The operations are of two kinds:

* **Index shifts** (`succ`, `castSucc`, `castAdd`, `natAdd`, `last`, `clamp`, `succAbove`): they move an index by a constant or clamp it. With `Int` indices they are `i + 1`, `i`, `m + j`, `n`, `min (k + 1) n`, with the bound found by `omega`/`idx_bounds`. They exist because `Fin n` has no `+`: 43 declarations (statement 26 and one that mixes both kinds, body 2, proof 14).
* **Reshapes** (`Fin.cast`, `finProdFinEquiv`, `divNat`/`modNat`, `%`): equations between sizes (`nI * 1 = nI`, `nJ * nI = nI * nJ`) and the flattening of a product index. They stay when the index is an integer, because the sizes are still `Nat` products: 29 declarations (statement 6 and the mixed one, body 5, proof 17).

The truncating `Nat` subtraction in a statement (`n - 1 - i`) occurs **0 times**; there are 5 definition bodies with one (`IndexType.instSum`, `Tensor.Ragged.segmentLength`, and three in `Tensor/Internal/Notation/Slice.lean`), and none of them is an index into a tensor. The reverse access of Phase 3 (`x[n - 1 - i]`) is new code on the `Int` side and is not in this count.

The statement-level declarations by file: `Tensor/Append.lean` 6, `SmallTensor/CrossLemmas.lean` 3, `SmallTensor/Internal/Sum.lean` 3, `Tensor/MaxEntry.lean` 3, `Index/Instances/IndexType.lean`, `Rounding/Algorithms.lean`, `Rounding/Internal/LinearInterp.lean`, `Rounding/TensorLemmas.lean`, `Tensor/MapLemmas.lean` 2 each, and 1 each in 8 more files.

**Named examples**, with the form they would take over `Idx`:

1. `Tensor.getElem_append_castAdd` and `Tensor.getElem_append_natAdd` (`Tensor/Append.lean`): `(xs.append ys)[i.castAdd n] = xs[i]` and `(xs.append ys)[j.natAdd m] = ys[j]`. Over `Idx`: `(xs.append ys)[(i : Int)] = xs[i]` and `(xs.append ys)[(m : Int) + j] = ys[j]`: `castAdd` and `natAdd` disappear, the bounds are `omega` goals. `Tensor.getElem_appendRows_castAdd` and `_natAdd` are the same for rows.
2. `Tensor.getElem_push_last` and `Tensor.getElem_push_castSucc`: `(xs.push x)[Fin.last n] = x` becomes `(xs.push x)[(n : Int)] = x`, and `(xs.push x)[i.castSucc] = xs[i]` becomes `(xs.push x)[(i : Int)] = xs[i]`.
3. `Tensor.maxEntry_eq_foldl` (and `minEntry_eq_foldl`, `mapMax_eq_foldl`, `cmapMax_eq_foldl`, `minEntry_eq_neg_foldl`; `Tensor/MaxEntry.lean`, `MapLemmas.lean`): `x.maxEntry = Fin.foldl n (fun m i => ROps.max m x[i.succ]) x[0]`. Over `Idx` the fold is over `0...n` with `x[k + 1]`: `Fin.succ` is `+ 1`. This is the same loop as the `sumExp` of the trial (section 2.6).
4. `Tensor.linearInterp` (`Algorithms/LinearInterp.lean`): `f[k] + t * (f[Fin.clamp (k + 1) n] - f[k])` with `k = ROps.cellIndex s n : Fin (n + 1)`. The statement of the bounds (`Tensor.linearInterp_error_le`, `Internal.Tensor.linearInterp_error_le_of_perturb`, …) carries `Fin.succ`/`castSucc` four times. With `Int` indices: `f[min (k + 1) n]`. The law that the lawful scalar class already has, the field `cellIndex_eq` (`max 0 (min ⌊toReal x⌋ n)`), is stated in `Int`; `cellIndex_eq_clamp_floor` (`Rounding/ScalarLemmas.lean`) has to translate it to `Fin.clamp ⌊toReal x⌋₊ n` with a `Fin.ext` and `omega`, which would go away. Note that `ROps.cellIndex : R → (n : ℕ) → Fin (n + 1)` is a field of a scalar class: changing its type to `Idx 0 (n + 1)` or `Int` is an API change of `ROps`, not of a tensor lemma.
5. `Tensor.getElem_outer` (`Tensor/Algebra/ProductsLemmas.lean`) and `Tensor.getElem_transpose` (`Tensor/Transpose.lean`) are the `Fin.cast` dance: `Fin.cast h (IndexType.toFin (i, (0 : Fin 1)))`, `finProdFinEquiv`, `Fin.divNat`/`modNat`. Their statements have no `Fin` arithmetic (`(x.outer y)[i, j] = x[i] * y[j]`); the proofs do, because `outer` goes through a `reindex` along `nI * 1 = nI`. **These do not get simpler**: the equation `nI * 1 = nI` between sizes remains. This is the case for the 29 reshape declarations.

So the gain of (b) is in the shifts: 43 declarations, of which 27 (the 26 and the mixed one) have the shift in the statement. The reshapes (29) are not helped.

### 3.3 (c) Boundary lemmas, counted separately

The lemmas between a tensor and its flat specification are where an `Int` index meets a `Nat` position. The scan counts them by file (theorems; definitions and instances in brackets):

| group of files | theorems | `Tensor` and `Vector`/`Array` in one statement | mentions `toVector`, `ofVector`, `flat`, `data`, `flatEquiv`, `equivFun` | statement with an index meeting a `Nat` position (carries the cast) |
|---|---:|---:|---:|---:|
| `Tensor/Convert.lean` (+7) | 15 | 5 | 14 | 3 |
| `Tensor/Internal/Flat.lean` (+4) | 14 | 0 | 12 | 2 |
| `Tensor/Internal/KernelEntries.lean`, `ProductEntries.lean` | 15 | 3 | 15 | 1 |
| `Interface/Spec/*.lean` (+23) | 43 | 0 | 0 | 0 |
| `Interface/TensorKernel.lean`, `ComplexTensorKernel.lean`, `TensorAlgebra*.lean`, `TensorScatter.lean`, `TensorType.lean` (+9) | 34 | 0 | 0 | 1 |
| `Interface/Host/Internal/*.lean` (+123) | 32 | 17 | 13 | 0 |
| `toVector` lemmas elsewhere (`Tensor/BasicLemmas.lean` 2, `Storage/HasFlatReprLemmas.lean` 2) | 4 | 2 | 2 | 1 |
| **total** | **157** | **27** | **56** | **8** |

(The last row: `Tensor.atLayout_eq_getElem_toVector` and `Tensor.getElem_nat_eq_getElem_toVector` read a `Fin` tensor at a `Nat` position and relate it to `toVector`; the two `HasFlatRepr` lemmas are about `fromVector`/`toVector` of the flat representation and do not mention `Tensor`. The brackets count the definitions, structures and instances of the group.)

* **`Interface/Spec/*.lean` (43 theorems, 23 definitions) does not meet an `Int` index at all.** Its statements are about `Vector K n` and `Layout`s, at `Nat` positions (`Vector.tensorSum`, `getElem_tensorGemm`, …); a replacement of `R^[n]` leaves it alone. It is the spec side of the boundary.
* **The kernel refinement laws** are the 4 constructors `LawfulTensorKernelOps.mk`, `LawfulComplexTensorKernelOps.mk`, `LawfulTensorRingOps.mk`, `LawfulTensorScatterAddOps.mk` (their fields state the kernels as `Vector` specifications of the flat data, e.g. `tensorMapSum_eq_vector_tensorSum`), and the instances `instLawfulTensorKernelOpsOfArrayType`, `instLawfulTensorKernelOpsBuffer`, `instLawfulComplexTensorKernelOpsOfArrayType`, `instLawfulTensorRingOpsArray`, `instLawfulTensorScatterAddOpsArray`. They are stated at `Tensor K (Fin n)` and at flat positions: **no index appears in them**, the cast cannot be in the statement. The kernels work at a flat `Fin n`; the generic API (`Tensor.map`, `Tensor.sum`, `Tensor.matMul`, class (G) of section 1) reaches them by `reindex`, so an `Idx` tensor already goes through the same laws.
* **The statements that carry the cast** are the eight of the last column: `Tensor.getElem_toVector`, `Tensor.getElem_ofVector`, `Tensor.getElem_ofArray` (`Tensor/Convert.lean`), `Tensor.getElem_eq_getElem_flat`, `Tensor.getElem_flat` (`Tensor/Internal/Flat.lean`), `Tensor.getElem_flat_id_cast` (`Tensor/Internal/ProductEntries.lean`), `TensorType.getElem_copyGather` (`Interface/TensorType.lean`), `Tensor.getElem_nat_eq_getElem_toVector` (`Tensor/BasicLemmas.lean`). The first five are generic in the index type (flat positions `Fin (nI * nX)` or `Fin nI`); the last three are stated at `Fin`.

**The shape at `Idx` today.** `Tensor.getElem_ofVector` is stated with `IndexType.toFin`: `(Tensor.ofVector xs)[i] = xs[↑(toFin i)]` for any `I`. At `Idx 0 n` the position is rewritten by `Idx.indexType_toFin_val : ↑(toFin i) = (↑i - lo).toNat` (simp, `rfl`). Checked in a scratch file, not in the repository: for `i : Idx 0 n` and `xs : Vector X n`,

```lean
example (xs : Vector X n) (i : Idx 0 n) :
    (Tensor.ofVector (I := Idx 0 n) xs)[i] = xs[(i.val).toNat]'_ := by
  rw [Tensor.getElem_ofVector]; simp          -- Idx.indexType_toFin_val, then `sub_zero`
```

and the other direction, `Tensor.getElem_toVector : xs.toVector[k] = xs[fromFin ⟨k, hk⟩]`, has `Idx.val_fromFin : ↑(fromFin k) = lo + ↑↑k` as its cast: `0 + ↑k` at `lo = 0`. Going from there to the raw read `xs[(k : Int)]` takes the non-simp bridge `Tensor.getElem_int_eq_getElem_idx` and an `Idx.ext` with `simp` (a `rw [getElem_toVector, getElem_int_eq_getElem_idx]; congr 1; ext; simp` proof): the normal form keeps a typed index typed, so the two ends meet by a bridge, not by `simp` alone. **At `lo = 0` the cast is `i.toNat` in one direction and `(k : Int)` in the other**, and `(i - lo).toNat` for any other `lo`: the lemma text is unchanged because it is generic, the cost is in its use.
`Tensor.getElem_ofFn_int : (Tensor.ofFn f)[k]'h = f ⟨k, h.1, h.2⟩` (for `f : Idx lo hi → X`) is the Idx-side form of the boundary between a function and a tensor: the `Nat` position of `Tensor.getElem_ofFn_nat` (`f ⟨k, h⟩`) becomes the integer with a pair of bounds.

**How many carry the cast.** In the statements, 8 of the 157 theorems of (c). In the proofs, the 56 that mention the flat conversions go through `toFin`/`fromFin` and meet `Idx.indexType_toFin_val`/`Idx.val_fromFin` when instantiated at `Idx lo hi`; at `lo = 0` the cast is `Int.toNat`, otherwise `(i - lo).toNat`. A boundary lemma needs a restatement only if it is stated at `Fin n` (3 of the 8), and a proof only if it spells out `Fin.val`.

### 3.4 (d) The cost already paid in this plan

`git diff edd7fb8..HEAD -- NumLean/Tensor/BasicLemmas.lean` is **225 added lines (181 without blank lines), 1 removed (a docstring line), 28 theorems**: 26 simp lemmas and 2 non-simp bridges (`getElem_int_eq_getElem_idx`, `getElem_nat_eq_getElem_fin`). By commit: `phase-1/s6` 5 (the `Idx` section: four simp lemmas and the bridge), `phase-2/s3` 2 (`Idx.getElem_eq_getElem_val`, `Idx.setElem_eq_setElem_val`), `phase-2/s4` 19 (the `Fin` normal form and the conversions of raw `Nat`, `Int64`, `Int32`, `USize` into it, both sides), `phase-2/s5` 2 (`IdxOf.getElem_eq_getElem_val`, `IdxOf.setElem_eq_setElem_val`). By family: 4 container operations (`ofFn`, `replicate`, `setElem` equal and different index) times 2 index kinds (`Fin` with `Nat`, `Idx` with `Int`) = 8 lemmas; 6 + 8 conversions of the machine and the other raw index types into the normal form (`Nat`, `Int`, `Int64`, `Int32`, `USize`, get and set); 4 for an `Idx` read through its value; 2 bridges.
The unit price is therefore **about 8 lines (6.5 without blank lines) per lemma, 28 lemmas for the four container operations and the five raw index types**, in a file the whole library imports (the first step rebuilt everything). A further container operation that is not generic in the index type would cost one lemma per index kind (two, `Fin`/`Nat` and `Idx`/`Int`) on top of the conversions that exist; the generic lemmas (`getElem_map`, …) cost nothing.

### 3.5 Summary and conclusion

| | what | count |
|---|---|---:|
| (a) | simp lemmas that read a `Fin` tensor at a `Fin`/`Nat` index and are restated | 28 (+ 12 already done in the template, 11 `Fin`/`Idx` pairs; + 88 non-simp theorems; `SmallTensor`: 70, not part of the cost) |
| (b) | declarations with `Fin` arithmetic that gets simpler (index shifts) | 43 of 76 (statement 26 + 1 mixed; body 2; proof 14); reshapes, not helped: 29 |
| (c) | boundary theorems (Convert, Flat, Spec, kernel laws and instances) | 157; with the cast in the statement 8; mentioning the flat conversions 56; the 43 of `Interface/Spec` untouched |
| (d) | normal-form lemmas added by Phases 1 and 2 | 28 theorems, 225 lines, 4 commits |

The simp normal form `x[i]`, `i : Int` costs **28 restated simp lemmas (24 of them the kernel entry formulas, which are (R) for the kernel reason anyway)** against the 28 that the plan has already paid; the boundary to the `Vector` specification costs **8 statements with a cast**, because the boundary lemmas are generic in the index type and the kernel laws mention no index at all. It makes **43 declarations simpler** (`castAdd`, `natAdd`, `last`, `succ`, `clamp` become `+`, a literal and `min`), and leaves the 29 size casts of `Fin.cast`/`finProdFinEquiv` as they are.

## 4. Downstream

**Question.** How many sites in SciLean, SciLeanFEM, SciLeanFMM, SciLeanAMR, NumLeanSparse and NumLeanOpenCL use `Fin` as a tensor index, how many index a tensor by a raw `Nat`, and does any of them use the class `UntypedIndex` that Phase 2 changed (rule 1)? All six were read only.

### 4.1 What was read

The files are the `*.lean` files that git tracks at `HEAD` of each checkout (`git -C ~/scilean/<repo> ls-files '*.lean'`; extracted with `git archive HEAD`, so uncommitted files such as `SciLean/Doodle.lean` and the `.lake`, `.agentcall` and vendored trees are not read). Comments, doc comments and string literals are blanked before matching.

| repo | branch @ commit | tracked `*.lean` files | lines | NumLean pinned in `lake-manifest.json` |
|---|---|---:|---:|---|
| SciLean | `master` @ `43c8f8e` | 287 | 87 060 | `68922ed0` (`v4.35.0`) |
| SciLeanFEM | `master` @ `6faac9a` | 414 | 105 864 | `68922ed0` |
| SciLeanFMM | `master` @ `424f485` | 136 | 37 714 | `68922ed0` |
| SciLeanAMR | `master` @ `05b7b6e` | 103 | 17 994 | `68922ed0` |
| NumLeanSparse | `master` @ `b8d7e58` | 139 | 25 286 | `edd7fb83` (the base of this plan) |
| NumLeanOpenCL | `master` @ `e70f0e3` | 96 | 20 638 | `68922ed0` |

**Two facts about the dependency.** (1) None of the six defines its own `^[` notation (`grep` for `syntax`/`notation`/`macro`/`elab` lines with `"^["`: none), so `X^[…]` is NumLean's `Tensor`; the one other meaning is `Nat.iterate`, `f^[n] x`, which the scan removes (it reads `^[…]` followed by a term as an iterate; 50 hits in SciLean, 1 in SciLeanFEM, 1 in SciLeanFMM, 3 in SciLeanAMR). SciLeanTests is a tracked directory of the SciLean repository, so it is counted. (2) Five of the six pin `68922ed0` of 2 November 2026, an ancestor of the plan's base `edd7fb8` of 16 November: the layout is `NumLean/Data/…` and the small-tensor type is still called `STensor` (SciLeanFMM writes `STensor R h(3)`, `STensorOps`; the current NumLean has no `STensor`). None of the five builds against the current master without a bump, with or without this plan; NumLeanSparse is on the plan's base. The counts below read `STensor` as `SmallTensor`.

### 4.2 Categories and how they were matched

The scanner is `scan.py` (appendix A.8: the regexes are in it). It is lexical, with a light resolution of binders: the type of an identifier is read from its first `x : T` binding in the `variable` lines of the file and the declaration so far.

* **(a) `Fin` as a tensor index**, five kinds, counted per match:
  * `a1` `X^[args]` with a size argument (a number, a variable of type `ℕ`, an expression `n * n`, `A.n`), but not `R^[I]` with an index-type variable `I` (`[IndexType I n]`, `I : Type`: the generic ones, counted apart as `R^[I]`, which do not change) and not `R^[Idx …]`;
  * `a2` `Tensor X (Fin n)`, `Tensor X (Fin m × Fin n)` written out;
  * `a3` `SmallTensor R h(…)` (and `STensor R h(…)`), and `FinHTuple`;
  * `a4` Fin binders that make a tensor: `⊞ (i j : Fin n) =>`, `Tensor.ofFn fun i : Fin n =>`, and `∑ i : Fin n, … x[i] …`;
  * `a5` a read `x[i]` (also `x[(i, j)]`, tuples) whose index variable is bound as `Fin` and whose container is bound with a tensor type.
* **(a+) unresolved subscripts.** `x[i]` where the container or the index could not be resolved (a lambda binder, a field `r.weights[i]`, `x[(i, j)]` with `i` bound by `fun`). The scan cannot tell a tensor from an `Array` here, so these are kept out of (a) and (b) and sampled apart; `a[i]!` and `a[i]?` (`Array`/`List` reads) are dropped, and so is every subscript whose container is bound as `Array`, `Vector`, `List` or `Buffer`.
* **(b) Raw `Nat` indexing**: `x[0]`, `x[i.1]`, `x[i.val]`, `x[(i : ℕ)]`, `x[k]'h` with `k` bound as `ℕ`, on a container that is a tensor or unresolved (`b-nat`, `b-nat?`); and flat accesses: `uget`, `.flat`, `Buffer.get/set/uget/uset`, `.getNat!`, `ArrayType.get/set` (`flat`), and explicit calls `getElem x i h` (`getElem`). Mentions in a `simp [..]`/`rw [..]` list and lemma names are not counted.
* **(c)** `UntypedIndex`, `dom_equiv` (the class that changed; `ofRaw` and `.equiv` appear only with it), `Idx`, `IdxOf`, `Idx32`, `Idx64` (as NumLean names, not `Th.Idx` or a local `Idx`), and a read whose index variable is bound as `Int`, `Int64`, `Int32` or `Idx`.

A site is a pattern match, not a declaration, and one text can match two kinds (`(STensor Float h(3))^[n]` is an `a1` and an `a3`); the counts are not disjoint across kinds.

### 4.3 Counts

Sites (and files with at least one site). `(a)` is the sum of the five kinds; `(a+)` and `(b)` are as above.

| repo | (a) sites (files) | `a1` `R^[n]` | `a2` `Tensor X (Fin n)` | `a3` `SmallTensor`/`FinHTuple` | `a4` Fin binders | `a5` Fin reads | generic `R^[I]` (not counted) | (a+) unresolved (files) | (b) sites (files) | of which `Nat` | of which flat/`getElem` | (c) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| SciLean | 3703 (130) | 3084 | 0 | 0 | 466 | 153 | 2275 | 1095 (66) | 257 (26) | 256 | 1 | 0 |
| SciLeanFEM | 699 (67) | 474 | 0 | 0 | 175 | 50 | 0 | 360 (71) | 26 (9) | 25 | 1 | 0 |
| SciLeanFMM | 2492 (73) | 424 | 1126 | 529 | 181 | 232 | 0 | 147 (25) | 548 (19) | 542 | 6 | 0 |
| SciLeanAMR | 154 (29) | 0 | 151 | 0 | 3 | 0 | 0 | 20 (5) | 108 (15) | 101 | 7 | 0 |
| NumLeanSparse | 611 (85) | 0 | 361 | 222 | 9 | 19 | 0 | 494 (84) | 608 (57) | 52 | 556 | 0 |
| NumLeanOpenCL | 989 (51) | 674 | 248 | 45 | 12 | 10 | 47 | 35 (9) | 11 (5) | 1 | 10 | 0 |
| **six repos** | **8648** | 4656 | 1886 | 796 | 846 | 464 | 2322 | 2151 | 1558 | 977 | 581 | **0** |

`(c)` is 0 everywhere: **`UntypedIndex`, `dom_equiv`, `ofRaw` and every NumLean `Idx`, `Idx32`, `Idx64`, `IdxOf` occur 0 times** in the six repositories (`grep -rwE 'UntypedIndex|IdxOf|Idx64|Idx32|dom_equiv|ofRaw'` finds nothing, and `grep -P '(?<![\w.])Idx\b'` finds only SciLeanFMM's own `Idx`). `Int64` and `Int32` occur 4 times as names (2 in a test of NumLeanOpenCL that fills a matrix of that element type, 2 in a Morton-key conversion of SciLeanAMR), never as an index type. The scan's raw `(c)` hits were all false: 27 in SciLeanFMM are its own type `abbrev Idx (p : ℕ) := (n : Fin p) × Fin (2 * n + 1)` (`SciLeanFMM/Theory/Laplace3D/Matrix.lean`, also `Th.Idx`), and 7 in SciLean are `Fin`-indexed reads whose statement mentions an `i : ℤ` elsewhere (they are `a5`). **The rule-1 check holds: no downstream code depends on the class `UntypedIndex` that Phase 2 changed.** The one thing that would break them is the version they pin, which is independent of this plan.

### 4.4 Sampled false positives

A manual sample, drawn with a fixed seed (`sample.py`, appendix A.8) from the final scan: 20 sites for (a) and 20 for (b) per repo (all sites if fewer), 10 for the unresolved `a5` and 10 for the unresolved subscripts. Every sampled line was read with its file, and judged against the type of its container.

| repo | (a) false positives | (a+) share that is a NumLean tensor read (sample) | (b) false positives |
|---|---|---|---|
| SciLean | 1 / 20 (a `∑ i : Fin n` over a function) | 16 / 20 | 1 / 20 (`𝓝[≠] 0`): the reads are `x[0]`, `x[1]` and `r.x[0]` on `Float^[2]` |
| SciLeanFEM | 0 / 20 | 17 / 20 | 18 / 26 (all 26 read; `Array`/`List` fields such as `c.freeList[k]`, a JSON `getNat?`; the 8 tensor reads are `x[0]`, `x[1]` in `Gluing.lean`) |
| SciLeanFMM | 0 / 20 (+ 12 / 12 on `STensor … h(…)`) | 17 / 20 | 0 / 20 on `b-nat?` (reads `g[0]`, `z[1]` of `STensor R h(3)`); the 3 `b-nat` hits are `Array` reads |
| SciLeanAMR | 0 / 20 | 2 / 11 | 20 / 20 on `b-nat?` (`Key.coord[a.val]` is a `Vector`, `bricks[i]` an `Array`): no raw `Nat` tensor read; the 7 flat `uget` are right |
| NumLeanSparse | 0 / 20 | 15 / 20 | 0 / 20 on flat `uget`/`ArrayType.get`/`getNat!`; of the 52 `Nat` hits 26 were read, all on its own `IndexArray`/`pointers`, none on a NumLean tensor |
| NumLeanOpenCL | 0 / 20 | 15 / 15 | 2 / 11 (a string that contains `uget`, an `Array` read) |
| **all** | **1 / 120 (0.8 %)** | **82 / 106 (77 %)** | **41 / 117 (35 %)**, dominated by the two repos whose raw `Nat` sites are `Array`/`Vector` reads (FEM, AMR) |

Read the (b) column as: the `Nat` column of the table is an upper bound for SciLeanFEM (25 → about 8 tensor reads), SciLeanAMR (101 → 0), NumLeanSparse (52 → 0 on a NumLean tensor); it is accurate for SciLean (256 → about 245), SciLeanFMM (542 → about 539) and NumLeanOpenCL (1 → 0). The flat column is accurate. The scan's sampling covers each category as it stood at that time; the later change of the scan (a `getElem` regex that no longer matches `.getElem`, and the `STensor` spelling in `a3`) removed 2 false positives and added 529 `a3` hits that were checked on 12 of 12.

### 4.5 The five files with the most sites per repo

(a), including the Fin-typed reads at unresolved containers (`a5`), then (b):

| repo | (a) | (b) |
|---|---|---|
| SciLean | `SciLeanTests/LinearAlgebra.lean` 638, `SciLeanTests/FiniteDifferences.lean` 222, `SciLeanTests/LinearAlgebraGeneral.lean` 192, `SciLeanTests/ODEGeneral.lean` 184, `SciLeanTests/ODE.lean` 159 | `SciLeanTests/Optimization.lean` 115, `SciLeanTests/Bench.lean` 39, `SciLean/Examples.lean` 28, `SciLeanTests/RootFinding.lean` 16, `SciLeanTests/NonFinite.lean` 11 |
| SciLeanFEM | `SciLeanFEM/Assembly/Internal/Spec/Transport.lean` 68, `…/Assembly/Internal/Impl/Kernel.lean` 36, `…/Space/Internal/Impl/Transport.lean` 35, `…/Mesh/Internal/Impl/Geometry.lean` 33, `…/Assembly/Internal/Spec/Kernel.lean` 32 | `…/Assembly/Internal/Spec/Eliminate.lean` 10, `SciLeanFEMTests/Impl/Gluing.lean` 8, `…/Space/Internal/Impl/Transport.lean` 2, `SciLeanFEMTests/Snapshot/Tabulate.lean` 1, `…/Element/Internal/Impl/Tabulate.lean` 1 |
| SciLeanFMM | `SciLeanFMMTests/Laplace3DStyles.lean` 274, `SciLeanFMMTests/Laplace3DOps.lean` 130, `SciLeanFMMTests/Laplace3DFMM.lean` 122, `SciLeanFMM/Impl/Laplace3D/Ops.lean` 117, `SciLeanFMM/Spec/Flat/KernelSpec.lean` 115 | `SciLeanFMMTests/Laplace3DOps.lean` 168, `SciLeanFMM/Spec/Laplace3D/KernelSpec.lean` 54, `SciLeanFMMTests/Laplace3DStyles.lean` 50, `SciLeanFMMTests/Laplace3D.lean` 44, `SciLeanFMMTests/Laplace3DFMM.lean` 42 |
| SciLeanAMR | `SciLeanAMR/Calculus/Internal/Impl/PoissonPlan.lean` 36, `…/Field/Internal/Impl/GhostFlat.lean` 16, `…/Core/Internal/Impl/UVec.lean` 14, `SciLeanAMRBench/Main.lean` 13, `…/Interpolate/Basic.lean` 9 | (false positives, see 4.4): `…/Octree/Internal/Spec/Geometry.lean` 38, `…/Core/Internal/Spec/KeyMorton.lean` 13; the real flat accesses are in `…/Core/Internal/Impl/Flat.lean` and `UVec.lean` |
| NumLeanSparse | `NumLeanSparse/Internal/BlockMatrixProduct/KernelsSpec.lean` 37, `…/BlockMatrixProduct/ScatterDispatch.lean` 35, `…/BlockMatrixProduct/ScatterKernelsSpec.lean` 28, `NumLeanSparseBench/Main.lean` 27, `NumLeanSparse/BlockMatrixProduct.lean` 27 | `…/Internal/CooTensor/RunsSpec.lean` 54, `…/Internal/SparseVector/ScatterSpec.lean` 49, `NumLeanSparseTests/SegmentLoop.lean` 46, `…/SparseMatrixProduct/MatrixKernelsSpec.lean` 37, `…/Compressed/CountPointersSpec.lean` 30 (flat `uget`) |
| NumLeanOpenCL | `NumLeanOpenCL/Data/Ring/Elementwise.lean` 73, `Tests/OpenCLTests/RingElementwise.lean` 63, `…/TensorNested.lean` 57, `…/RingGemm.lean` 43, `…/TensorTransfer.lean` 42 | `Tests/OpenCLTests/TensorArrayType.lean` 5, `NumLeanOpenCL/Data/Tensor/ArrayType.lean` 2, `…/Ring/LawsReduce.lean` 2, `…/Ring/Laws.lean` 1, `Tests/OpenCLTests/CLTensor64.lean` 1 |

### 4.6 What a migration would involve

* **SciLean.** 3084 `R^[n]` sites and 2275 generic `R^[I]` ones in 113 files, most of them signatures and the tests (the first five files above are all under `SciLeanTests/`). If `R^[n]` simply changes its meaning, the types need no edit; the cost is in the 340 `Tensor.ofFn fun i : Fin n =>` and 126 `∑ i : Fin n` sites, whose binders become `Idx 0 n`, and in the specifications of `FiniteDifferences` and `Quadrature` (`∀ i : Fin n, u[i] = …`, `finRotate`, `Fin.cast`), which are the (R)/(M) statements of section 1. The raw reads are literals (`x[0]`, `x[1]` in `Optimization`/`RootFinding`), which elaborate at either index type.
* **SciLeanFEM.** 474 `R^[n]` and `R^[n, P.dim]` sites with computed sizes (types unchanged), 141 `Tensor.ofFn fun i : Fin … =>` and 34 `∑ i : Fin …` binders (mostly in `Assembly`, `Mesh`, `Space/Transport`), and Fin-typed reads that meet Mathlib objects (`Matrix`, `Fin d → ℝ` coordinates of `PrismRepr`), which keep `Fin` by rule 5; the `Nat` reads are not tensor reads.
* **SciLeanFMM.** The largest explicit-`Fin` repository: 1126 written-out `Tensor C (Fin (p * p))` (flat matrices of multipole coefficients, flat positions that stay `Fin`), 529 `STensor … h(3)` (small tensors, unaffected by the index type of `R^[n]`) and about 540 literal reads `g[0]`, `z[1]` of them; its own `Th.Idx p` is unrelated to NumLean's `Idx`. It needs the `STensor` → `SmallTensor` rename first, whatever the plan decides.
* **SciLeanAMR.** 151 written-out `Tensor R (Fin n)` and no `R^[n]`: the code addresses tensors through `USize` helpers (`tget`, `tgetLt`, `tsetRun`, `uget`, in `Core/Internal/Impl/UVec.lean` and `Flat.lean`), so a change of the index type touches the 151 types only. The `Nat` sites of the scan are `Vector`/`Array` reads, not tensor reads.
* **NumLeanSparse.** 361 written-out `Tensor X (Fin nnz)`, 222 `SmallTensor`/`FinHTuple` sites, and 556 flat `uget`/`ArrayType.get`/`getNat!` accesses to the stored index arrays (`IndexInteger`, `Store`), which a replacement of `R^[n]` does not touch. Its raw `Nat` reads go to its own `IndexArray`; this is the subject of section 5.
* **NumLeanOpenCL.** 674 `R^[n]` (`(CL K)^[n]`, `Float32^[n]`), 248 written-out `Tensor K (Fin n)`, 45 `FinHTuple` and 12 Fin binders, nearly all in `Tests/OpenCLTests/` and in `Data/Ring/`; it mirrors NumLean's `Layout`/`FinHTuple` interface (`Layout shape h(n)`, `FinHTuple.sum_fromFin`), so it follows the (R) layer of section 1 rather than the index type.

### 4.7 Summary

The six repositories have **8648 sites** that write `Fin` as a tensor index (4656 of them `R^[n]` types that would change meaning but not text), **977 raw `Nat` reads** by the scan and about **800 after the sampled correction** (SciLean about 245, SciLeanFMM about 539, SciLeanFEM about 8, the others 0 on a NumLean tensor), **581 flat accesses** that do not depend on the index type, and **0 uses of the class that Phase 2 changed**. The cost of a replacement downstream is concentrated in the Fin binders of constructions and sums (846 sites) and in the written-out `Tensor X (Fin n)` types (1886): `R^[n]` itself is a text that can keep its spelling.


## 5. Stored indices

**Question.** NumLeanSparse's `IndexInteger` is unsigned (`UInt32`, `UInt64`, `Nat`); NumLean's index arithmetic (`Idx`, `Idx64`, `Idx32`) is signed (`Int`, `Int64`, `Int32`) and written once per width. What would one signed class, shared by index arithmetic and by stored index arrays, look like, and what changes at the NumLeanSparse merge? This is a proposal; nothing was written in either repository (read only: `IndexInteger.lean`, `IndexIntegerLemmas.lean`, `Storage.lean`, `Dispatch.lean`, `Raw.lean` of NumLeanSparse at `b8d7e58`; `Index/IdxMachine.lean`, `IdxMachineLemmas.lean`, `Index/Instances/Idx.lean`, `UntypedIndex.lean`, `Tactic/IdxBounds.lean`, `Scalar/Integers.lean`, `Interface/ArrayType.lean` of NumLean).

### 5.1 What exists on the two sides

**NumLeanSparse.** `IndexArray n` is an array of `n` natural numbers, the quotient of the representation `IndexArray.Storage n` by equal entries (`Storage.u32 (Buffer UInt32)`, `u64 (Buffer UInt64)`, `nat (Array Nat)`); the logic speaks `Nat` entries and the storage is picked from a bound (`ofFn bound`: 32-bit words if `bound ≤ 2 ^ 31`, 64-bit if `bound ≤ 2 ^ 63`, `Nat` otherwise). `IndexInteger ι` (`Internal/IndexArray/IndexInteger.lean`, 378 lines) is the class of the three entry types, with their store, so that a kernel is written once over `[IndexInteger ι]` and specialised at each width (`Dispatch.lean`: `withStorage`, one size test, one match, one loop; the IR tests assert no boxing). The fields are: `Store`, `size`, `uget`, `toNat`, `toUSize` (truncating), `ofNat` (truncating), `ofNatUSize`, `ofUFn`, `emptyWithCapacity`, `push`, `wrap`, the three decisions `decLt`/`decLe`/`decEq`, and the laws `toNat_uget`, `lt_iff_toNat_lt`, `le_iff_toNat_le`, `toNat_inj`, `toNat_ofNat` (below `2 ^ 31`), `toNat_lt_of_toNat_ofNat_ne`, `toUSize_eq`, `uget_ofUFn`, `uget_push`, `toNat_ofNatUSize`, `size_ofUFn`, `size_push`, `size_emptyWithCapacity`. Its own docstring and `Raw.lean` already say that "below these thresholds signed and unsigned words agree": the thresholds `2 ^ 31` and `2 ^ 63` are the signed ones, because the buffers go to SuiteSparse as `int32_t`/`int64_t` unchanged (`toBuffer32 x (h : x.Bounded (2 ^ 31)) : Buffer UInt32`).

**NumLean.** There is no common integer class: core's `Lean.Grind.ToInt` (v4.35.0, `Init/Grind/ToInt.lean`) is an empty class kept only for the stage0 binary, `IdxOf α lo hi` is generic in `α` through `UntypedIndex (Idx lo hi) α dom`, and everything about the width is written twice, once for `Int64` and once for `Int32` (the lemma names carry `64`/`32` and `int64`/`int32`). `Buffer Int32`, `Buffer Int64` exist (`ByteRepr`, `HasDefaultFlatRepr` in `Scalar/Integers.lean`); `Array Int` is the unpacked store.

### 5.2 The class

Two layers, following `NumLean/README.md`: a program (a loop, a read, `x[idx[k]]`) takes the data class; the laws sit in a `Lawful` class, with the value `toInt` as the exact model, as `toReal` is for scalars. `toInt` is a field of the data class here, not a separate parameter class, because index code computes with it (`Idx` bounds) and `Int` costs nothing at the type level.

```lean
/-- Index integers: `Int32`, `Int64`, `Int` (signed) and `UInt32`, `UInt64`, `Nat` (unsigned, kept for
NumLeanSparse's current storages). Data and the laws that hold for every instance. -/
@[hierarchy_graph ...]
class IndexIntOps (ι : Type) extends LT ι, LE ι, Add ι, Sub ι, Mul ι, DecidableEq ι where
  /-- The integers `ι` represents: `[-2^31, 2^31)`, `[-2^63, 2^63)`, `[0, 2^32)`, `[0, 2^64)`, all of `ℤ`, `ℕ`.
  Convex, so two end points say that an interval fits. -/
  Fits : Int → Prop
  /-- The value. -/
  toInt : ι → Int
  /-- The element of value `v`; truncating, exact when `Fits v`. -/
  ofInt : Int → ι
  /-- A position, without a sign test: the value reduced modulo `2^64`; exact on `0 ≤ toInt x`. This is the
  run-time body of every raw read, so no `@[csimp]` theorem per instance is needed (today
  `instUntypedIndexFinInt64Impl` and `…Int32Impl`). -/
  toUSize : ι → USize
  ofUSize : USize → ι
  decLt (x y : ι) : Decidable (x < y)   -- likewise `decLe`; `DecidableEq` is a parent
  fits_toInt (x : ι) : Fits (toInt x)
  toInt_ofInt (v : Int) (h : Fits v) : toInt (ofInt v) = v
  toInt_add (a b : ι) (h : Fits (toInt a + toInt b)) : toInt (a + b) = toInt a + toInt b
  toInt_sub (a b : ι) (h : Fits (toInt a - toInt b)) : toInt (a - b) = toInt a - toInt b
  toInt_mul (a b : ι) (h : Fits (toInt a * toInt b)) : toInt (a * b) = toInt a * toInt b
  toUSize_eq (x : ι) (h : 0 ≤ toInt x) : (toUSize x).toNat = (toInt x).toNat
  lt_iff_toInt_lt (x y : ι) : x < y ↔ toInt x < toInt y        -- likewise `le`, `toInt_inj`
  toInt_ofUSize (u : USize) (h : Fits u.toNat) : toInt (ofUSize u) = u.toNat

instance : IndexIntOps Int32 := …   instance : IndexIntOps Int64 := …   instance : IndexIntOps Int := …
instance : IndexIntOps UInt32 := …  instance : IndexIntOps UInt64 := …  instance : IndexIntOps Nat := …

/-- NumLeanSparse: the store of the entries, over `ArrayType` (which has `size`, `uget`, `push`,
`emptyWithCapacity`) plus the two operations it lacks. -/
class IndexInteger (ι : Type) extends IndexIntOps ι where
  Store : Type
  [arr : ArrayType Store ι]
  ofUFn (m : Nat) (f : (k : USize) → k.toNat < m → ι) : Store
  size_ofUFn …  uget_ofUFn …
  wrap {n : Nat} (s : Store) (h : ArrayType.size s = n) : IndexArray.Storage n    -- the sparse-side field
```

**What goes where.** (This is the split asked for; there is no float in the picture, so the criterion of the README is the one for `ArrayType`: a law that every instance satisfies is a field of the `Ops` class; `Lawful` is for the exact model of an instance.)

| field | `IndexIntOps` (data, laws of every instance) | `LawfulIndexIntOps` (exact model) |
|---|---|---|
| `Fits`, `toInt`, `ofInt`, `toUSize`, `ofUSize`, `+ - *`, `<`, `≤`, `decLt`, `decLe`, `DecidableEq` | data | |
| `fits_toInt` (the width bound `minValue ≤ toInt x`, `toInt x < 2^(w-1)`), `toInt_ofInt` (exact in range) | laws, every instance | |
| `toUSize_eq`, `toInt_ofUSize` | laws, every instance | |
| `toInt_add`, `toInt_sub`, `toInt_mul` without overflow | | exact arithmetic, as `LawfulROps.toReal_add`: it states that the machine type is a window of `ℤ` |
| `lt_iff_toInt_lt`, `le_iff_toInt_le`, `toInt_inj` (comparison through `toInt`) | | exact order, as `LawfulROps` |
| store: `size`, `uget`, `push`, `emptyWithCapacity` | in `ArrayType` already | |
| `ofUFn`, `size_ofUFn`, `uget_ofUFn` | in `IndexInteger` (or one field `ofUFn` of `ArrayType`) | |

Each `Lawful` law is a hypothesis-free statement of the window: there is no theorem that takes a law as a hypothesis. A theorem that needs "no overflow" takes the side condition (`Fits …`), as `addInt64` takes `-2^63 ≤ lo + k.toInt ∧ hi + k.toInt ≤ 2^63` today.

**Instances.** `Int32`, `Int64` (`Fits v := -2^31 ≤ v ∧ v < 2^31`, resp. `2^63`; `toUSize x := x.toUInt32.toUSize`, resp. `x.toUInt64.toUSize`; store `Buffer Int32`, `Buffer Int64`), `Int` (`Fits := True`, store `Array Int`), and, if they stay, `UInt32`, `UInt64`, `Nat` (as they are today, with `toInt x := x.toNat`). `IdxOf α lo hi` and `Idx.instUntypedIndexInt*`/`instUntypedIndexFinInt*` become one instance each over `[IndexIntOps α]`, with the domain `lo ≤ toInt i ∧ toInt i < hi`.

### 5.3 What it unifies in NumLean

The per-width declarations that exist now (read from the sources; "pair" is one `Int64` copy and its `Int32` copy):

| file | per-width declarations | what they become |
|---|---:|---|
| `Index/IdxMachine.lean` | 16: the four `HAdd`/`HSub (IdxOf …) Nat` instances; `toInt_add_int64/32`, `toInt_sub_int64/32`, `toInt_ofInt_sub_int64/32`; `addInt64/32`, `subInt64/32`, `rev64/32` | 8: two `HAdd`/`HSub` instances, the three `toInt_…` lemmas (corollaries of the class laws), `IdxOf.addInt`, `subInt`, `rev` (their overflow conditions become `Fits`) |
| `Index/IdxMachineLemmas.lean` | 22: `lo_le_int64/32`, `lt_hi_int64/32`, `val_toIdx_int64/32`; `hAdd_nat_int64/32`, `hSub_nat_int64/32`; `val_`/`toIdx_` of `addInt`, `subInt`, `rev` at both widths | 11 |
| `Index/Instances/Idx.lean` | 2: `Idx.instUntypedIndexInt64`, `…Int32` (with `Int` and `Nat`: 4) | 1 (+ `Nat`) |
| `Index/Instances/UntypedIndex.lean` | 8: `instUntypedIndexFinInt64/32`, their `…Impl` bodies, the two `@[csimp]` theorems, `int64_toNat_toUInt64_of_toInt_nonneg`, `int32_…` | 1 instance; the four `Impl`/`csimp` declarations and the two conversion lemmas are the field `toUSize` and its law `toUSize_eq` (counted as removed) |
| `Tensor/BasicLemmas.lean` | 8: `getElem_`/`setElem_` `int64`/`int32` at `Idx` (4) and at `Fin` (4) | 4 |
| `Tactic/IdxBounds.lean` | a table of two triples `(toInt, le_toInt, toInt_lt)` and two lists of 10 core lemma names (`Int64.toInt_add`, …, `Nat.toInt64`) | one `fits_toInt` fact per `toInt e` subterm and the class laws as the simp set; the 20 names go |

**56 declarations in five files merge into 25** (8 + 11 + 1 + 1 + 4, net −31): every pair becomes one generic declaration over `[IndexIntOps α]`, and the four `Impl`/`csimp` declarations and the two conversion lemmas of `UntypedIndex.lean` disappear into the field `toUSize` and its law. The tactic's two-entry table and its 20 lemma names become instance-driven. The `Int`, `Nat`, `USize` raw instances (`Idx.instUntypedIndex`, `…Nat`, `instUntypedIndexFinInt`, `…FinUSize`) are the same instance at another `ι`; I count them as covered, not as removed.

### 5.4 Stored indices

CSR/CSC pointer and index arrays as `Buffer Int32` or `Buffer Int64` (the `Storage` constructors `i32`, `i64`; the `nat` one stays at `Array Nat`/`Array Int`) with the invariant that every entry is nonnegative, a proof field of `Storage` (`∀ k, 0 ≤ toInt (data.get k)`) that is erased at run time, together with the bounds `Bounded` that exist now.

`x[idx[k]]`, with `idx : IndexArray n` held as `Buffer Int32`:

1. `uget` gives `i : Int32`; the kernel needs a `USize` position and the proof `i.toInt < nI`.
2. The read goes through `UntypedIndex (Fin nI) Int32 (fun i => 0 ≤ toInt i ∧ toInt i < nI)`, whose `ofRaw i h` is `⟨(toUSize i).toNat, _⟩` with the proof `h`: the nonnegativity comes from the stored invariant (the link `hx` of `withStorage` already carries the entries and their bounds to the kernel).
3. **Cost in the read path.** `toUSize` of an `Int32` is `x.toUInt32.toUSize`, the reinterpretation and zero extension that `UInt32.toUSize` is today: the same instructions, no sign test and no `Int`. This is the point of the Phase 3 s2 `@[csimp]` body: before it, `ofRaw` was `i.toInt.toNat` (`toNatClampNeg`), a boxed `Int`, and the proved replacement `i.toUInt64.toNat` has no sign test either. The sign test would only appear where the domain is not known, for example an `Int32` that comes from outside; it is paid once, at the entry (`ofBuffer32` checks the entries in one pass, as `IndexArray.ofArray` takes the bound in one pass today). I did not measure it: the claim is that the compiled loops are the same, and the test that would pin it is the existing `NumLeanSparseTests/IndexArrayIR.lean` run at `Int32`/`Int64` (no box, no closure, no `Nat` arithmetic).
4. A raw `Int32` tensor index in index arithmetic (`x[i + 1]`, `x[n.toInt32 - 1 - i]`) is the same path with a bound from `idx_bounds`.

What the signed store gives that the unsigned one does not: the buffer of `Buffer Int32` is the C `int32_t` array by type, with no `Bounded (2 ^ 31)` hypothesis (`toBuffer32 : Buffer UInt32` needs it today), and `idx[k] - 1`, `hi - 1 - idx[k]` do not wrap.

### 5.5 What changes at the NumLeanSparse merge

**Fields and laws of `IndexInteger`.** Left column: today; right: after re-basing on `IndexIntOps`. Counts: uses in NumLeanSparse (all tracked files, comments stripped, method in A.9).

| today | after | uses (files) |
|---|---|---|
| `toNat : ι → Nat` | derived: `toNat x := (toInt x).toNat`; equal to the value on nonnegative entries (stored entries are) | `toNat` as a token 1950 (55 files), but this counts every `USize`/`UInt` `toNat`; the class one is not separable by text |
| `lt_iff_toNat_lt`, `le_iff_toNat_le`, `toNat_inj` | `lt_iff_toInt_lt`, `le_iff_toInt_le`, `toInt_inj` (no side condition); the `toNat` forms become derived lemmas with `0 ≤ toInt` hypotheses, which the stored invariant supplies | 203 (29), 25 (11), 33 (9) |
| `toNat_ofNat (h : v < 2 ^ 31)` and its `_uint64` (`< 2 ^ 63`), `_nat` variants | `toInt_ofInt (h : Fits v)`: one law, exact at each instance's own bound | 13 (5), 3 (3), 3 (3) |
| `toNat_lt_of_toNat_ofNat_ne` | a corollary of `fits_toInt`: an `ofNat v` that is not exact has `v ≥ limit > toInt x` | 7 (2) |
| `toUSize_eq` | `toUSize_eq (h : 0 ≤ toInt x)`, an extra hypothesis supplied by the invariant | 18 (8) |
| `ofNat`, `ofNatUSize`, `toNat_ofNatUSize` with `_uint32`, `_uint64(_of_le)`, `_nat` | `ofInt`, `ofUSize`, `toInt_ofUSize (h : Fits u.toNat)` | `ofNat` 25 (5), `ofNatUSize` 35 (10), `toNat_ofNatUSize*` 5 + 9 + 2 + 9 |
| `toNat_uget` (reading a store gives the entry of the storage that wraps it) | `toInt_uget`, stated through `toInt`; `wrap` takes the nonnegativity invariant | 10 (3) |
| `decLt`, `decLe`, `decEq`, `Store`, `size`, `uget`, `push`, `emptyWithCapacity`, `size_push`, `size_ofUFn`, `uget_ofUFn`, `uget_push`, `toNat_toUSize` | stay (the store fields move to `ArrayType`, or stay as they are) | `size_push` 47 (9), `uget_push` 11 (4), `uget_ofUFn` 6 (3), `toNat_toUSize` 30 (21), `size_ofUFn` 8 (1) |

**Size of the site set** (tracked files of NumLeanSparse at `b8d7e58`: 139 files, 1719 declarations): **137 declarations in 44 files mention `IndexInteger`** (128 as a binder `[IndexInteger ι]`, 17 through a qualified name, some both); the class appears at 244 binder sites in 58 files and 36 qualified sites in 10 files. `ofNat` occurs 25 times (5 files), `ofNatUSize` 35 (10 files), `toUSize` 759 (47 files, mostly `USize`), `UInt32` 104 (24 files) and `UInt64` 221 (35 files), `Nat.toUInt32`/`toUInt64` 67 (11 files). The 261 uses of the three comparison laws and the 30 of `toNat_toUSize` are the bulk of the proof changes, and they are mechanical re-targetings (`toNat` to `toInt`); the 25 `ofNat` sites and 35 `ofNatUSize` sites are the construction code.

**The unsigned instances.** In option (c) below they remain: `UInt32`, `UInt64` and `Nat` are instances of `IndexIntOps` with `Fits` the unsigned range and `toInt x := x.toNat`; no NumLeanSparse kernel changes at the first step. The `Storage` constructors `u32`, `u64` are replaced by `i32`, `i64` only in a second step.

**Compatibility with the foreign layout.** The layouts NumLeanSparse is written against are SuiteSparse's CSparse `cs` matrices, whose index type is *signed*: `cs_di` uses `int32_t` and `cs_dl` uses `int64_t` for the pointers `p` and the indices `i`. Sources, all in NumLeanSparse at `b8d7e58`: `NumLeanSparse/Internal/Compressed/Raw.lean` lines 11 to 12 ("the pointers (`int32_t` in `cs_di`, `int64_t` in `cs_dl`), the indices (the same) and the values (`double`)"); `NumLeanSparseTests/CompressedRawRun.lean` lines 9 to 10 (the C struct with the field layout of CSparse's `cs`: `nzmax, m, n, p, i, x, nz` with `int32_t` words for `cs_di` and `int64_t` for `cs_dl`; `nz = -1` for compressed columns, a signed sentinel); the C baselines `NumLeanSparseBench/c/spmv.c` lines 33 to 34 and 70 to 71 (`int64_t *PTR64, *IDX64`, `int32_t *PTR32, *IDX32`; `DEFINE_KERNELS(i32, int32_t)`, `DEFINE_KERNELS(i64, int64_t)`); `NumLeanSparse/IndexArray.lean` line 13 ("the `int32_t` and `int64_t` layouts of SuiteSparse"). No SuiteSparse is linked in the repository, so the signedness is read from the declarations and tests of NumLeanSparse and not from `cs.h`. A `Buffer Int32` is that layout by type; with `Buffer UInt32` it is that layout only below `2 ^ 31`, which is why `toBuffer32`/`toBuffer64` and the foreign accessors of `Raw.lean` carry the bounds `Bounded (2 ^ 31)`/`(2 ^ 63)`.

### 5.6 Options and recommendation

* **(a) Keep as is.** `IndexInteger` stays unsigned and NumLean keeps its two copies. Zero churn in NumLeanSparse; the 56 per-width declarations stay, `IdxBounds` keeps its table, a stored index meets index arithmetic only through `toNat`/`Int.ofNat` casts, and the 2 bounds hypotheses of the foreign-buffer accessors stay.
* **(b) Signed only.** `IndexInteger` re-based on `Int32`, `Int64`, `Int`; the unsigned instances and the `u32`/`u64`/`nat` storages go. Cleanest end state; the whole of 5.5 at once (137 declarations, about 290 class sites and the comparison laws), and the `Nat` storage's exact arithmetic is replaced by `Int`.
* **(c) Signed and unsigned, in two steps.** Step 1: add `IndexIntOps`/`LawfulIndexIntOps` to NumLean with the six instances, make `IdxOf`, the raw `UntypedIndex` instances and `IdxBounds` generic (56 to 25 declarations), and re-base `IndexInteger` on it keeping the three unsigned storages: NumLeanSparse changes only where it names `toNat`/`ofNat` fields (the table of 5.5, mechanical), no kernel or storage changes. Step 2, only if the IR test of 5.4 passes at `Int32`/`Int64`: add the signed storages `i32`, `i64`, drop `Bounded (2 ^ 31)` from the foreign accessors, retire `UInt32`/`UInt64`.

**Recommendation: (c).** The merge of NumLean's per-width copies (56 declarations to 25, the `@[csimp]` bodies and the tactic table) is a gain that does not depend on NumLeanSparse at all, so step 1 can be done before the merge; step 2 is optional and gated by a compiled-code check, so no storage is changed on faith. It needs one decision from Tomáš that this note cannot take: whether `IndexIntOps` is a NumLean tier-1 class next to `Idx`/`IdxMachine` (my proposal: `Index/IndexInt.lean`) or stays in NumLeanSparse until the merge. (b) is the right end state if the unsigned storages are never wanted; (a) is the right choice if the replacement of `R^[n]` is not done, because the per-width copies then stay small and nothing downstream asks for the class.


## 6. Recommendation

**Replace partly, and take the flip of `R^[n]` last.** Both spellings work today: `R^[n]` is `Tensor R (Fin n)`, and
`R^[Idx 0 n]` is accepted by the same notation with the generic API (section 2). The question is only whether the
default meaning of `R^[n]` flips. The phases below are ordered so that the first four are no-regret with both
spellings kept (they fix the `Idx` run-time path, merge the per-width copies and add the missing `Idx` API), and the
flip is the last step, taken on their numbers. If the gates of the flip fail, "keep both" is the end state and nothing
is lost.

### 6.1 The evidence in one table

| section | number | what it says for the decision |
|---|---|---|
| 1 | 1480 of 5366 declarations mention `Fin`: G 165, M 131, R 866, X 318; R at `Fin` tensors 170, R at `FinHTuple`/`Layout`/`SmallTensor` only 696 (425 `SmallTensor`, 265 of them generated) | the generic API (G) holds at `Idx 0 n`; most of R is shape machinery that `R^[n]` does not mention |
| 2 | statements: the same text at `Idx 0 n`; 6 lemmas missing (2.9); `Fin` numerals, `![…]`, `Fin.sum_univ_succ` have no `Idx` twin; no bridge lemma needed an `Idx` version | the cost is in what leaves the index type, not in the statements |
| 3 | 28 simp lemmas to restate (24 of them kernel entry formulas, 4 elsewhere); 43 declarations simpler, 29 reshapes unchanged; 157 boundary theorems, 8 with the cast in the statement; 28 lemmas and 225 lines already paid in Phases 1 and 2 | the normal form is cheap where the kernels are not touched |
| 4 | 8648 sites, 4656 of them `R^[n]` types (text unchanged), 846 `Fin` binders, 1886 written-out `Tensor X (Fin n)`; about 800 raw `Nat` tensor reads; 581 flat accesses; 0 uses of `UntypedIndex` | a flip costs binders and written-out types, not `R^[n]` itself |
| 5 | 56 per-width declarations in 5 files become 25; NumLeanSparse: 137 declarations in 44 files on `IndexInteger` | the signed class is a gain independent of the flip |
| run-time | `Idx` read: 2 `Int64.toInt`, 3 `Int.toNat`; 4.2× (1D) and 2.1× (2D) for `Idx` over `Int`; 15 to 53 times C in 2D for every style | the flip must not go ahead before the `Idx` offset path is fixed |

Two counts of this note's own, made for this section (lexical, in `NumLean/` without `NumLean/Mathlib/`, comment-looking
lines dropped): `R^[…]` is written on 79 lines in 28 files (many in docstrings; `Tensor/Notation.lean` 14,
`Algorithms/LogSumExp.lean` 10), and `Tensor X (Fin …)` is written out on 465 lines in 41 files (`Interface/` 315,
`Tensor/` 105, `Rounding/` 52). In `Tests/`: 1026 lines and 273 lines. **The kernel layer does not use the `R^[n]`
notation.** It writes `Tensor K (Fin n)`, so redefining the notation leaves its statements as they are, and the 79
lines are the places where the meaning of a statement would change.

### 6.2 The layers

| layer | verdict | why |
|---|---|---|
| user-facing `R^[n]` and loops (`Tensor/Notation`, `Algorithms/`, `Loop/`, the tests) | **replace**, behind the gates of 6.4 | `x[i + 1]`, `x[n - 1 - i]`, `for_all (i : Idx 0 n)` with no `castSucc`/`Fin.last`; 43 declarations simpler (3.2); statements keep their text (2.2) |
| generic-in-`I` code: 165 (G) declarations, the generic tensor API, the bridge lemmas | **no change** | they hold at `Idx 0 n` as they are (2.5: no bridge lemma needed an `Idx` version) |
| `Fin` flat positions, `Vector` specifications, `Fin.foldl` order specifications, `FinHTuple` layouts, the kernel classes | **keep** | `Interface/Spec/` has 43 theorems and 23 definitions that never meet an `Int` index; the kernel laws mention no index (3.3); 696 (R) declarations never mention a `Fin` tensor (1.4); the `Fin.foldl` order is what the rounding bounds are about |
| `SmallTensor` | **keep** | 425 (R) declarations, 265 generated; its shapes are `h(m, n)`; its 70 simp lemmas read it at `FinHTuple` (3.1) |
| Mathlib bridge | **keep `Fin` on Mathlib's side** | `EuclideanSpace ℝ (Fin N)` is a flat position, `Matrix (Fin m) (Fin n)` is Mathlib's own; 28 of 41 bridge declarations are generic, the 13 (R) go from `FinHTuple` shapes to `Matrix` and do not change; reindexing along `Idx.equivFin` for Mathlib results stated at `Fin` (2.4) |

**What partial buys over total.** A total replacement would also move the kernel layer and the host strides: the 131 (M) and
the 170 (R) at `Fin` tensors, 301 declarations, and all 28 simp lemmas of 3.1. The partial replacement leaves the 116 (R) and
12 (M) of `Interface/` as they are (flat positions) and the 24 kernel entry formulas of 3.1. What remains is an upper bound of
**173 declarations**: 119 (M) outside `Interface/` and 54 (R) at `Fin` tensors outside it (`Tensor` 42, `Rounding` 8,
`Algorithms` 3, `Index` 1), and **4 simp lemmas** (`head_eq_getElem`, `last_eq_getElem`, `atLayout_id_ofFin`, `getElem_gather`).
It is an upper bound because a declaration at a `Fin` tensor is restated only if the algorithm it is about moves to `Idx`.

### 6.3 The phases of a replacement plan

Order: R1, R2, R3, R4, then the gate, R5, R6; R7 runs beside R3 and R4 once R1 is done. Sizes use the counts of
sections 1, 3, 4 and 5; the unit price of 3.4 is 8 lines per restated or new lemma.

**R1. The signed integer class `IndexIntOps`** (section 5, step 1 of option (c)).
* Scope: `Index/IndexInt.lean` (a tier-1 file) with `IndexIntOps`, `LawfulIndexIntOps` and the instances `Int32`, `Int64`, `Int`;
  `IdxOf`, the raw `UntypedIndex` instances, `idx_bounds` and the `Tensor/BasicLemmas.lean` conversions generic over it. The field
  `toUSize` replaces the `@[csimp]` bodies of Phase 3. `rev64`/`rev32` become one `IdxOf.rev` with an `@[inline]` body (finding (ii)).
* Exit criterion: `lake build NumLeanAll Tests`; the existing tests (`Tests/Index/RawIndex.lean`, `Tests/Loop/IdxForAll.lean`,
  `Tests/IR/IdxIR.lean`) unchanged and passing; the IR of the raw reads unchanged (`Int64.toInt` absent at `Fin`); no new warnings.
* Size: 56 declarations in 5 files become 25 (`IdxMachine` 16 to 8, `IdxMachineLemmas` 22 to 11, `Instances/Idx` 2 to 1,
  `UntypedIndex` 8 to 1, `BasicLemmas` 8 to 4) and the 20 lemma names of `IdxBounds`; about 4 steps.
* Prerequisites: none. Decision for Tomáš: the class is a NumLean tier-1 class (5.6). It changes `IdxOf` and the names of the
  per-width lemmas, so it is an API change of Phase 2 declarations (rule 1 does not cover it).

**R2. The run-time offset path of `Idx`** (findings (i), (iii)).
* Scope: the offset `Tensor.offset` and `Idx.instIndexType.toFin` computed on `USize` or the machine integer (no `Int`); a
  `@[csimp]` replacement of the instance as in Phase 3 s2, or a `Layout` offset on `USize` shared with `Fin` tensors; a new
  style (5) of `Benchmarks/IdxStencilBenchmark.lean`: `Idx 0 n` tensors read at `Idx`.
* Exit criterion: `Tests/IR/IdxIR.lean` section (c) asserts the absence of `Int64.toInt`, `Int.toNat`, `Int.sub` and `Int.ofNat` in a read of
  `Float64^[Idx 0 m, Idx 0 n]`; style (5) within 1.10 of the `Fin` style (1) in 1D and 2D (rule 8), gated run.
* Size: one instance, a run-time body, 2 to 4 lemmas, one IR test, one benchmark style; Phase 3 s2 (+66 lines in one file) is the reference.
* Prerequisites: R1 for the machine-width part (`toUSize`). Decision for Tomáš if the `USize` offset needs a bound on the number
  of entries that the logic does not have (a law of `ArrayType`, 6.5 item 3).

**R3. The loop and sum API at `Idx`** (2.9, 2.10 item 1).
* Scope: `Fold.sum_entries_rcoInt_eq_sum_idx` (the missing `Std.Rco Int` sum lemma), `Fold.finViewInt`, `Fold.fold_rcoInt_eq_sum_idx`,
  `Fold.fold_hom`, a range loop that hands out `Idx lo hi`, and `Idx.sum_univ_succ`/`castSucc`; in `Loop/RangeLemmas.lean`, `Loop/FoldLemmas.lean`,
  `Index/IdxLemmas.lean`.
* Exit criterion: the trial file builds with the private helper `sum_entries_rco_eq_sum_idx` deleted and `toReal_sumExp` proved in
  at most as many lines as the `Fin` proof (11); the `Fin.foldl` order specifications of 1.4 item 7 restated on the new loop for
  one kernel (`Tensor.maxEntry_eq_foldl`) as the template.
* Size: 7 declarations; at 8 lines per lemma about 60 lines, plus the `Fold` instance. Prerequisites: none.

**R4. The `Fin` bridge at `Idx`** (2.4, 2.10 item 2).
* Scope: numerals `OfNat (Idx 0 n) k` for `k < n`, a literal syntax that replaces `![…]`, and a simp set (`Idx.sum_eq_sum_fin`, `Fin.toIdx`,
  `Idx.equivFin`) that makes a Mathlib result stated at `Fin` one `simp` call away.
* Exit criterion: the 2 × 2 example of 2.3 proved without `erw` and without a raw `Int` index; `Matrix.det_fin_two` used at a
  `Idx 0 2` matrix through the simp set.
* Size: 4 to 6 declarations and one notation. Prerequisites: none. Decision for Tomáš: Phase 1 decided that `Idx` has no `OfNat`; this reverses it.

**Gate before the flip.** All of: R2's style (5) in rule 8; the trial of section 2 re-run with the R3 and R4 API and no private helper; the
count of 6.2 (173 declarations, 4 simp lemmas) re-run on the master of that day. If one fails, stop at "keep both".

**R5. The flip.**
* Scope: the meaning of `R^[n]` and `R^[m, n]` in `Tensor/Internal/Notation/Elab.lean`; the 79 lines of `NumLean/` that write the notation (28 files) respelled
  where the statement must stay at `Fin`; the (M) and (R) declarations at `Fin` tensors outside `Interface/` restated at `Idx 0 n`;
  `Algorithms/` and `Rounding/` ported (`sumExp`, `linearInterp` without `castSucc`); the tests (1026 lines in 48 files). This is the
  change of the meaning of existing public statements, so it needs its own approval; the rule "no existing statement changes" of this plan ends here.
* Exit criterion: `lake build NumLeanAll Tests`; the benchmark of Phase 3 in rule 8 with `R^[n]` as the default; the diff shows every
  changed statement and the note lists them.
* Size: at most 173 declarations and 4 simp lemmas (6.2), 79 notation lines, 1026 test lines. Prerequisites: R1 to R4 and the gate.

**R6. The downstream migration** (section 4), after a bump of NumLean in each repository, which five of them need whatever is decided (they pin
`68922ed0`, with `STensor`). Order, by cost and by dependency:
1. **NumLeanSparse** (on the plan's base): 361 written-out `Tensor X (Fin nnz)` and 556 flat accesses are flat positions and stay; the work is R7.
2. **NumLeanOpenCL**: 674 `R^[n]`, 248 written-out types, 45 `FinHTuple`, 12 `Fin` binders; the text of `R^[n]` is unchanged; it follows the (R) layer, which stays.
3. **SciLeanAMR**: 151 written-out `Tensor R (Fin n)` and `USize` helpers, no `R^[n]`: nothing to change.
4. **SciLeanFMM**: first the `STensor` to `SmallTensor` rename, which is needed with or without the plan; then the 1126 flat `Fin (p * p)` and 529 `SmallTensor` sites stay; its 181 `Fin` binders and 232 `Fin` reads were not sampled one by one and are the part to check.
5. **SciLean**: 3084 `R^[n]` and 2275 generic sites keep their text; 340 `Tensor.ofFn fun i : Fin n` and 126 `∑ i : Fin n` binders become `Idx 0 n`, the specifications of `FiniteDifferences` and `Quadrature` are restated; most of the sites are in `SciLeanTests/`.
6. **SciLeanFEM** (it depends on SciLean): 474 `R^[n]` sites keep their text; 141 `Tensor.ofFn` and 34 `∑` binders; `Fin`-typed reads of Mathlib objects stay.
* Exit criterion of each step: the repository builds against the new NumLean with no edit of `UntypedIndex` uses (there are none, 4.3).
* Size: about 640 binder sites in SciLean (466) and SciLeanFEM (175), plus the 181 of SciLeanFMM to check; no change to the 4656 `R^[n]` types.

**R7. The NumLeanSparse merge** (section 5, step 2 of option (c)).
* Scope: `IndexInteger` re-based on `IndexIntOps`; the `toNat`/`ofNat` fields retargeted (261 uses of the three comparison laws, 30 of `toNat_toUSize`, 25 `ofNat`, 35 `ofNatUSize`); the signed storages `i32`, `i64`, and `Bounded (2 ^ 31)` dropped from the foreign accessors, only if the IR test at `Int32`/`Int64` passes (`NumLeanSparseTests/IndexArrayIR.lean`: no box, no closure, no `Nat` arithmetic).
* Exit criterion: NumLeanSparse builds, its IR tests are unchanged in their assertions, and its benchmark is within its budget.
* Size: 137 declarations in 44 files mention the class; 244 binder sites in 58 files. Prerequisites: R1.

### 6.4 What decides the flip, and what does not

The flip is not required by anything measured. The measured gains of an `Idx 0 n` default are small and local: 43 declarations simpler and the
loops without `castSucc`; index arithmetic already works at `R^[Idx lo hi]`. What a flip costs is concrete: the numerals and literals of `Fin`, the
induction principles (`Fin.sum_univ_succ`, `fin_cases`) that R3 and R4 would have to rebuild, 173 declarations, and a run-time path that today is
4.2 times slower. It is worth doing if the owner wants one integer index type for vectors and for index arithmetic across the library and the
six repositories; it is not worth doing for the statements, which are the same text. That is why the recommendation orders the phases so that the
first four stand without it.

### 6.5 Decisions that only Tomáš can take

1. Flip the default of `R^[n]` after R4 (R5, R6), or stay at "keep both".
2. Whether `IndexIntOps` is a NumLean tier-1 class before the NumLeanSparse merge (5.6); recommended: yes, in `Index/IndexInt.lean`.
3. Whether the `USize` offset of R2 may add a law to `ArrayType` (the entry count fits a `USize`); recommended: only if the `size_data` invariant of `Tensor` does not already give it.
4. Whether `Idx 0 n` gets `OfNat` (R4), reversing the Phase 1 decision.
5. Reverse access as views (finding (ii)): a signed stride in `FinHTupleMap` and `GetElem` on views would touch the 65 declarations of `Layout`/`FinHTupleMap` and the 83 strided host implementations of 1.4. It is not a prerequisite of anything above; `x[n.toInt64 - 1 - i]` and `x[i.rev]` exist. Recommended: do not do it in this plan.

## Run-time findings from Phase 3

The four findings of the Phase 3 record ("Findings carried into Phase 4", s2, s6, s7 of `ai/notes/int_index_plan.md`). Pointers: the IR tests
`Tests/IR/IdxIR.lean` (section (c) `Idx` reads, (f) `Reverse`, (g) slice then read), the benchmark `Benchmarks/IdxStencilBenchmark.lean` with
`Benchmarks/CBaseline/idx_stencil.{c,budget}`, and the record of the gated run `perf/kernels/idx_stencil.jsonl` (8 rounds, all gated,
every kernel within its budget; ns per output point, median). Ratios below are computed from the tables of the Phase 3 record.

| | finding | numbers | fix | API change? | bears on `R^[n] := Tensor R (Idx 0 n)` |
|---|---|---|---|---|---|
| (i) | `Int` offset of `Idx` tensors | 2 `Int64.toInt`, 3 `Int.toNat` (and `Int.sub` ×3, `Int.ofNat`) per read; `Idx` over `Int`: 7.05 to 7.46 ns against 1.63 to 1.77 (1D, 4.2×), 22.7 to 23.6 against 10.7 to 11.4 (2D, 2.1×) | run-time offset path for `Idx` | not if done by a proved `@[csimp]` body; yes if it needs a second instance or a field of `Idx` | **inherited in full** unless fixed first |
| (ii) | reverse access | `x[:-1:]&[i]` not expressible; 340 to 384 ns per access (slice rebuilt), 1456 ns (copy, n = 1024), against 1.0 to 3.0 ns; `rev64` 3.4 to 3.6 ns against 1.3 (`n.toInt64 - 1 - i`) and 1.8 to 1.9 (`x[i.rev]`) | `@[inline]` `rev` for the `rev64` part; signed stride and `GetElem` on views for the slice | `rev64`: no; views: yes (`FinHTupleMap`, `View`) | independent of the index type |
| (iii) | `Nat` row-major offset | 4 `lean_nat_mul`, 7 `lean_nat_add`, 6 `lean_uint64_to_nat` per 2D point; ratio to C 2.5 to 17 (1D), 15 to 53 (2D) | `USize` offset for products of `Fin`/machine indices | adds a bound on the entry count (a law of `ArrayType`) unless `size_data` gives it | independent, but R2 shares one fix with (i) |
| (iv) | `Int64` literals | 2 `lean_uint64_once` cells per 1D iteration (`i + 1`, `i + 2`) | constants as `u64` (no NumLean-side fix is known) | no | independent; form 2's machine branch has them |

**(i) The `Int` offset of `Idx`-indexed tensors.** Cause: `Idx.instIndexType` has the size `(hi - lo).toNat` and the offset
`toFin i = (i.val - lo).toNat`, so a read at `Idx64` computes in `Int`, and a raw `Int64` index goes through `i.toInt`; `Tests/IR/IdxIR.lean`
(`readIdx64OnIdx`) pins 2 `Int64.toInt` and 3 `Int.toNat`, against the `Fin` read (`readFinRef`) with one `Nat.mul`, one `Nat.add` and no `Int` call. Numbers: style (4)
is 4.2 to 4.3 times the others in 1D and 2.1 times in 2D. Style (4) mixes two causes, the `Int` loop copy of the specification-level form
(`Int.add`, `Int.toNat` per step) and this offset path; the benchmark does not separate them, so the part due to the offset
alone is not measured (R2 adds the style that does). Fix: compute `i - lo` on a machine integer, as the offset on `USize`, and reuse it for `Layout`
offsets (finding (iii)). It is an API change only if it needs a second `IndexType` instance or a field of `Idx`; the `@[csimp]` instance replacement of Phase 3 s2 is not.
**Bearing:** a replaced `R^[n] := Tensor R (Idx 0 n)` makes every vector read an `Idx` read, so it inherits (i) unless the offset path is fixed first; this is
why R2 precedes the flip and is part of its gate.

**(ii) Reverse access.** `x[:-1:]&[i]` is not expressible: the slice syntax has no step, a `FinHTupleMap` has no negative stride (offset and strides are `Nat`), and `View`
has no `GetElem`. The nearest forms allocate: a slice rebuilt per access costs 340 to 384 ns (`v.data[v.index i]`, a `Layout` and a `View` per access) and its copy 1456 ns at n = 1024 (about 1.4 ns per copied entry),
against 1.0 to 1.2 ns for `x[n.toInt64 - 1 - i]` and 2.2 to 3.0 ns for `x[i.rev]` in the same loop. `x[i.rev64]` computes `lo + hi - 1` in `Int` per call
(`Int.add`, `Int.sub`, `Int64.ofInt`; the compiler does not inline `IdxOf.rev64`): 3.44 to 3.63 ns per point in the copy benchmark, 2.6 times
`x[n.toInt64 - 1 - i]` and 1.9 times `x[i.rev]`. Fixes: an `@[inline]` `rev` with the bounds as machine constants (not an API change; done in R1 with the class); for slices, a signed
stride in `FinHTupleMap` and `GetElem` on views (an API change touching the 65 `Layout`/`FinHTupleMap` declarations and the 83 strided host implementations of 1.4). **Bearing:**
none on the index type of `R^[n]`: at `Idx 0 n` the readable spellings are `x[i.rev]` and `x[n - 1 - i]`, and the slice form is missing at `Fin` as well.

**(iii) The `Nat` row-major offset of `Tensor.get`.** Cause: the offset `(toFin i).1 * nX` of `Tensor.offset` and the row-major `toFin` are `Nat` arithmetic; in 2D the loop body has 4 `lean_nat_mul`, 7 `lean_nat_add` and 6 `lean_uint64_to_nat` per output point (the
stride `n + 2` is recomputed in the loop body). It is the same in the three styles that agree, which is why they agree: the gaps to C are 2.5 to 17 in 1D (falling with the size, C is vectorised) and
**14.6 to 53.3 in 2D**. Fix: an offset on `USize` for products of `Fin` and machine indices; it closes part of the gap, not all (C is vectorised and the Lean loops are scalar). It is an API change only if the `USize` offset needs
a hypothesis the logic does not have, namely that the entry count fits a `USize`; `Tensor` has the invariant `size_data` and a `ByteArray` fits a `USize`, which may give it for the packed storages but not for a general `ArrayType`. **Bearing:** independent of the
index type; the `Fin` styles pay it as much as `Idx`. It matters for the flip because (i) and (iii) are one fix, an `Idx` offset written once on `USize` (R2).

**(iv) `Int64` literals as `lean_uint64_once` cells.** The constants `1` and `2` of `i + 1`, `i + 2` on `Int64` are `Int64.ofNat` closed terms: the generated C tests an initialisation flag
(`lean_uint64_once`) twice per iteration of the 1D loop, next to `lean_int64_dec_lt`, four `lean_uint64_to_nat` and three `memcpy` reads. The cost is small (a predictable branch) and was not measured separately. The literal comes from core's `OfNat Int64`
and the closed-term extraction of the compiler, so no fix in NumLean is known; I tested none. **Bearing:** independent of the replacement; form 2's machine branch over `Idx 0 n` has it, as the raw `Int64` loops do.

## Appendix: method and lists

### A.1 How to reproduce

Save the source of A.2 as `/tmp/IdxInventory.lean` (and A.3 as `/tmp/idxinv/Show.lean`). From the worktree, with `NumLeanAll` built (the import dominates the run time, about 3 to 5 minutes):

```
lake env lean /tmp/IdxInventory.lean     # prints the table of 1.2 and writes /tmp/idxinv/inventory.tsv
```

The TSV has one line per in-scope declaration: area, module, class, kind, name, features. The lists of A.5 are that file grouped by module. A second run gives the same counts; the script has no randomness and does not depend on the order of `env.constants` (it counts, and sorts the output lines).

### A.2 The scan script (`/tmp/IdxInventory.lean`, not part of the repository)

```lean
import NumLeanAll
open Lean Meta

/-! Inventory of the declarations of `NumLean` that mention `Fin` as a tensor index.
Run: `lake env lean /tmp/IdxInventory.lean` from the repository root. Prints the table and writes
`/tmp/idxinv/inventory.tsv` (area, module, class, kind, name, features). -/

def userName (n : Name) : Name := (privateToUserName? n).getD n

/-- Auto-generated or internal names, which are not declarations anyone wrote. -/
def skipped (env : Environment) (nm : Name) : Bool :=
  let u := userName nm
  let bad := ["rec", "recOn", "casesOn", "below", "brecOn", "binductionOn", "ibelow", "noConfusion",
    "noConfusionType", "injEq", "inj", "sizeOf_spec", "induct", "fun_cases", "eq_def", "ctorIdx",
    "ctorElim", "ctorElimType", "congr_simp"]
  u.isInternalDetail || isAuxRecursor env nm || isNoConfusion env nm || env.isProjectionFn nm ||
    u.components.any fun c => match c with
      | .str _ s => bad.contains s || s.startsWith "_" || s.startsWith "match_" ||
          s.startsWith "eq_" || s.startsWith "proof_"
      | _ => false

/-- The constants a term mentions, not looking inside proofs: a subterm headed by a theorem is a proof
(`Fin.isLt`, `get_elem_tactic` output, `_proof_n`) and says nothing about what the declaration uses. -/
partial def usedConsts (env : Environment) (e : Expr) :
    StateM (Std.HashSet Expr × Std.HashSet Name) Unit := do
  if (← get).1.contains e then return
  modify fun (v, c) => (v.insert e, c)
  let isThm (c : Name) : Bool := match env.find? c with | some (.thmInfo _) => true | _ => false
  match e with
  | .const c _ => unless isThm c do modify fun (v, cs) => (v, cs.insert c)
  | .app .. =>
    if let .const c _ := e.getAppFn then
      if isThm c then return
    usedConsts env e.getAppFn
    for a in e.getAppArgs do usedConsts env a
  | .lam _ t b _ | .forallE _ t b _ => usedConsts env t; usedConsts env b
  | .letE _ t v b _ => usedConsts env t; usedConsts env v; usedConsts env b
  | .mdata _ b | .proj _ _ b => usedConsts env b
  | _ => pure ()

/-- Like `usedConsts`, but a subterm is skipped when it is a proof (`Meta.isProof`), so that the
proof terms inside a value or a statement (`by simp`, `get_elem_tactic`) are not read. -/
partial def usedConstsM (e : Expr) : StateRefT (Std.HashSet Name) MetaM Unit := do
  let env ← getEnv
  let isThm (c : Name) : Bool := match env.find? c with | some (.thmInfo _) => true | _ => false
  match e with
  | .const c _ => unless isThm c do modify (·.insert c)
  | .app .. | .lam .. | .proj .. =>
    let isPrf ← try Meta.isProof e catch _ => pure false
    if isPrf then return
    match e with
    | .app .. =>
      usedConstsM e.getAppFn
      for a in e.getAppArgs do usedConstsM a
    | .lam n t b bi => do
      usedConstsM t
      withLocalDecl n bi t fun x => usedConstsM (b.instantiate1 x)
    | .proj _ _ b => usedConstsM b
    | _ => pure ()
  | .forallE n t b bi =>
    usedConstsM t
    withLocalDecl n bi t fun x => usedConstsM (b.instantiate1 x)
  | .letE n t v b _ =>
    usedConstsM t; usedConstsM v
    withLetDecl n t v fun x => usedConstsM (b.instantiate1 x)
  | .mdata _ b => usedConstsM b
  | _ => pure ()

def usedOfM (es : List Expr) : MetaM (Array Name) := do
  let ((), cs) ← (es.forM usedConstsM).run {}
  return cs.toArray

def usedOf (env : Environment) (es : List Expr) : Array Name :=
  let (_, (_, cs)) := (es.forM (usedConsts env)).run ({}, {})
  cs.toArray

def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
def hasPre (us : Array Name) (ps : List Name) : Bool := us.any fun u => ps.any (·.isPrefixOf u)
def hasAny (us : Array Name) (ns : List Name) : Bool := us.any (ns.contains ·)

/-- The index type `a` is built from a bound variable: `I`, `I × J`, `I ⊕ J`. -/
partial def isGenericIndex (a : Expr) : Bool :=
  a.getAppFn.isBVar || a.getAppFn.isFVar ||
    ((a.isAppOfArity ``Prod 2 || a.isAppOfArity ``Sum 2) &&
      (isGenericIndex a.appFn!.appArg! || isGenericIndex a.appArg!))

def indexClasses : List Name := [`NumLean.IndexType, `NumLean.TensorIndexType,
  `NumLean.TensorIndexTypeOfRank, `NumLean.UntypedIndex, `NumLean.TensorIndexType.RowMajor]

/-- All subterms `c ..` of `e` whose head is the constant `c`. -/
partial def appsOf (c : Name) (e : Expr) : Array Expr :=
  let here := if e.isApp && e.getAppFn.isConstOf c then #[e] else #[]
  match e with
  | .app f a => here ++ appsOf c f ++ appsOf c a
  | .lam _ t b _ | .forallE _ t b _ => appsOf c t ++ appsOf c b
  | .letE _ t v b _ => appsOf c t ++ appsOf c v ++ appsOf c b
  | .mdata _ b | .proj _ _ b => appsOf c b
  | _ => here

/-- `(poly, flat)`: `poly` says that the type binds `IndexType I n`, `TensorIndexType I ..` or
`UntypedIndex I ..` with `I` built from a bound variable and not containing `Fin` (the declaration is
polymorphic in the index type). `flat` says that every `Fin k` used as a tensor index in the type
(`IndexType.instFin k`) has `k` the size `n` of such a bound `I`, or a product `n * m`: a flat position,
which stays `Fin` at an `Idx` index type. -/
def polyFlat (ty : Expr) : MetaM (Bool × Bool) := do
  try
    forallTelescope ty fun xs body => do
      let mut ns : Array Expr := #[]
      for x in xs do
        let t ← instantiateMVars (← inferType x)
        match t.getAppFn with
        | .const c _ =>
          if indexClasses.contains c then
            match t.getAppArgs[0]?, t.getAppArgs[1]? with
            | some a, some n =>
              if isGenericIndex a && !(a.find? (·.isConstOf `Fin)).isSome then ns := ns.push n
            | _, _ => pure ()
        | _ => pure ()
      -- an index class as the result type (`IndexType.mk`, an instance)
      let bodyPoly := match body.getAppFn with
        | .const c _ => indexClasses.contains c &&
            match body.getAppArgs[0]? with
            | some a => isGenericIndex a && !(a.find? (·.isConstOf `Fin)).isSome
            | none => false
        | _ => false
      if bodyPoly then ns := ns.push (body.getAppArgs[1]!)
      let poly := !ns.isEmpty
      let mut tys : Array Expr := #[body]
      for x in xs do tys := tys.push (← instantiateMVars (← inferType x))
      let uses := tys.flatMap (appsOf `NumLean.IndexType.instFin)
      let isFlat (k : Expr) : Bool :=
        ns.contains k || (k.isAppOf ``HMul.hMul && ns.contains k.getAppArgs[4]!)
      let flat := uses.all fun u => match u.getAppArgs[0]? with | some k => isFlat k | none => false
      return (poly, flat)
  catch _ => return (false, false)

/-- The declaration is an instance (or the structure) of an index class at an index type that
contains `Fin`: `IndexType (Fin n) n`, `UntypedIndex (Fin n) Nat ..`, `RowMajor (Fin n × Fin m)`. -/
def isFinIndexInstance (ty : Expr) : Bool :=
  let b := ty.getForallBody
  match b.getAppFn with
  | .const c _ =>
    indexClasses.contains c &&
      match b.getAppArgs[0]? with
      | some a => (a.find? (·.isConstOf `Fin)).isSome
      | none => false
  | _ => false

def areaOf (m : Name) : String :=
  let s := m.toString
  let comps := m.components.map (·.toString)
  let c1 := comps.getD 1 ""
  let c2 := comps.getD 2 ""
  let c3 := comps.getD 3 ""
  let bridgeT := ["Equiv", "ToRn", "Normed", "RealImag"].any fun p => c3.startsWith p
  if c1 == "Tensor" && c2 == "Algebra" && bridgeT then "Bridge"
  else if c1 == "SmallTensor" && c2.startsWith "Equiv" then "Bridge"
  else if c1 == "Algebra" && c2 == "Bridge" then "Bridge"
  else if c1 == "Tensor" || c1 == "SmallTensor" || c1 == "Index" || c1 == "Interface" || c1 == "Kernel"
      || c1 == "Loop" || c1 == "Storage" || c1 == "Rounding" || c1 == "Algorithms" then c1
  else if s.isEmpty then "?" else "Other"

def finFns : List String := ["foldl", "foldr", "foldlM", "foldrM"]
def finStruct : List String := ["succ", "castSucc", "last", "cons", "snoc", "clamp", "rev", "pred",
  "succAbove", "predAbove", "castAdd", "natAdd", "addNat", "cast", "castLE", "castLT", "add", "sub",
  "mul", "div", "mod", "ofNat", "ofNat'", "neg", "instAdd", "instSub", "instMul", "instNeg", "instOfNat",
  "instNatCast", "instIntCast", "instDiv", "instMod", "natCast", "intCast", "cases", "induction", "reverseInduction",
  "snocCases", "consCases", "init", "tail", "insertNth", "cycle", "rotate", "lastCases"]

#eval show MetaM Unit from do
  let env ← getEnv
  let mut out : Array String := #[]
  let mut total := 0
  let mut tab : Std.HashMap (String × String) Nat := {}
  let mut rf : Std.HashMap String Nat := {}     -- features among the (R) declarations
  let mut idxX := 0                              -- (X) declarations on the Idx side
  let mut sc : Std.HashMap String Nat := {}     -- SmallTensor per-size families
  for (nm, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? nm | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`NumLean).isPrefixOf m do continue
    if (`NumLean.Mathlib).isPrefixOf m then continue
    if skipped env nm then continue
    total := total + 1
    let ty := ci.type
    let exprs := ty :: match ci with | .defnInfo d => [d.value] | _ => []
    let us0 := usedOf env exprs
    -- cheap scan first (a superset), the robust scan (no proofs) only for the candidates
    unless us0.any (·.getRoot == `Fin) || hasAny us0 [`NumLean.IndexType.instFin, `NumLean.IndexType.toFin, `NumLean.IndexType.fromFin,
      `NumLean.IndexType.equivFin] || hasPre (us0.filter (· != `NumLean.Tensor.Layout.id))
        [`NumLean.FinHTuple, `NumLean.FinHTupleMap, `NumLean.Tensor.Layout] do continue
    let us ← usedOfM exprs
    -- scope: mentions Fin as an index, a flat position, or through a Fin-based structure
    let finRoot := us.any (·.getRoot == `Fin)
    let viaIdx := hasAny us [`NumLean.IndexType.instFin, `NumLean.IndexType.toFin,
      `NumLean.IndexType.fromFin, `NumLean.IndexType.equivFin]
    let viaHT := hasPre (us.filter (· != `NumLean.Tensor.Layout.id))
      [`NumLean.FinHTuple, `NumLean.FinHTupleMap, `NumLean.Tensor.Layout]
    unless finRoot || viaIdx || viaHT do continue
    let kind := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "thm" | .axiomInfo _ => "ax" | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quot" | .inductInfo _ => "ind" | .ctorInfo _ => "structure" | .recInfo _ => "rec"
    -- features
    let idxFin := hasAny us [`NumLean.IndexType.instFin] ||
      us.any (fun u => hasSub u.toString "TensorIndexType.instFin" || (u.toString.splitOn "NumLean.instUntypedIndexFin").length > 1) ||
      isFinIndexInstance ty
    -- the Idx side (Phase 1 to 3) and its bridges to `Fin`: not a use of `Fin` as the index
    let idxSide := hasSub (userName nm).toString "Idx" || hasPre us [`NumLean.Idx, `NumLean.IdxOf]
    -- tensor vocabulary: a tensor type or class (an inductive of a `*Tensor*`, `IndexType`, ... family,
    -- or a type-valued definition listed here), not a function in such a namespace
    let isInd (u : Name) : Bool := match env.find? u with | some (.inductInfo _) => true | _ => false
    let tensTypes : List Name := [`NumLean.Tensor, `NumLean.SmallTensor, `NumLean.SmallTensorOps,
      `NumLean.SmallTensor.Packed, `NumLean.Tensor.Layout, `NumLean.IndexType, `NumLean.UntypedIndex]
    -- a constant counts when it is such an inductive or a function in its namespace (`T2x2.get`)
    let isIndOrMember (u : Name) : Bool := isInd u || isInd u.getPrefix
    let tens := us.any fun u => tensTypes.contains u ||
      (u.getPrefix == `NumLean.Vector && hasSub u.getString! "tensor") || (isIndOrMember u && match u.components with
      | `NumLean :: c :: _ => hasSub c.toString "Tensor" ||
          ["IndexType", "UntypedIndex", "FinHTuple", "FinHTupleMap"].contains c.toString
      | _ => false)
    -- a stored container indexed by `Fin`: `Tensor.Ragged`, `Tensor.LookupMap`
    let tensC := hasAny us [`NumLean.Tensor] || hasPre us [`NumLean.Tensor.Ragged, `NumLean.Tensor.LookupMap]
    let rFold := us.any fun u => u.getRoot == `Fin && finFns.contains u.getString! ||
      hasPre #[u] [`NumLean.Fold.FinRangeView, `NumLean.Fold.RangeEquiv, `NumLean.Fold.RangeIso,
        `NumLean.Fold.RangeEmbedding]
    -- `Fin` numerals that are only the variable and parameter slots of a kernel expression
    -- (`KernelExpr.var 0`) are not index arithmetic
    let slots := us.any fun u => u.getPrefix.getPrefix == `NumLean && hasSub u.toString "KernelExpr" &&
      (u.getString! == "var" || u.getString! == "param")
    let rStruct := us.any fun u => u.getRoot == `Fin && (finStruct.contains u.getString!) &&
      !(slots && (u.getString! == "instOfNat" || u.getString! == "ofNat"))
    let rHT := hasPre (us.filter (· != `NumLean.Tensor.Layout.id))
      [`NumLean.FinHTuple, `NumLean.FinHTupleMap, `NumLean.Tensor.Layout,
      `NumLean.Tensor.View, `NumLean.Tensor.InjectiveView, `NumLean.Tensor.BijectiveView]
    let rSmall := us.any fun u => [`NumLean.SmallTensor, `NumLean.SmallTensorOps,
      `NumLean.SmallTensor.Packed].contains u || (isIndOrMember u && (`NumLean.SmallTensor).isPrefixOf u)
    let rVec := us.any fun u => [`Vector, `Array, `List, `ByteArray, `Subarray].contains u.getRoot ||
      hasPre #[u] [`NumLean.Vector, `NumLean.Array]
    let rBr := us.any fun u => [`EuclideanSpace, `PiLp, `WithLp, `Matrix].contains u.getRoot &&
      !hasSub u.toString "Matrix.vec"
    let (poly, flat) ← polyFlat ty
    let feats := String.intercalate "," <| [("poly", poly), ("idxFin", idxFin), ("tens", tens),
      ("fold", rFold), ("fin", rStruct), ("htuple", rHT), ("small", rSmall), ("vec", rVec), ("bridge", rBr), ("idxSide", idxSide)].filterMap
      fun (s, b) => if b then some s else none
    let hasR := rFold || rStruct || rHT || rSmall || rVec || rBr
    let cls :=
      if idxSide then "X"
      else if !tens && !poly && !idxFin then "X"
      else if poly && (!idxFin || flat) then "G"
      else if hasR then "R"
      else if idxFin || tensC then "M"
      else "X"
    let ar := areaOf m
    if cls == "R" then
      for (f, b) in [("fold", rFold), ("fin", rStruct), ("htuple", rHT), ("small", rSmall),
          ("vec", rVec), ("bridge", rBr)] do
        if b then rf := rf.insert f (rf.getD f 0 + 1)
    if cls == "X" && idxSide then idxX := idxX + 1
    tab := tab.insert (ar, cls) (tab.getD (ar, cls) 0 + 1)
    if ar == "SmallTensor" && (m.toString.splitOn "Internal.Scalars").length > 1 then
      sc := sc.insert cls (sc.getD cls 0 + 1)
    out := out.push s!"{ar}\t{m}\t{cls}\t{kind}\t{userName nm}\t{feats}"
  out := out.qsort (· < ·)
  IO.FS.createDirAll "/tmp/idxinv"
  IO.FS.writeFile "/tmp/idxinv/inventory.tsv" ("\n".intercalate out.toList ++ "\n")
  IO.println s!"kept declarations (after skipping internal names): {total}"
  IO.println s!"mentioning Fin (in scope): {out.size}"
  let areas := ["Tensor", "SmallTensor", "Index", "Interface", "Kernel", "Loop", "Storage", "Rounding",
    "Algorithms", "Bridge", "Other"]
  IO.println "area\tG\tM\tR\tX\ttotal"
  let mut tot : Array Nat := #[0, 0, 0, 0]
  for a in areas do
    let row := ["G", "M", "R", "X"].map fun c => tab.getD (a, c) 0
    for k in [0:4] do tot := tot.set! k (tot[k]! + row[k]!)
    IO.println s!"{a}\t{"\t".intercalate (row.map toString)}\t{row.foldl (· + ·) 0}"
  IO.println s!"total\t{"\t".intercalate (tot.toList.map toString)}\t{tot.foldl (· + ·) 0}"
  IO.println s!"SmallTensor per-size families (Internal/Scalars): G {sc.getD "G" 0}, M {sc.getD "M" 0}, R {sc.getD "R" 0}, X {sc.getD "X" 0}"
  IO.println s!"(R) declarations by feature (overlapping): {rf.toList.mergeSort (fun a b => a.1 ≤ b.1)}"
  IO.println s!"(X) declarations on the Idx side: {idxX}"
```

### A.3 Signature printer used for the manual check (`/tmp/idxinv/Show.lean`)

It reads a list of names and prints each statement and the first 400 characters of the value of a `def`.

```lean
import NumLeanAll
open Lean Meta

def userName (n : Name) : Name := (privateToUserName? n).getD n

#eval show MetaM Unit from do
  let env ← getEnv
  let names := (← IO.FS.readFile "/tmp/idxinv/sample_names.txt").splitOn "\n" |>.filter (· ≠ "")
  let set : Std.HashSet String := Std.HashSet.ofList names
  let mut out : Array String := #[]
  for (nm, ci) in env.constants.map₁.toList do
    let u := (userName nm).toString
    unless set.contains u do continue
    unless (env.getModuleIdxFor? nm).isSome do continue
    let ty ← (ppExpr ci.type)
    let tyS := (toString ty).replace "\n" " "
    let tyS := if tyS.length > 500 then String.mk (tyS.toList.take 500) ++ "…" else tyS
    let vS ← match ci with
      | .defnInfo d => do
        let v ← ppExpr d.value
        let s := (toString v).replace "\n" " "
        pure (if s.length > 400 then String.mk (s.toList.take 400) ++ "…" else s)
      | _ => pure ""
    out := out.push s!"## {u}\nTYPE: {tyS}\nVALUE: {vS}\n"
  IO.FS.writeFile "/tmp/idxinv/sample_show.txt" ("\n".intercalate out.toList)
  IO.println s!"{out.size}"
```

### A.4 Sampling

```python
import random, json
rows = [l.rstrip('\n').split('\t') for l in open('/tmp/idxinv/inventory.tsv') if l.strip()]
rng = random.Random(SEED)                      # seeds used: 20261116, 7, 11 (25 per class), 5 (20 per class)
for c in "GMRX":                               # the per-size SmallTensor families are sampled apart
    pool = [r for r in rows if r[2] == c and 'Internal.Scalars' not in r[1]]
    for r in rng.sample(pool, K): print(c, r[4])
```

### A.5 Names per class

Names are without the `NumLean.` prefix, grouped by file; `defs/structures/instances` first, then `theorems`. The counts in parentheses add up to the class totals of Table 1a.


<details>
<summary>(G) generic in the index type already: 165 declarations</summary>

```
NumLean/Index/IndexType.lean
  defs/structures/instances (3): IndexType.equivFin, IndexType.mk, IndexType.ofEquiv
  theorems (3): IndexType.fromFin_toFin, IndexType.sum_fromFin, IndexType.toFin_fromFin
NumLean/Index/Instances/IndexType.lean
  defs/structures/instances (2): IndexType.instProd, IndexType.instSum
  theorems (4): IndexType.fromFin_prod, IndexType.fromFin_sum, IndexType.toFin_prod, IndexType.toFin_sum
NumLean/Index/Instances/TensorIndexType.lean
  defs/structures/instances (3): FinHTuple.ofIndex, TensorIndexType.instTensorIndexTypeOfRankLeafLeafNat, TensorIndexType.instTensorIndexTypeOfRankProdHMulNatProdProd
  theorems (1): FinHTuple.sum_ofIndex
NumLean/Index/Shape.lean
  defs/structures/instances (4): TensorIndexType.RowMajor.mk, TensorIndexType.fromFinHTuple, TensorIndexType.toFinHTuple, TensorIndexTypeOfRank.mk
  theorems (1): TensorIndexType.toFinHTuple_fromFinHTuple
NumLean/Rounding/Internal/Norm.lean
  theorems (2): Internal.Tensor.rnorm_error_le, Internal.Tensor.rnorm_error_le_complex
NumLean/Rounding/Internal/Products.lean
  theorems (1): Internal.Tensor.dot_entry_error_le
NumLean/Rounding/Tensor.lean
  theorems (2): Tensor.rnorm_error_le, Tensor.rnorm_error_le_complex
NumLean/SmallTensor/Convert.lean
  defs/structures/instances (1): SmallTensor.ofTensor
  theorems (7): SmallTensor.getElem_getElem_eq_array_get, SmallTensor.getElem_ofTensor, SmallTensor.getElem_ofTensor_nat, SmallTensor.getElem_ofTensor_nat₂, SmallTensor.getElem_toTensor, SmallTensor.get_getElem_eq_array_get, SmallTensor.toFin_fromFinHTuple_eq_flatIndex
NumLean/Tensor/Algebra/Module.lean
  theorems (6): Tensor.dot_eq_sum_data, Tensor.flatEquiv_add, Tensor.flatEquiv_neg, Tensor.flatEquiv_smul, Tensor.flatEquiv_sub, Tensor.sum_fin_flat
NumLean/Tensor/Algebra/Normed.lean
  defs/structures/instances (1): Tensor.toRnIsometryEquiv
  theorems (10): Tensor.dist_toRn, Tensor.norm_toLp_flatEquiv, Tensor.norm_toRn, Tensor.toReal_inner, Tensor.toReal_re_inner_self, Tensor.toReal_rnorm_eq_sqrt_sum, Tensor.toRn_add, Tensor.toRn_neg, Tensor.toRn_smul, Tensor.toRn_sub
NumLean/Tensor/Algebra/NormedLemmas.lean
  theorems (2): Tensor.toRnIsometryEquiv_apply, Tensor.toRnIsometryEquiv_symm_apply
NumLean/Tensor/Algebra/Ops.lean
  theorems (1): Tensor.flatEquiv_zero
NumLean/Tensor/Algebra/Products.lean
  defs/structures/instances (11): Tensor.batchMatMul, Tensor.batchMatMulSharedLeft, Tensor.batchMatMulSharedRight, Tensor.conjTransposeMatMul, Tensor.dot, Tensor.matMul, Tensor.matMulConjTranspose, Tensor.matVecMul, Tensor.outer, Tensor.sum, Tensor.vecMatMul
NumLean/Tensor/Algebra/ToRn.lean
  defs/structures/instances (3): Tensor.fromRn, Tensor.toCn, Tensor.toRn
  theorems (12): Tensor.flatEquiv_fromRn, Tensor.norm_toCn_eq_sqrt, Tensor.norm_toCn_sq, Tensor.norm_toRn_sq, Tensor.toCn_apply, Tensor.toCn_apply_eq_toRn, Tensor.toRealVec_eq_toRn, Tensor.toRn_apply, Tensor.toRn_fromRn, Tensor.toRn_injective, Tensor.toRn_surjective, Tensor.toRn_zero
NumLean/Tensor/Algebra/ViewProducts.lean
  defs/structures/instances (9): Tensor.InjectiveView.matMulAdd, Tensor.InjectiveView.matVecMulAdd, Tensor.InjectiveView.vecMatMulAdd, Tensor.View.batchMatMul, Tensor.View.conjTransposeMatMul, Tensor.View.matMul, Tensor.View.matMulConjTranspose, Tensor.View.matVecMul, Tensor.View.vecMatMul
NumLean/Tensor/Algebra/ViewProductsLemmas.lean
  defs/structures/instances (1): Tensor.View.rowMajorTuple
  theorems (1): Tensor.View.sum_rowMajorTuple
NumLean/Tensor/Basic.lean
  defs/structures/instances (2): Tensor.ofFn, Tensor.offset
  theorems (1): Tensor.getComp_getElem_eq_get
NumLean/Tensor/BasicLemmas.lean
  defs/structures/instances (1): Tensor.instToStringOfTensorIndexType
NumLean/Tensor/Convert.lean
  defs/structures/instances (3): Tensor.flatEquiv, Tensor.ofVector, Tensor.toVector
  theorems (5): Tensor.flatEquiv_apply_get, Tensor.flatEquiv_symm_apply_data, Tensor.getElem_ofArray, Tensor.getElem_ofVector, Tensor.getElem_toVector
NumLean/Tensor/HasFlatRepr.lean
  defs/structures/instances (2): Tensor.blockComp, Tensor.instHasFlatReprTensor
  theorems (1): Tensor.blockComp_eq_flatEquiv
NumLean/Tensor/Internal/Flat.lean
  defs/structures/instances (2): Tensor.flat, Tensor.ofFlat
  theorems (8): Tensor.data_flat, Tensor.data_ofFlat, Tensor.flatEquiv_apply, Tensor.flat_ofFlat, Tensor.getElem_eq_getElem_flat, Tensor.getElem_flat, Tensor.get_data_eq_getElem_flat, Tensor.uget_eq_getElem_flat
NumLean/Tensor/Internal/KernelEntries.lean
  theorems (1): Tensor.tensorSum_map_reindex_eq_foldl
NumLean/Tensor/Internal/ProductEntries.lean
  theorems (2): Tensor.getElem_flat_cast, Tensor.getElem_flat_id_cast
NumLean/Tensor/Internal/ReadBlock.lean
  defs/structures/instances (2): Tensor.readBlock, Tensor.readBlockImpl
NumLean/Tensor/Internal/RealAction.lean
  defs/structures/instances (1): Tensor.realInner
NumLean/Tensor/Map.lean
  defs/structures/instances (6): Tensor.cmap, Tensor.cmapSum, Tensor.czipWith, Tensor.map, Tensor.mapSum, Tensor.zipWith
NumLean/Tensor/MapLemmas.lean
  theorems (10): Tensor.cmapSum_eq_foldl, Tensor.cmap_eq_ofFn, Tensor.czipWith_eq_ofFn, Tensor.getElem_cmap, Tensor.getElem_czipWith, Tensor.getElem_map, Tensor.getElem_zipWith, Tensor.mapSum_eq_foldl, Tensor.map_eq_ofFn, Tensor.zipWith_eq_ofFn
NumLean/Tensor/Reshape.lean
  theorems (3): Tensor.getElem_reindex, Tensor.getElem_reindex_of_fin, Tensor.getElem_reindex_to_fin
NumLean/Tensor/Transpose.lean
  defs/structures/instances (1): Tensor.transpose
NumLean/Tensor/View.lean
  defs/structures/instances (17): Tensor.BijectiveView.mk, Tensor.InjectiveView.fill, Tensor.InjectiveView.mk, Tensor.InjectiveView.set, Tensor.InjectiveView.toBijective, Tensor.View.extract, Tensor.View.flatLayout, Tensor.View.linearLayout, Tensor.View.mk, Tensor.View.sum, Tensor.View.toBijective, Tensor.View.toInjective, Tensor.instHAddInjectiveViewView, Tensor.instHSubInjectiveViewView, Tensor.instNegInjectiveView, Tensor.instSMulInjectiveView, Tensor.mkView
  theorems (2): Tensor.InjectiveView.injective_flatLayout, Tensor.InjectiveView.injective_linearLayout
NumLean/Tensor/ViewLemmas.lean
  defs/structures/instances (1): Tensor.View.index
  theorems (3): Tensor.View.data_mkView, Tensor.View.flatLayout_eval_prod, Tensor.View.val_fromFin_flatPosition
```

</details>


<details>
<summary>(M) mechanical: 131 declarations</summary>

```
NumLean/Algorithms/LogSumExp.lean
  defs/structures/instances (5): Tensor.logSumExp, Tensor.logSumExpNaive, Tensor.softmax, Tensor.softmaxNaive, Tensor.sumExpSub
  theorems (4): Tensor.getElem_softmax, Tensor.logSumExp_eq, Tensor.softmax_eq, Tensor.toReal_sumExpSub
NumLean/Index/Instances/IndexType.lean
  defs/structures/instances (1): IndexType.instFin
NumLean/Index/Instances/TensorIndexType.lean
  defs/structures/instances (1): TensorIndexType.instFinLeafLeafNat
  theorems (1): TensorIndexType.instRowMajorFinLeafLeafNat
NumLean/Index/Instances/UntypedIndex.lean
  defs/structures/instances (6): instUntypedIndexFinInt, instUntypedIndexFinInt32, instUntypedIndexFinInt32Impl, instUntypedIndexFinInt64, instUntypedIndexFinInt64Impl, instUntypedIndexFinUSize
  theorems (2): instUntypedIndexFinInt32_eq_impl, instUntypedIndexFinInt64_eq_impl
NumLean/Index/UntypedIndex.lean
  defs/structures/instances (1): instUntypedIndexFinNatLt
NumLean/Interface/ComplexTensorKernel.lean
  theorems (2): ComplexTensorKernelOps.getElem_tensorMap_id, ComplexTensorKernelOps.getElem_tensorZip_id
NumLean/Interface/Host/Internal/StridedTensorType.lean
  defs/structures/instances (2): ArrayType.copyGatherImpl, ArrayType.tensorOfData
NumLean/Interface/Host/Internal/TensorType.lean
  defs/structures/instances (1): ArrayType.copyGather
NumLean/Interface/TensorAlgebraLemmas.lean
  theorems (4): TensorRingOps.getElem_tensorAxpy_id, TensorRingOps.getElem_tensorMul_id, TensorRingOps.getElem_tensorScal_id, TensorRingOps.tensorDot_id_eq_sum
NumLean/Interface/TensorKernel.lean
  theorems (2): TensorKernelOps.getElem_tensorMap_id, TensorKernelOps.getElem_tensorZip_id
NumLean/Interface/TensorType.lean
  theorems (1): TensorType.getElem_copyGather
NumLean/Rounding/Algorithms.lean
  theorems (6): Tensor.logSumExpNaive_error_le, Tensor.logSumExp_error_le, Tensor.logSumExp_error_le_of_huge_spread, Tensor.softmaxNaive_error_le, Tensor.softmax_error_le, Tensor.softmax_error_le_of_huge_spread
NumLean/Rounding/AlgorithmsLemmas.lean
  theorems (9): Tensor.LogSumExp.isFinite_exp_sub_of_isFinite_sumExpSub, Tensor.LogSumExp.logSumExp_error_le_of_sum_error_le, Tensor.LogSumExp.maxEntry_sub_le_of_spread_le, Tensor.LogSumExp.one_le_sum_exp_sub_maxEntry, Tensor.LogSumExp.softmax_error_le_of_sum_error_le, Tensor.LogSumExp.sumExpSub_error_le, Tensor.LogSumExp.sumExpSub_error_le_of_huge_spread, Tensor.isFinite_exp_of_isFinite_sumExp, Tensor.sumExp_error_le
NumLean/Rounding/Internal/LogSumExp.lean
  theorems (5): Internal.Tensor.logSumExpNaive_error_le, Internal.Tensor.softmaxNaive_error_le, Internal.Tensor.softmax_error_le, Internal.Tensor.softmax_error_le_of_huge_spread, Internal.Tensor.sumExp_facts
NumLean/Rounding/Internal/Products.lean
  theorems (2): LawfulRoundingComplexTensorRingOps.tensorDot_id_error_le, LawfulRoundingTensorRingOps.tensorDot_id_error_le
NumLean/Rounding/TensorLemmas.lean
  theorems (6): Tensor.exists_toReal_maxEntry_eq, Tensor.exists_toReal_minEntry_eq, Tensor.isFinite_maxEntry, Tensor.isFinite_minEntry, Tensor.toReal_le_toReal_maxEntry, Tensor.toReal_minEntry_le_toReal
NumLean/Tensor/Append.lean
  defs/structures/instances (3): Tensor.append, Tensor.appendRows, Tensor.push
  theorems (3): Tensor.data_append, Tensor.data_appendRows, Tensor.data_push
NumLean/Tensor/Basic.lean
  defs/structures/instances (2): Tensor.head, Tensor.last
NumLean/Tensor/BasicLemmas.lean
  theorems (17): Tensor.getElem_fin_eq_getElem_nat, Tensor.getElem_int32_eq_getElem_int_fin, Tensor.getElem_int64_eq_getElem_int_fin, Tensor.getElem_int_eq_getElem_nat, Tensor.getElem_nat_congr, Tensor.getElem_nat_eq_getElem_fin, Tensor.getElem_ofFn_nat, Tensor.getElem_replicate_nat, Tensor.getElem_setElem_nat_eq, Tensor.getElem_setElem_nat_ne, Tensor.getElem_usize_eq_getElem_nat, Tensor.head_eq_getElem, Tensor.last_eq_getElem, Tensor.setElem_int32_eq_setElem_int_fin, Tensor.setElem_int64_eq_setElem_int_fin, Tensor.setElem_int_eq_setElem_nat, Tensor.setElem_usize_eq_setElem_nat
NumLean/Tensor/Bucket.lean
  defs/structures/instances (3): Tensor.Bucketed.gather, Tensor.Bucketed.raggedBucket, Tensor.Bucketed.toRagged
  theorems (2): Tensor.Bucketed.getElem_gather, Tensor.Bucketed.sourceMap_get
NumLean/Tensor/Gather.lean
  defs/structures/instances (1): Tensor.gather
  theorems (1): Tensor.getElem_gather
NumLean/Tensor/Instances/CopyInto.lean
  theorems (1): Tensor.copySlice_id_eq
NumLean/Tensor/Lookup.lean
  defs/structures/instances (5): Tensor.LookupMap.Valid.mk, Tensor.LookupMap.decideValid, Tensor.LookupMap.get, Tensor.LookupMap.identity, Tensor.LookupMap.ofFn
  theorems (7): Tensor.LookupMap.get_bound, Tensor.LookupMap.get_identity, Tensor.LookupMap.get_ofFn, Tensor.LookupMap.get_val, Tensor.LookupMap.identity_table, Tensor.LookupMap.ofFn_table, Tensor.LookupMap.valid_iff
NumLean/Tensor/Map.lean
  defs/structures/instances (2): Tensor.cmapMax, Tensor.mapMax
NumLean/Tensor/MaxEntry.lean
  defs/structures/instances (2): Tensor.maxEntry, Tensor.minEntry
NumLean/Tensor/NDArrayLemmas.lean
  theorems (6): Tensor.NDArray.toTensor?_append, Tensor.NDArray.toTensor?_appendRows, Tensor.NDArray.toTensor?_emptyWithCapacity, Tensor.NDArray.toTensor?_push, Tensor.NDArray.withTensor_append, Tensor.NDArray.withTensor_push
NumLean/Tensor/Ragged.lean
  defs/structures/instances (6): Tensor.Ragged.finish, Tensor.Ragged.mk, Tensor.Ragged.mk?, Tensor.Ragged.segmentIndex, Tensor.Ragged.segmentLength, Tensor.Ragged.start
  theorems (8): Tensor.Ragged.finish_eq_offset, Tensor.Ragged.finish_le_nValues, Tensor.Ragged.mk?_eq_none, Tensor.Ragged.mk?_eq_some, Tensor.Ragged.start_add_segmentLength, Tensor.Ragged.start_add_segmentLength_le, Tensor.Ragged.start_eq_offset, Tensor.Ragged.start_le_finish
NumLean/Tensor/Reshape.lean
  theorems (1): Tensor.getElem_nat_reindex
```

</details>


<details>
<summary>(R) needs redesign: 866 declarations</summary>

```
NumLean/Algorithms/LinearInterp.lean
  defs/structures/instances (1): Tensor.linearInterp
NumLean/Algorithms/LogSumExp.lean
  defs/structures/instances (1): Tensor.sumExp
  theorems (1): Tensor.sumExpSub_eq_foldl
NumLean/Index/FinHTuple.lean
  defs/structures/instances (21): FinHTuple.equivFin, FinHTuple.fintype, FinHTuple.instCoeLeafNatFin, FinHTuple.instCoeOutHTupleNat, FinHTuple.instCoeOutLeafNat, FinHTuple.instFintype, FinHTuple.instGetElemLeafNatToFinOfFin, FinHTuple.instGetElemValOfHTupleNat, FinHTuple.instSetElemLeafNatToFinOfFin, FinHTuple.instSetElemValOfHTupleNat, FinHTuple.leafEquiv, FinHTuple.mk, FinHTuple.ofEntry, FinHTuple.ofFin, FinHTuple.ofNatLt, FinHTuple.prod, FinHTuple.prodEquiv, FinHTuple.toFin, FinHTuple.toNat, FinHTuple.unitEquiv, FinHTuple.zeroRangeEquiv
  theorems (10): FinHTuple.card_eq_numel, FinHTuple.ext, FinHTuple.ext_iff, FinHTuple.instCanLiftHTupleNatValElementwiseLT, FinHTuple.instCanLiftNatLeafToScalarValLt, FinHTuple.leafEquiv_apply, FinHTuple.leafEquiv_symm_apply_val, FinHTuple.prodEquiv_apply, FinHTuple.prodEquiv_symm_apply_val, FinHTuple.val_mem_zero_shape
NumLean/Index/FinHTupleLemmas.lean
  theorems (13): FinHTuple.coe_eq_val_toScalar, FinHTuple.equivFin_val_eq_linearIndex_zero, FinHTuple.getElem_toFin, FinHTuple.getElem_val, FinHTuple.ofFin_toFin, FinHTuple.ofNatLt_val_toScalar, FinHTuple.setElem_toFin, FinHTuple.setElem_val, FinHTuple.toFin_ofFin, FinHTuple.toFin_val_eq_val_toScalar, FinHTuple.toNat_eq_val_toScalar, FinHTuple.unitEquiv_apply, FinHTuple.val_injective
NumLean/Index/Instances/IndexType.lean
  defs/structures/instances (2): IndexType.instBoolOfNatNat, IndexType.instUnitOfNatNat
NumLean/Index/Instances/TensorIndexType.lean
  defs/structures/instances (4): TensorIndexType.finHTupleIndexType, TensorIndexType.instFinHTupleNumel, TensorIndexType.instTensorIndexTypeOfRankFinHTupleNumel, TensorIndexType.instTensorIndexTypeOfRankUnitOfNatNatUnitUnit
  theorems (7): FinHTuple.fromFin_leaf, FinHTuple.rowMajorIndex_fromFin, FinHTuple.sum_fromFin, Tensor.layout_id_fromFin, TensorIndexType.finHTuple_fromFin_eq_equivFin_symm, TensorIndexType.finHTuple_toFin_eq_equivFin, TensorIndexType.instRowMajorFinHTupleNumel
NumLean/Index/Internal/Descriptor.lean
  defs/structures/instances (2): Tensor.Layout.offsetUSize, Tensor.Layout.pushTo
NumLean/Index/Internal/LayoutInjective.lean
  theorems (21): FinHTupleMap.bijective_colMajorMap, FinHTupleMap.bijective_comp, FinHTupleMap.bijective_contiguous1D_self, FinHTupleMap.bijective_id, FinHTupleMap.bijective_of_cast, FinHTupleMap.bijective_pair, FinHTupleMap.bijective_rowMajorMap, FinHTupleMap.injective_comp, FinHTupleMap.injective_const_singleton, FinHTupleMap.injective_contiguous1D, FinHTupleMap.injective_id, FinHTupleMap.injective_of_cast, FinHTupleMap.injective_of_fst, FinHTupleMap.injective_of_pair, FinHTupleMap.injective_of_snd, FinHTupleMap.injective_point, FinHTupleMap.injective_prod_left, FinHTupleMap.injective_prod_right, FinHTupleMap.injective_rowMajorMap, FinHTupleMap.injective_strided1D, FinHTupleMap.injective_unitBatch
NumLean/Index/Internal/LayoutRange.lean
  theorems (26): FinHTupleMap.disjoint_range_comp_of_injective, FinHTupleMap.disjoint_range_linearize, FinHTupleMap.disjoint_range_of_eval_ne, FinHTupleMap.disjoint_range_pair_left, FinHTupleMap.disjoint_range_pair_right, FinHTupleMap.disjoint_range_point, FinHTupleMap.eval_rangeNatInv, FinHTupleMap.indexFun_apply, FinHTupleMap.indexFun_injective, FinHTupleMap.invFun_indexFun_eq_rangeNatInv, FinHTupleMap.mem_rangeNat_eval, FinHTupleMap.mem_rangeNat_iff_mem_range_indexFun, FinHTupleMap.mem_rangeNat_lt, FinHTupleMap.mem_rangeNat_of_eval_eq, FinHTupleMap.mem_rangeNat_rowMajorIndex, FinHTupleMap.mem_rangeNat_rowMajorMap, FinHTupleMap.mem_range_eval, FinHTupleMap.mem_range_iff_mem_rangeNat, FinHTupleMap.mem_range_lt, FinHTupleMap.rangeNatInv_eq_of_eval_eq, FinHTupleMap.rangeNatInv_eval, FinHTupleMap.rangeNatInv_lt_src, FinHTupleMap.rangeNatInv_rowMajorIndex, FinHTupleMap.rangeNatInv_rowMajorMap, FinHTupleMap.rangeNatInv_unitBatch, FinHTupleMap.rangeNat_unitBatch
NumLean/Index/Internal/Pretty.lean
  defs/structures/instances (6): FinHTuple.Pretty.Orientation.col, FinHTuple.Pretty.Orientation.row, FinHTuple.Pretty.leafValues, FinHTuple.Pretty.lines, FinHTuple.Pretty.lines.matrix, FinHTuple.printTensor
NumLean/Index/Layout.lean
  defs/structures/instances (12): FinHTupleMap.Bijective, FinHTupleMap.Injective, FinHTupleMap.eval, FinHTupleMap.evalFin, FinHTupleMap.indexFun, FinHTupleMap.instCoeFunForallHTupleNat, FinHTupleMap.instGetElemHTupleNatFinHTupleElementwiseLT, FinHTupleMap.mk, FinHTupleMap.range, FinHTupleMap.rangeNat, FinHTupleMap.rangeNatInv, Tensor.Layout
  theorems (10): FinHTupleMap.evalFin_val, FinHTupleMap.eval_lt, FinHTupleMap.eval_mk, FinHTupleMap.eval_toScalar_lt, FinHTupleMap.eval_toScalar_lt_fin, FinHTupleMap.eval_toScalar_lt_of_entry, FinHTupleMap.eval_toScalar_lt_of_mem, FinHTupleMap.getElem_isLt, FinHTupleMap.getElem_val, FinHTupleMap.not_le_toScalar_of_mem
NumLean/Index/LayoutConstructors.lean
  defs/structures/instances (23): FinHTupleMap.cast, FinHTupleMap.colMajorMap, FinHTupleMap.comp, FinHTupleMap.const, FinHTupleMap.contiguous1D, FinHTupleMap.fst, FinHTupleMap.fstMap, FinHTupleMap.id, FinHTupleMap.linearizeColMajor, FinHTupleMap.linearizeRowMajor, FinHTupleMap.pair, FinHTupleMap.point, FinHTupleMap.prod, FinHTupleMap.rowMajorMap, FinHTupleMap.snd, FinHTupleMap.sndMap, FinHTupleMap.strided1D, FinHTupleMap.unitBatch, Tensor.Layout.colMajor, Tensor.Layout.contiguous1D, Tensor.Layout.id, Tensor.Layout.rowMajor, Tensor.Layout.swap
  theorems (17): FinHTupleMap.eval_cast, FinHTupleMap.eval_cast_rowMajorMap, FinHTupleMap.eval_colMajorMap, FinHTupleMap.eval_comp, FinHTupleMap.eval_comp_sndMap, FinHTupleMap.eval_const, FinHTupleMap.eval_contiguous1D, FinHTupleMap.eval_fst, FinHTupleMap.eval_pair, FinHTupleMap.eval_point, FinHTupleMap.eval_prod, FinHTupleMap.eval_rowMajorMap, FinHTupleMap.eval_rowMajorMap_eq_linearIndex, FinHTupleMap.eval_snd, FinHTupleMap.eval_strided1D, FinHTupleMap.eval_unitBatch, FinHTupleMap.id_eval
NumLean/Index/LayoutLemmas.lean
  theorems (3): Tensor.Layout.injective_id, Tensor.Layout.mem_rangeNat_id, Tensor.Layout.rangeNatInv_id
NumLean/Interface/ComplexTensorKernel.lean
  defs/structures/instances (2): ComplexTensorKernelOps.mk, LawfulComplexTensorKernelOps.mk
  theorems (2): ComplexTensorKernelOps.getElem_tensorMap, ComplexTensorKernelOps.getElem_tensorZip
NumLean/Interface/Host/Internal/BufferTensorKernel.lean
  defs/structures/instances (4): Buffer.tensorMap, Buffer.tensorMapImpl, Buffer.tensorZip, Buffer.tensorZipImpl
NumLean/Interface/Host/Internal/Complex64/NativeTensorAlgebra.lean
  defs/structures/instances (7): Complex64.gemmNativeOn, Complex64.gemvNativeOn, Complex64.tensorDotNative, Complex64.tensorGemmNative, Complex64.tensorGemmNewNative, Complex64.tensorGemvNative, Complex64.tensorGemvNewNative
NumLean/Interface/Host/Internal/Complex64/TensorAlgebra.lean
  defs/structures/instances (5): Complex64.tensorDot, Complex64.tensorGemm, Complex64.tensorGemmNew, Complex64.tensorGemv, Complex64.tensorGemvNew
NumLean/Interface/Host/Internal/StridedTensorAlgebra.lean
  defs/structures/instances (15): ArrayType.gemmRun, ArrayType.gemmWithBeta, ArrayType.gemvRun, ArrayType.gemvWithBeta, ArrayType.tensorAxpyImpl, ArrayType.tensorAxpySelfImpl, ArrayType.tensorDotImpl, ArrayType.tensorGemmImpl, ArrayType.tensorGemmNewImpl, ArrayType.tensorGemvImpl, ArrayType.tensorGemvNewImpl, ArrayType.tensorGerImpl, ArrayType.tensorMulImpl, ArrayType.tensorScalImpl, ArrayType.tensorSumImpl
NumLean/Interface/Host/Internal/StridedTensorKernel.lean
  defs/structures/instances (4): ArrayType.tensorMapImpl, ArrayType.tensorMapMaxImpl, ArrayType.tensorMapSumImpl, ArrayType.tensorZipImpl
NumLean/Interface/Host/Internal/StridedTensorType.lean
  defs/structures/instances (4): ArrayType.copySliceImpl, ArrayType.copySliceSelfImpl, ArrayType.layoutGatherImpl, ArrayType.swapSliceSelfImpl
NumLean/Interface/Host/Internal/TensorAlgebra.lean
  defs/structures/instances (11): ArrayType.tensorAxpy, ArrayType.tensorAxpySelf, ArrayType.tensorDot, ArrayType.tensorGemm, ArrayType.tensorGemmNew, ArrayType.tensorGemv, ArrayType.tensorGemvNew, ArrayType.tensorGer, ArrayType.tensorMul, ArrayType.tensorScal, ArrayType.tensorSum
  theorems (22): ArrayType.atLayout_tensorAxpy, ArrayType.atLayout_tensorAxpySelf, ArrayType.atLayout_tensorGemm, ArrayType.atLayout_tensorGemv, ArrayType.atLayout_tensorGer, ArrayType.atLayout_tensorMul, ArrayType.atLayout_tensorScal, ArrayType.getElem_tensorGemmNew_eq_foldl, ArrayType.getElem_tensorGemvNew_eq_foldl, ArrayType.tensorDot_eq_foldl, ArrayType.tensorDot_eq_vector_tensorDot, ArrayType.tensorSum_eq_foldl, ArrayType.tensorSum_eq_vector_tensorSum, ArrayType.toVector_tensorAxpy, ArrayType.toVector_tensorAxpySelf, ArrayType.toVector_tensorGemm, ArrayType.toVector_tensorGemmNew, ArrayType.toVector_tensorGemv, ArrayType.toVector_tensorGemvNew, ArrayType.toVector_tensorGer, ArrayType.toVector_tensorMul, ArrayType.toVector_tensorScal
NumLean/Interface/Host/Internal/TensorKernel.lean
  defs/structures/instances (4): ArrayType.tensorMap, ArrayType.tensorMapMax, ArrayType.tensorMapSum, ArrayType.tensorZip
NumLean/Interface/Host/Internal/TensorScatter.lean
  defs/structures/instances (2): ArrayType.tensorScatterAdd, ArrayType.tensorScatterAddImpl
  theorems (1): ArrayType.toVector_tensorScatterAdd
NumLean/Interface/Host/Internal/TensorType.lean
  defs/structures/instances (3): ArrayType.copySlice, ArrayType.copySliceSelf, ArrayType.swapSliceSelf
  theorems (1): ArrayType.toVector_copyGather
NumLean/Interface/Spec/LayoutMap.lean
  defs/structures/instances (2): Tensor.Layout.map, Tensor.Layout.map₂
NumLean/Interface/Spec/LayoutMapLemmas.lean
  theorems (4): Fold.fold_layout_ext, Tensor.Layout.getElem_map, Tensor.Layout.getElem_map₂, Tensor.Layout.ne_apply_of_disjoint_range
NumLean/Interface/Spec/TensorAlgebra.lean
  defs/structures/instances (11): Vector.tensorAxpy, Vector.tensorAxpySelf, Vector.tensorDot, Vector.tensorGemm, Vector.tensorGemmNew, Vector.tensorGemv, Vector.tensorGemvNew, Vector.tensorGer, Vector.tensorMul, Vector.tensorScal, Vector.tensorSum
NumLean/Interface/Spec/TensorAlgebraFoldl.lean
  theorems (7): Vector.getElem_tensorGemmNew_eq_foldl, Vector.getElem_tensorGemm_eq_foldl, Vector.getElem_tensorGemvNew_eq_foldl, Vector.getElem_tensorGemv_eq_foldl, Vector.tensorDot_eq_foldl, Vector.tensorSum_eq_foldl, Vector.tensorSum_id_eq_foldl
NumLean/Interface/Spec/TensorAlgebraLemmas.lean
  theorems (22): Vector.getElem_tensorAxpy, Vector.getElem_tensorAxpySelf, Vector.getElem_tensorAxpySelf_eval, Vector.getElem_tensorAxpy_eval, Vector.getElem_tensorGemm, Vector.getElem_tensorGemmNew, Vector.getElem_tensorGemv, Vector.getElem_tensorGemvNew, Vector.getElem_tensorGer, Vector.getElem_tensorGer_eval, Vector.getElem_tensorMul, Vector.getElem_tensorMul_eval, Vector.getElem_tensorScal, Vector.getElem_tensorScal_eval, Vector.tensorDot_eq_sum, Vector.tensorGemmNew_conj_eq, Vector.tensorGemmNew_eq_tensorGemm, Vector.tensorGemm_conj_eq, Vector.tensorGemvNew_conj_eq, Vector.tensorGemvNew_eq_tensorGemv, Vector.tensorGemv_conj_eq, Vector.tensorSum_eq_sum
NumLean/Interface/Spec/TensorKernel.lean
  defs/structures/instances (2): Vector.tensorMap, Vector.tensorZip
NumLean/Interface/Spec/TensorKernelLemmas.lean
  theorems (4): Vector.getElem_tensorMap, Vector.getElem_tensorMap_eval, Vector.getElem_tensorZip, Vector.getElem_tensorZip_eval
NumLean/Interface/Spec/TensorScatter.lean
  defs/structures/instances (4): Vector.tensorScatterAdd, Vector.tensorScatterAddAt, Vector.tensorScatterContribution, Vector.tensorScatterContributionSum
NumLean/Interface/Spec/TensorScatterLemmas.lean
  theorems (2): Vector.getElem_tensorScatterAdd, Vector.tensorScatterAddAt_eq_initial_add_contributionSum
NumLean/Interface/Spec/TensorType.lean
  defs/structures/instances (4): Vector.copyGather, Vector.copySlice, Vector.copySliceSelf, Vector.swapSliceSelf
NumLean/Interface/Spec/TensorTypeLemmas.lean
  theorems (4): Vector.getElem_copyGather, Vector.getElem_copySlice, Vector.getElem_copySliceSelf, Vector.getElem_swapSliceSelf
NumLean/Interface/TensorAlgebra.lean
  defs/structures/instances (2): LawfulTensorRingOps.mk, TensorRingOps.mk
NumLean/Interface/TensorAlgebraLemmas.lean
  theorems (18): TensorRingOps.getElem_tensorAxpy, TensorRingOps.getElem_tensorAxpySelf, TensorRingOps.getElem_tensorGemm, TensorRingOps.getElem_tensorGemmNew, TensorRingOps.getElem_tensorGemv, TensorRingOps.getElem_tensorGemvNew, TensorRingOps.getElem_tensorGer, TensorRingOps.getElem_tensorMul, TensorRingOps.getElem_tensorScal, TensorRingOps.tensorDot_eq_sum, TensorRingOps.tensorGemmNew_conj_eq, TensorRingOps.tensorGemmNew_eq_tensorGemm, TensorRingOps.tensorGemm_conj_eq, TensorRingOps.tensorGemvNew_conj_eq, TensorRingOps.tensorGemvNew_eq_tensorGemv, TensorRingOps.tensorGemv_conj_eq, TensorRingOps.tensorSum_eq_sum, TensorRingOps.val_toFin_finHTuple
NumLean/Interface/TensorKernel.lean
  defs/structures/instances (2): LawfulTensorKernelOps.mk, TensorKernelOps.mk
  theorems (2): TensorKernelOps.getElem_tensorMap, TensorKernelOps.getElem_tensorZip
NumLean/Interface/TensorScatter.lean
  defs/structures/instances (2): LawfulTensorScatterAddOps.mk, TensorScatterAddOps.mk
NumLean/Interface/TensorType.lean
  defs/structures/instances (1): TensorType.mk
  theorems (3): TensorType.getElem_copySlice, TensorType.getElem_copySliceSelf, TensorType.getElem_swapSliceSelf
NumLean/Loop/HTupleRangeLemmas.lean
  defs/structures/instances (2): FinHTuple.zeroRangeEquivFin, FinHTuple.zeroRangeEquivNatRange
  theorems (4): FinHTuple.sum_entries_zeroRange, FinHTuple.sum_map_entries_ofEntry, FinHTuple.sum_map_entries_zeroRange, FinHTuple.sum_zeroRange_eq_fin
NumLean/Rounding/Algorithms.lean
  theorems (2): Tensor.linearInterp_error_le, Tensor.linearInterp_error_le_of_perturb
NumLean/Rounding/ComplexInterface.lean
  defs/structures/instances (1): LawfulRoundingComplexTensorRingOps.mk
NumLean/Rounding/Interface.lean
  defs/structures/instances (1): LawfulRoundingTensorRingOps.mk
NumLean/Rounding/Internal/Host.lean
  theorems (1): ArrayType.gemvEntry_error_le
NumLean/Rounding/Internal/LinearInterp.lean
  theorems (2): Internal.Tensor.linearInterp_error_le, Internal.Tensor.linearInterp_error_le_of_perturb
NumLean/Rounding/SmallTensorLemmas.lean
  theorems (6): SmallTensor.isFinite_getElem_abs, SmallTensor.isFinite_getElem_max, SmallTensor.isFinite_getElem_min, SmallTensor.toReal_getElem_abs, SmallTensor.toReal_getElem_max, SmallTensor.toReal_getElem_min
NumLean/Rounding/TensorLemmas.lean
  theorems (2): Tensor.maxEntry_spec, Tensor.minEntry_spec
NumLean/SmallTensor/Basic.lean
  defs/structures/instances (5): FinHTuple.ix1, FinHTuple.ix2, SmallTensor.get, SmallTensor.ofFn, SmallTensorOps.mk
  theorems (1): FinHTuple.ix1_eq_ofFin
NumLean/SmallTensor/Convert.lean
  theorems (2): SmallTensor.flatIndex_eq_toFin, SmallTensor.unflatten_eq_fromFin
NumLean/SmallTensor/Cross.lean
  defs/structures/instances (5): SmallTensor.cross, SmallTensor.crossFn, SmallTensor.cross₃, SmallTensor.row, SmallTensor.snocRow
  theorems (4): SmallTensor.cross₃_eq_cross, SmallTensor.getElem_cross, SmallTensor.getElem_crossFn, SmallTensor.getElem_row
NumLean/SmallTensor/CrossLemmas.lean
  theorems (4): SmallTensor.dot_cross_row, SmallTensor.matrixEquiv_snocRow_castSucc, SmallTensor.matrixEquiv_snocRow_last, SmallTensor.vecEquiv_cross₃
NumLean/SmallTensor/Det.lean
  defs/structures/instances (2): SmallTensor.det, SmallTensor.inv
  theorems (1): SmallTensor.det_eq_detFn
NumLean/SmallTensor/DetLemmas.lean
  theorems (10): AdaptiveFloat.eval_det, AdaptiveFloat.eval_perm, AdaptiveFloat.sign_det, AdaptiveFloat.size_det_eq_zero_iff, SmallTensor.det_eq_det, SmallTensor.matrixEquiv_inv, SmallTensor.matrixEquiv_inv_matMul, SmallTensor.matrixEquiv_matMul_inv, SmallTensor.perm_eq_permanent, SmallTensor.perm_eq_sum_prod
NumLean/SmallTensor/Elementwise.lean
  defs/structures/instances (3): SmallTensor.abs, SmallTensor.max, SmallTensor.min
  theorems (3): SmallTensor.getElem_abs, SmallTensor.getElem_max, SmallTensor.getElem_min
NumLean/SmallTensor/Equiv.lean
  defs/structures/instances (4): SmallTensor.equivFun, SmallTensor.linearEquivFun, SmallTensor.matrixEquiv, SmallTensor.vecEquiv
  theorems (9): SmallTensor.equivFun_apply, SmallTensor.equivFun_symm_apply, SmallTensor.linearEquivFun_apply, SmallTensor.linearEquivFun_symm_apply, SmallTensor.linearEquivFun_toEquiv, SmallTensor.matrixEquiv_apply, SmallTensor.matrixEquiv_outer, SmallTensor.matrixEquiv_transpose, SmallTensor.vecEquiv_apply
NumLean/SmallTensor/GetElemLemmas.lean
  defs/structures/instances (5): SmallTensor.instGetElemFinHTupleTrue, SmallTensor.instGetElemLeafNatFinTrue, SmallTensor.instGetElemLeafNatLt, SmallTensor.instGetElemProdNatLeafProdAndLtFstSnd, SmallTensor.instGetElemProdNatLeafProdFinTrue
  theorems (15): SmallTensor.ext, SmallTensor.ext_iff, SmallTensor.getElem_const, SmallTensor.getElem_eq_get, SmallTensor.getElem_fin, SmallTensor.getElem_fin₂, SmallTensor.getElem_ix1, SmallTensor.getElem_ix2, SmallTensor.getElem_ofFn, SmallTensor.getElem_ofFn_nat, SmallTensor.getElem_ofFn_nat₂, SmallTensor.get_eq_getElem, SmallTensor.get_ix1, SmallTensor.get_ix2, SmallTensor.ofFn_getElem
NumLean/SmallTensor/Internal/HasFlatRepr.lean
  defs/structures/instances (6): SmallTensor.flatIndex, SmallTensor.getFlat, SmallTensor.ofFlat, SmallTensor.readFlatImpl, SmallTensor.unflatten, SmallTensor.writeFlatImpl
  theorems (4): SmallTensor.flatIndex_val, SmallTensor.getComp_eq_getElem, SmallTensor.getFlat_ofFlat, SmallTensor.unflatten_flatIndex
NumLean/SmallTensor/Internal/Packed.lean
  defs/structures/instances (5): SmallTensor.Packed.get, SmallTensor.Packed.ofFn, SmallTensor.Packed.read, SmallTensor.Packed.uget, SmallTensor.packedOps
  theorems (7): SmallTensor.Packed.ext, SmallTensor.Packed.ext_iff, SmallTensor.Packed.get_ofFn, SmallTensor.Packed.ofFn_read_rowMajorIndex, SmallTensor.Packed.read_eq_get, SmallTensor.Packed.read_rowMajorIndex_ofFn, SmallTensor.Packed.uget_eq_get
NumLean/SmallTensor/Internal/Scalars/Float32.lean
  defs/structures/instances (66): SmallTensor.Float32.T1.get, SmallTensor.Float32.T1.ofFn, SmallTensor.Float32.T10.get, SmallTensor.Float32.T10.ofFn, SmallTensor.Float32.T11.get, SmallTensor.Float32.T11.ofFn, SmallTensor.Float32.T12.get, SmallTensor.Float32.T12.ofFn, SmallTensor.Float32.T13.get, SmallTensor.Float32.T13.ofFn, SmallTensor.Float32.T14.get, SmallTensor.Float32.T14.ofFn, SmallTensor.Float32.T15.get, SmallTensor.Float32.T15.ofFn, SmallTensor.Float32.T16.get, SmallTensor.Float32.T16.ofFn, SmallTensor.Float32.T1x1.get, SmallTensor.Float32.T1x1.ofFn, SmallTensor.Float32.T1x2.get, SmallTensor.Float32.T1x2.ofFn, SmallTensor.Float32.T1x3.get, SmallTensor.Float32.T1x3.ofFn, SmallTensor.Float32.T1x4.get, SmallTensor.Float32.T1x4.ofFn, SmallTensor.Float32.T2.get, SmallTensor.Float32.T2.ofFn, SmallTensor.Float32.T2x1.get, SmallTensor.Float32.T2x1.ofFn, SmallTensor.Float32.T2x2.get, SmallTensor.Float32.T2x2.ofFn, SmallTensor.Float32.T2x3.get, SmallTensor.Float32.T2x3.ofFn, SmallTensor.Float32.T2x4.get, SmallTensor.Float32.T2x4.ofFn, SmallTensor.Float32.T3.get, SmallTensor.Float32.T3.ofFn, SmallTensor.Float32.T3x1.get, SmallTensor.Float32.T3x1.ofFn, SmallTensor.Float32.T3x2.get, SmallTensor.Float32.T3x2.ofFn, SmallTensor.Float32.T3x3.get, SmallTensor.Float32.T3x3.ofFn, SmallTensor.Float32.T3x4.get, SmallTensor.Float32.T3x4.ofFn, SmallTensor.Float32.T4.get, SmallTensor.Float32.T4.ofFn, SmallTensor.Float32.T4x1.get, SmallTensor.Float32.T4x1.ofFn, SmallTensor.Float32.T4x2.get, SmallTensor.Float32.T4x2.ofFn, SmallTensor.Float32.T4x3.get, SmallTensor.Float32.T4x3.ofFn, SmallTensor.Float32.T4x4.get, SmallTensor.Float32.T4x4.ofFn, SmallTensor.Float32.T5.get, SmallTensor.Float32.T5.ofFn, SmallTensor.Float32.T6.get, SmallTensor.Float32.T6.ofFn, SmallTensor.Float32.T7.get, SmallTensor.Float32.T7.ofFn, SmallTensor.Float32.T8.get, SmallTensor.Float32.T8.ofFn, SmallTensor.Float32.T9.get, SmallTensor.Float32.T9.ofFn, SmallTensor.Float32.get, SmallTensor.Float32.ofFn
  theorems (66): SmallTensor.Float32.T1.get_const, SmallTensor.Float32.T1.get_ofFn, SmallTensor.Float32.T10.get_const, SmallTensor.Float32.T10.get_ofFn, SmallTensor.Float32.T11.get_const, SmallTensor.Float32.T11.get_ofFn, SmallTensor.Float32.T12.get_const, SmallTensor.Float32.T12.get_ofFn, SmallTensor.Float32.T13.get_const, SmallTensor.Float32.T13.get_ofFn, SmallTensor.Float32.T14.get_const, SmallTensor.Float32.T14.get_ofFn, SmallTensor.Float32.T15.get_const, SmallTensor.Float32.T15.get_ofFn, SmallTensor.Float32.T16.get_const, SmallTensor.Float32.T16.get_ofFn, SmallTensor.Float32.T1x1.get_const, SmallTensor.Float32.T1x1.get_ofFn, SmallTensor.Float32.T1x2.get_const, SmallTensor.Float32.T1x2.get_ofFn, SmallTensor.Float32.T1x3.get_const, SmallTensor.Float32.T1x3.get_ofFn, SmallTensor.Float32.T1x4.get_const, SmallTensor.Float32.T1x4.get_ofFn, SmallTensor.Float32.T2.get_const, SmallTensor.Float32.T2.get_ofFn, SmallTensor.Float32.T2x1.get_const, SmallTensor.Float32.T2x1.get_ofFn, SmallTensor.Float32.T2x2.get_const, SmallTensor.Float32.T2x2.get_ofFn, SmallTensor.Float32.T2x3.get_const, SmallTensor.Float32.T2x3.get_ofFn, SmallTensor.Float32.T2x4.get_const, SmallTensor.Float32.T2x4.get_ofFn, SmallTensor.Float32.T3.get_const, SmallTensor.Float32.T3.get_ofFn, SmallTensor.Float32.T3x1.get_const, SmallTensor.Float32.T3x1.get_ofFn, SmallTensor.Float32.T3x2.get_const, SmallTensor.Float32.T3x2.get_ofFn, SmallTensor.Float32.T3x3.get_const, SmallTensor.Float32.T3x3.get_ofFn, SmallTensor.Float32.T3x4.get_const, SmallTensor.Float32.T3x4.get_ofFn, SmallTensor.Float32.T4.get_const, SmallTensor.Float32.T4.get_ofFn, SmallTensor.Float32.T4x1.get_const, SmallTensor.Float32.T4x1.get_ofFn, SmallTensor.Float32.T4x2.get_const, SmallTensor.Float32.T4x2.get_ofFn, SmallTensor.Float32.T4x3.get_const, SmallTensor.Float32.T4x3.get_ofFn, SmallTensor.Float32.T4x4.get_const, SmallTensor.Float32.T4x4.get_ofFn, SmallTensor.Float32.T5.get_const, SmallTensor.Float32.T5.get_ofFn, SmallTensor.Float32.T6.get_const, SmallTensor.Float32.T6.get_ofFn, SmallTensor.Float32.T7.get_const, SmallTensor.Float32.T7.get_ofFn, SmallTensor.Float32.T8.get_const, SmallTensor.Float32.T8.get_ofFn, SmallTensor.Float32.T9.get_const, SmallTensor.Float32.T9.get_ofFn, SmallTensor.Float32.get_const, SmallTensor.Float32.get_ofFn
NumLean/SmallTensor/Internal/Scalars/Float64.lean
  defs/structures/instances (66): SmallTensor.Float64.T1.get, SmallTensor.Float64.T1.ofFn, SmallTensor.Float64.T10.get, SmallTensor.Float64.T10.ofFn, SmallTensor.Float64.T11.get, SmallTensor.Float64.T11.ofFn, SmallTensor.Float64.T12.get, SmallTensor.Float64.T12.ofFn, SmallTensor.Float64.T13.get, SmallTensor.Float64.T13.ofFn, SmallTensor.Float64.T14.get, SmallTensor.Float64.T14.ofFn, SmallTensor.Float64.T15.get, SmallTensor.Float64.T15.ofFn, SmallTensor.Float64.T16.get, SmallTensor.Float64.T16.ofFn, SmallTensor.Float64.T1x1.get, SmallTensor.Float64.T1x1.ofFn, SmallTensor.Float64.T1x2.get, SmallTensor.Float64.T1x2.ofFn, SmallTensor.Float64.T1x3.get, SmallTensor.Float64.T1x3.ofFn, SmallTensor.Float64.T1x4.get, SmallTensor.Float64.T1x4.ofFn, SmallTensor.Float64.T2.get, SmallTensor.Float64.T2.ofFn, SmallTensor.Float64.T2x1.get, SmallTensor.Float64.T2x1.ofFn, SmallTensor.Float64.T2x2.get, SmallTensor.Float64.T2x2.ofFn, SmallTensor.Float64.T2x3.get, SmallTensor.Float64.T2x3.ofFn, SmallTensor.Float64.T2x4.get, SmallTensor.Float64.T2x4.ofFn, SmallTensor.Float64.T3.get, SmallTensor.Float64.T3.ofFn, SmallTensor.Float64.T3x1.get, SmallTensor.Float64.T3x1.ofFn, SmallTensor.Float64.T3x2.get, SmallTensor.Float64.T3x2.ofFn, SmallTensor.Float64.T3x3.get, SmallTensor.Float64.T3x3.ofFn, SmallTensor.Float64.T3x4.get, SmallTensor.Float64.T3x4.ofFn, SmallTensor.Float64.T4.get, SmallTensor.Float64.T4.ofFn, SmallTensor.Float64.T4x1.get, SmallTensor.Float64.T4x1.ofFn, SmallTensor.Float64.T4x2.get, SmallTensor.Float64.T4x2.ofFn, SmallTensor.Float64.T4x3.get, SmallTensor.Float64.T4x3.ofFn, SmallTensor.Float64.T4x4.get, SmallTensor.Float64.T4x4.ofFn, SmallTensor.Float64.T5.get, SmallTensor.Float64.T5.ofFn, SmallTensor.Float64.T6.get, SmallTensor.Float64.T6.ofFn, SmallTensor.Float64.T7.get, SmallTensor.Float64.T7.ofFn, SmallTensor.Float64.T8.get, SmallTensor.Float64.T8.ofFn, SmallTensor.Float64.T9.get, SmallTensor.Float64.T9.ofFn, SmallTensor.Float64.get, SmallTensor.Float64.ofFn
  theorems (66): SmallTensor.Float64.T1.get_const, SmallTensor.Float64.T1.get_ofFn, SmallTensor.Float64.T10.get_const, SmallTensor.Float64.T10.get_ofFn, SmallTensor.Float64.T11.get_const, SmallTensor.Float64.T11.get_ofFn, SmallTensor.Float64.T12.get_const, SmallTensor.Float64.T12.get_ofFn, SmallTensor.Float64.T13.get_const, SmallTensor.Float64.T13.get_ofFn, SmallTensor.Float64.T14.get_const, SmallTensor.Float64.T14.get_ofFn, SmallTensor.Float64.T15.get_const, SmallTensor.Float64.T15.get_ofFn, SmallTensor.Float64.T16.get_const, SmallTensor.Float64.T16.get_ofFn, SmallTensor.Float64.T1x1.get_const, SmallTensor.Float64.T1x1.get_ofFn, SmallTensor.Float64.T1x2.get_const, SmallTensor.Float64.T1x2.get_ofFn, SmallTensor.Float64.T1x3.get_const, SmallTensor.Float64.T1x3.get_ofFn, SmallTensor.Float64.T1x4.get_const, SmallTensor.Float64.T1x4.get_ofFn, SmallTensor.Float64.T2.get_const, SmallTensor.Float64.T2.get_ofFn, SmallTensor.Float64.T2x1.get_const, SmallTensor.Float64.T2x1.get_ofFn, SmallTensor.Float64.T2x2.get_const, SmallTensor.Float64.T2x2.get_ofFn, SmallTensor.Float64.T2x3.get_const, SmallTensor.Float64.T2x3.get_ofFn, SmallTensor.Float64.T2x4.get_const, SmallTensor.Float64.T2x4.get_ofFn, SmallTensor.Float64.T3.get_const, SmallTensor.Float64.T3.get_ofFn, SmallTensor.Float64.T3x1.get_const, SmallTensor.Float64.T3x1.get_ofFn, SmallTensor.Float64.T3x2.get_const, SmallTensor.Float64.T3x2.get_ofFn, SmallTensor.Float64.T3x3.get_const, SmallTensor.Float64.T3x3.get_ofFn, SmallTensor.Float64.T3x4.get_const, SmallTensor.Float64.T3x4.get_ofFn, SmallTensor.Float64.T4.get_const, SmallTensor.Float64.T4.get_ofFn, SmallTensor.Float64.T4x1.get_const, SmallTensor.Float64.T4x1.get_ofFn, SmallTensor.Float64.T4x2.get_const, SmallTensor.Float64.T4x2.get_ofFn, SmallTensor.Float64.T4x3.get_const, SmallTensor.Float64.T4x3.get_ofFn, SmallTensor.Float64.T4x4.get_const, SmallTensor.Float64.T4x4.get_ofFn, SmallTensor.Float64.T5.get_const, SmallTensor.Float64.T5.get_ofFn, SmallTensor.Float64.T6.get_const, SmallTensor.Float64.T6.get_ofFn, SmallTensor.Float64.T7.get_const, SmallTensor.Float64.T7.get_ofFn, SmallTensor.Float64.T8.get_const, SmallTensor.Float64.T8.get_ofFn, SmallTensor.Float64.T9.get_const, SmallTensor.Float64.T9.get_ofFn, SmallTensor.Float64.get_const, SmallTensor.Float64.get_ofFn
NumLean/SmallTensor/Internal/Scalars/Real.lean
  defs/structures/instances (1): instSmallTensorOpsRealForallFinHTuple
NumLean/SmallTensor/LinAlg.lean
  defs/structures/instances (7): SmallTensor.ddot, SmallTensor.dot, SmallTensor.matMul, SmallTensor.matVecMul, SmallTensor.outer, SmallTensor.trace, SmallTensor.transpose
  theorems (2): SmallTensor.getElem_matMul, SmallTensor.getElem_matVecMul
NumLean/SmallTensor/LinAlgLemmas.lean
  theorems (9): SmallTensor.ddot_eq_sum, SmallTensor.ddot_eq_trace, SmallTensor.dot_eq_dotProduct, SmallTensor.dot_eq_sum, SmallTensor.getElem_matMul_eq_sum, SmallTensor.getElem_matVecMul_eq_sum, SmallTensor.matrixEquiv_mul, SmallTensor.matrixEquiv_mulVec, SmallTensor.trace_eq_trace
NumLean/SmallTensor/Map.lean
  defs/structures/instances (2): SmallTensor.map, SmallTensor.toReal
  theorems (5): SmallTensor.getElem_map, SmallTensor.getElem_toReal, SmallTensor.getElem_toReal_nat, SmallTensor.getElem_toReal_nat₂, SmallTensor.toReal_real
NumLean/SmallTensor/MapLemmas.lean
  theorems (6): SmallTensor.matrixEquiv_map, SmallTensor.toReal_cross, SmallTensor.toReal_det, SmallTensor.toReal_dot, SmallTensor.toReal_perm, SmallTensor.vecEquiv_map
NumLean/SmallTensor/Notation.lean
  defs/structures/instances (4): FinHTuple.toFin1, FinHTuple.toFin2, SmallTensor.ofFn1, SmallTensor.ofFn2
  theorems (5): FinHTuple.toFin1_eq_toFin, FinHTuple.toFin1_ix1, FinHTuple.toFin2_ix2, SmallTensor.getElem_ofFn1, SmallTensor.getElem_ofFn2
NumLean/SmallTensor/Ops.lean
  defs/structures/instances (5): SmallTensor.instAdd, SmallTensor.instNeg, SmallTensor.instSMul, SmallTensor.instSub, SmallTensor.set
  theorems (11): SmallTensor.flatIndex_eq_iff, SmallTensor.getElem_add, SmallTensor.getElem_neg, SmallTensor.getElem_set, SmallTensor.getElem_set_ix1, SmallTensor.getElem_set_ix2, SmallTensor.getElem_set_of_ne, SmallTensor.getElem_set_self, SmallTensor.getElem_smul, SmallTensor.getElem_sub, SmallTensor.getElem_zero
NumLean/SmallTensor/Perm.lean
  defs/structures/instances (1): SmallTensor.perm
  theorems (1): SmallTensor.perm_eq_permFn
NumLean/SmallTensor/RealSpec.lean
  defs/structures/instances (1): SmallTensor.toEuclidean
  theorems (19): SmallTensor.det_real, SmallTensor.dot_real, SmallTensor.inner_real, SmallTensor.isUnit_matrixEquiv_real, SmallTensor.matrixEquiv_inv_matMul_real, SmallTensor.matrixEquiv_inv_real, SmallTensor.matrixEquiv_matMul_inv_real, SmallTensor.matrixEquiv_mulVec_real, SmallTensor.matrixEquiv_mul_real, SmallTensor.norm_real, SmallTensor.perm_real, SmallTensor.rnorm_real, SmallTensor.toEuclidean_add, SmallTensor.toEuclidean_apply, SmallTensor.toEuclidean_neg, SmallTensor.toEuclidean_smul, SmallTensor.toEuclidean_sub, SmallTensor.toEuclidean_zero, SmallTensor.trace_real
NumLean/Tensor/Algebra/ViewProductsLemmas.lean
  theorems (5): Tensor.View.eval_id_comp_swap_linearize, Tensor.View.eval_id_linearize_prod, Tensor.View.getElem_viewGemmOutUnit_eq_sum, Tensor.View.getElem_viewGemmOut_eq_sum, Tensor.View.getElem_viewGemvOut_eq_sum
NumLean/Tensor/Append.lean
  theorems (6): Tensor.getElem_appendRows_castAdd, Tensor.getElem_appendRows_natAdd, Tensor.getElem_append_castAdd, Tensor.getElem_append_natAdd, Tensor.getElem_push_castSucc, Tensor.getElem_push_last
NumLean/Tensor/BasicLemmas.lean
  theorems (5): Tensor.atLayout_eq_getElem_toVector, Tensor.atLayout_id, Tensor.atLayout_id_ofFin, Tensor.getElem_nat_eq_getElem_toVector, Tensor.sum_id_atLayout
NumLean/Tensor/Convert.lean
  defs/structures/instances (1): Tensor.atLayout
  theorems (1): Tensor.atLayout_def
NumLean/Tensor/Internal/KernelEntries.lean
  theorems (2): Tensor.getElem_of_toVector_eq_tensorMap, Tensor.getElem_of_toVector_eq_tensorZip
NumLean/Tensor/Internal/ProductEntries.lean
  theorems (10): Tensor.getElem_flat_batchRowMajor_cast, Tensor.getElem_flat_colMajor_cast, Tensor.getElem_flat_rowMajor_cast, Tensor.getElem_flat_sharedRowMajor_cast, Tensor.getElem_gemmOut, Tensor.getElem_gemmOutUnit, Tensor.getElem_gemmOutUnit_eq_sum, Tensor.getElem_gemmOut_eq_sum, Tensor.getElem_gemvOut, Tensor.getElem_gemvOut_eq_sum
NumLean/Tensor/MapLemmas.lean
  theorems (4): Tensor.cmapMax_eq_foldl, Tensor.cmapSum_eq_foldl_fin, Tensor.mapMax_eq_foldl, Tensor.mapSum_eq_foldl_fin
NumLean/Tensor/MaxEntry.lean
  theorems (3): Tensor.maxEntry_eq_foldl, Tensor.minEntry_eq_foldl, Tensor.minEntry_eq_neg_foldl
NumLean/Tensor/Ragged.lean
  defs/structures/instances (1): Tensor.Ragged.segment
  theorems (3): Tensor.Ragged.segment_data, Tensor.Ragged.segment_layout, Tensor.Ragged.segment_layout_apply
NumLean/Tensor/Scatter.lean
  defs/structures/instances (2): Tensor.View.scatterAdd, Tensor.scatterAdd
NumLean/Tensor/Transpose.lean
  theorems (1): Tensor.index_mkView_swapLayout
```

</details>


<details>
<summary>(X) `Fin` is not a tensor index: 318 declarations</summary>

```
NumLean/Algorithms/LogSumExp.lean
  theorems (1): Tensor.toReal_foldl_add
NumLean/Index/HTuple.lean
  defs/structures/instances (4): HTuple.Index.equivFin, HTuple.Index.instFintype, HTuple.Index.ofFin, HTuple.Index.toFin
  theorems (1): HTuple.Index.toFin_ofFin
NumLean/Index/Idx.lean
  defs/structures/instances (3): Fin.toIdx, Idx.equivFin, Idx.toFin
NumLean/Index/IdxLemmas.lean
  theorems (7): Fin.toIdx_toFin, Fin.val_toIdx, Idx.equivFin_apply, Idx.equivFin_symm_apply, Idx.sum_eq_sum_fin, Idx.toFin_toIdx, Idx.val_toFin
NumLean/Index/Instances/Idx.lean
  defs/structures/instances (1): Idx.instIndexType
  theorems (2): Idx.indexType_toFin_val, Idx.val_fromFin
NumLean/Index/Instances/IndexType.lean
  defs/structures/instances (1): IndexType.instEmptyOfNatNat
  theorems (2): IndexType.fromFin_bool, IndexType.toFin_bool
NumLean/Index/Instances/Vector.lean
  defs/structures/instances (5): Vector.instLEElementwiseOrder, Vector.instLTColexOrder, Vector.instLTElementwiseOrder, Vector.instLTLexOrder, Vector.instPreorderElementwiseOrder
NumLean/Index/Internal/Pretty.lean
  defs/structures/instances (1): FinHTuple.Pretty.lines.isSingleRowMatrix
NumLean/Interface/ArrayType.lean
  defs/structures/instances (2): ArrayType.flatten, ArrayType.mk
NumLean/Interface/ArrayTypeLemmas.lean
  theorems (7): ArrayType.flatten_block_index, ArrayType.getElem_toArray_ofFnBlocks_default, ArrayType.get_ofFn, ArrayType.get_ofFnBlocks, ArrayType.size_ofFn, ArrayType.size_ofFnBlocks, ArrayType.toArray_size_ofFnBlocks_default
NumLean/Interface/Host/Internal/Array.lean
  defs/structures/instances (1): instArrayTypeArray
NumLean/Interface/Host/Internal/BufferTensorKernel.lean
  defs/structures/instances (1): instTensorKernelOpsBuffer
NumLean/Interface/Host/Internal/TensorKernel.lean
  defs/structures/instances (2): instComplexTensorKernelOpsOfArrayType, instTensorKernelOpsOfArrayType
NumLean/Kernel/ComplexExpr.lean
  defs/structures/instances (10): ComplexKernelExpr.eval, ComplexKernelExpr.param, ComplexKernelExpr.var, IsComplexKernel, IsComplexKernel₁, IsComplexKernel₂, IsRealKernel, IsRealKernel₁, RealKernelExpr.eval, RealKernelExpr.param
NumLean/Kernel/ComplexExprLemmas.lean
  theorems (30): ComplexKernelExpr.eval_add, ComplexKernelExpr.eval_conj, ComplexKernelExpr.eval_div, ComplexKernelExpr.eval_lit, ComplexKernelExpr.eval_make, ComplexKernelExpr.eval_mul, ComplexKernelExpr.eval_neg, ComplexKernelExpr.eval_param, ComplexKernelExpr.eval_sub, ComplexKernelExpr.eval_var, RealKernelExpr.eval_abs, RealKernelExpr.eval_add, RealKernelExpr.eval_cabs, RealKernelExpr.eval_cos, RealKernelExpr.eval_div, RealKernelExpr.eval_exp, RealKernelExpr.eval_im, RealKernelExpr.eval_lit, RealKernelExpr.eval_log, RealKernelExpr.eval_max, RealKernelExpr.eval_min, RealKernelExpr.eval_mul, RealKernelExpr.eval_neg, RealKernelExpr.eval_param, RealKernelExpr.eval_re, RealKernelExpr.eval_sin, RealKernelExpr.eval_sqrt, RealKernelExpr.eval_sub, isComplexKernel₁_iff, isRealKernel₁_iff
NumLean/Kernel/Expr.lean
  defs/structures/instances (6): IsKernel, IsKernel₁, IsKernel₂, KernelExpr.eval, KernelExpr.param, KernelExpr.var
NumLean/Kernel/ExprLemmas.lean
  theorems (18): KernelExpr.eval_abs, KernelExpr.eval_add, KernelExpr.eval_cos, KernelExpr.eval_div, KernelExpr.eval_exp, KernelExpr.eval_lit, KernelExpr.eval_log, KernelExpr.eval_max, KernelExpr.eval_min, KernelExpr.eval_mul, KernelExpr.eval_neg, KernelExpr.eval_param, KernelExpr.eval_sin, KernelExpr.eval_sqrt, KernelExpr.eval_sub, KernelExpr.eval_var, isKernel₁_iff, isKernel₂_iff
NumLean/Kernel/Internal/Compile/ComplexRules.lean
  theorems (24): ComplexKernelExpr.compile_add, ComplexKernelExpr.compile_conj, ComplexKernelExpr.compile_div, ComplexKernelExpr.compile_make, ComplexKernelExpr.compile_mul, ComplexKernelExpr.compile_neg, ComplexKernelExpr.compile_sub, ComplexKernelExpr.compile_var, RealKernelExpr.compile_abs, RealKernelExpr.compile_add, RealKernelExpr.compile_cabs, RealKernelExpr.compile_cos, RealKernelExpr.compile_div, RealKernelExpr.compile_exp, RealKernelExpr.compile_im, RealKernelExpr.compile_log, RealKernelExpr.compile_max, RealKernelExpr.compile_min, RealKernelExpr.compile_mul, RealKernelExpr.compile_neg, RealKernelExpr.compile_re, RealKernelExpr.compile_sin, RealKernelExpr.compile_sqrt, RealKernelExpr.compile_sub
NumLean/Kernel/Internal/Compile/Rules.lean
  theorems (14): KernelExpr.compile_abs, KernelExpr.compile_add, KernelExpr.compile_cos, KernelExpr.compile_div, KernelExpr.compile_exp, KernelExpr.compile_log, KernelExpr.compile_max, KernelExpr.compile_min, KernelExpr.compile_mul, KernelExpr.compile_neg, KernelExpr.compile_sin, KernelExpr.compile_sqrt, KernelExpr.compile_sub, KernelExpr.compile_var
NumLean/Loop/Internal/Filter.lean
  theorems (1): List.foldl_get_eq_foldl_filter_affectors_vector
NumLean/Loop/Range.lean
  defs/structures/instances (4): Fold.FinRangeView.fromFin, Fold.FinRangeView.mk, Fold.FinRangeView.ofEntries, Fold.FinRangeView.toFin
  theorems (2): Fold.FinRangeView.fold_eq_fin_foldl, Fold.FinRangeView.mem_fromFin
NumLean/Loop/RangeLemmas.lean
  defs/structures/instances (2): Fin.equivZeroRange, Fold.finViewNat
  theorems (7): Fold.FinRangeView.fold_eq_fin_prod, Fold.FinRangeView.fold_eq_fin_sum, Fold.FinRangeView.prod_entries_eq_fin_prod, Fold.FinRangeView.sum_entries_eq_fin_sum, Fold.FinRangeView.toFin_fromFin, Fold.fold_eq_fin_foldl_of_entries, Fold.fold_nat_eq_fin_foldl
NumLean/Rounding/Internal/IEEE/Binary.lean
  defs/structures/instances (1): IEEEBinary.mk
NumLean/Rounding/Internal/IEEE/RoundingFamily.lean
  theorems (2): IEEEBinary.cellIndex_eq, IEEEBinary.cellIndex_of_isNaN
NumLean/Rounding/Scalar.lean
  defs/structures/instances (1): LawfulRoundingROps.mk
NumLean/Rounding/ScalarLemmas.lean
  theorems (1): LawfulRoundingROps.cellIndex_eq_clamp_floor
NumLean/Scalar/Internal/Complex32/ComplexModel.lean
  defs/structures/instances (1): instComplexModelOpsFloat32BufferComplex32
NumLean/Scalar/Internal/Complex64/ComplexModel.lean
  defs/structures/instances (1): instComplexModelOpsFloat64BufferComplex64
NumLean/Scalar/Internal/FloatModel.lean
  defs/structures/instances (1): IEEEBinary.cellIndex
NumLean/Scalar/Internal/Real/RealModel.lean
  defs/structures/instances (1): instComplexModelOpsComplex
NumLean/Scalar/ROps.lean
  defs/structures/instances (2): LawfulROps.mk, ROps.mk
NumLean/Scalar/Real.lean
  defs/structures/instances (1): instROpsReal
NumLean/SmallTensor/Cross.lean
  defs/structures/instances (2): SmallTensor.cofactorFn, SmallTensor.swapFirstTwo
NumLean/SmallTensor/CrossLemmas.lean
  theorems (2): SmallTensor.cofactorFn_eq, SmallTensor.swapFirstTwo_eq
NumLean/SmallTensor/Det.lean
  defs/structures/instances (4): SmallTensor.detFn, SmallTensor.detStep, SmallTensor.detUnrolled, SmallTensor.succAboveNat
  theorems (6): SmallTensor.detStep_detFn, SmallTensor.detUnrolled_eq_detFn, SmallTensor.detUnrolled_four, SmallTensor.detUnrolled_three, SmallTensor.detUnrolled_two, SmallTensor.succAboveNat_eq
NumLean/SmallTensor/DetLemmas.lean
  theorems (2): SmallTensor.detFn_eq_det, SmallTensor.permFn_eq_permanent
NumLean/SmallTensor/Internal/AdaptiveFloatDet.lean
  theorems (7): AdaptiveFloat.altSum_spec, AdaptiveFloat.detFn_spec, AdaptiveFloat.laplaceFn_spec, AdaptiveFloat.laplaceTerm_spec, AdaptiveFloat.permFn_spec, AdaptiveFloat.signedFold_spec, AdaptiveFloat.sumAll_spec
NumLean/SmallTensor/Internal/HasFlatRepr.lean
  theorems (1): SmallTensor.flatIndex_unflatten
NumLean/SmallTensor/Internal/Sum.lean
  defs/structures/instances (2): SmallTensor.unrolledAltSum, SmallTensor.unrolledSum
  theorems (7): SmallTensor.unrolledAltSum_castSucc, SmallTensor.unrolledAltSum_eq_sum, SmallTensor.unrolledAltSum_eq_sum_of_le, SmallTensor.unrolledAltSum_induction, SmallTensor.unrolledSum_castSucc, SmallTensor.unrolledSum_eq_sum, SmallTensor.unrolledSum_eq_sum_of_le
NumLean/SmallTensor/Perm.lean
  defs/structures/instances (1): SmallTensor.permFn
  theorems (4): SmallTensor.permFn_add_two, SmallTensor.permFn_one, SmallTensor.permFn_zero, SmallTensor.unrolledAltSum_addAsSub
NumLean/Storage/Buffer.lean
  defs/structures/instances (1): Buffer.toArray
NumLean/Storage/BufferBuild.lean
  defs/structures/instances (11): Buffer.map, Buffer.mapIdxInPlace, Buffer.mapUIdxInPlace, Buffer.ofFn, Buffer.ofFnBlocks, Buffer.ofFnBlocksInPlace, Buffer.ofFnInPlace, Buffer.ofUFnInPlace, Buffer.replicateInPlace, Buffer.zipWith, Buffer.zipWithInPlace
NumLean/Storage/BufferBuildLemmas.lean
  theorems (15): Buffer.get_mapIdxInPlace, Buffer.get_ofFn, Buffer.get_ofFnBlocks, Buffer.get_ofFnBlocksInPlace, Buffer.get_ofFnBlocksInPlace_flatten, Buffer.get_ofFnInPlace, Buffer.size_mapIdxInPlace, Buffer.size_ofFn, Buffer.size_ofFnBlocks, Buffer.size_ofFnBlocksInPlace, Buffer.size_ofFnInPlace, Buffer.toArray_ofFn, Buffer.toArray_ofFnBlocks, Buffer.toArray_ofFnBlocksInPlace, Buffer.toArray_ofFnInPlace
NumLean/Storage/HasFlatRepr.lean
  defs/structures/instances (2): HasFlatRepr.instOfNatNat, HasFlatRepr.mk
NumLean/Storage/HasFlatRepr/Equiv.lean
  defs/structures/instances (1): HasFlatRepr.ofEquiv
NumLean/Storage/HasFlatRepr/Lawful.lean
  defs/structures/instances (1): HasFlatRepr.LawfulInner.mk
NumLean/Storage/HasFlatReprLemmas.lean
  theorems (2): HasFlatRepr.block_le_size_ofFn, HasFlatRepr.get_ofFn
NumLean/Storage/Internal/BufferBuild.lean
  defs/structures/instances (4): Buffer.ofFnBytes, Buffer.ofFnInPlaceCore, Buffer.ofFnInPlaceGen, Buffer.ofFnInPlaceGenImpl
  theorems (5): Buffer.get_ofFnBytes, Buffer.get_ofFnInPlaceGen, Buffer.ofFnBytes_congr, Buffer.ofFnInPlaceGen_ofByteArray, Buffer.size_ofFnInPlaceGen
NumLean/Storage/Internal/BufferBuildBlocks.lean
  defs/structures/instances (5): Buffer.ofFnBlocks.inner, Buffer.ofFnBlocks.loop, Buffer.ofFnBlocksBytes, Buffer.ofFnBlocksInPlaceCore, Buffer.ofFnBlocksInPlaceImpl
  theorems (10): Buffer.get_ofFnBlocksBytes, Buffer.ofFnBlocks.inner.induct_unfolding, Buffer.ofFnBlocks.loop.induct_unfolding, Buffer.ofFnBlocksBytes_congr, Buffer.read_ofFnBlocks_inner, Buffer.read_ofFnBlocks_inner_of_lt, Buffer.read_ofFnBlocks_loop, Buffer.size_ofFnBlocksBytes, Buffer.size_ofFnBlocks_inner, Buffer.size_ofFnBlocks_loop
NumLean/Storage/Internal/BufferBuildMap.lean
  defs/structures/instances (4): Buffer.mapIdxBytes, Buffer.mapIdxInPlaceCore, Buffer.mapIdxInPlaceGen, Buffer.mapIdxInPlaceGenImpl
  theorems (4): Buffer.get_mapIdxInPlaceGen, Buffer.mapIdxBytes_congr, Buffer.read_mapIdxBytes, Buffer.size_mapIdxInPlaceGen
NumLean/Storage/Internal/HasFlatReprDeriving.lean
  defs/structures/instances (1): HasFlatRepr.instUnit
NumLean/Storage/Internal/HasFlatReprProd.lean
  defs/structures/instances (4): HasFlatRepr.instProdHAddNat, HasFlatRepr.prodBlock, HasFlatRepr.prodFromVector, HasFlatRepr.prodOfFn
NumLean/Storage/Internal/OfFlatFn.lean
  defs/structures/instances (9): HasFlatRepr.ofFlatFn, HasFlatRepr.ofFlatFnWithGetSet, HasFlatRepr.ofFlatFnWithSet, HasFlatRepr.pushFlatFrom, HasFlatRepr.readFlat, HasFlatRepr.readFlatImpl, HasFlatRepr.writeFlat, HasFlatRepr.writeFlatImpl, HasFlatRepr.writeFlatLoop
  theorems (9): HasFlatRepr.get_pushFlatFrom_ge, HasFlatRepr.get_pushFlatFrom_lt, HasFlatRepr.get_writeFlat_of_mem, HasFlatRepr.get_writeFlat_of_not_mem, HasFlatRepr.pushFlatFrom_of_le, HasFlatRepr.pushFlatFrom_of_lt, HasFlatRepr.size_pushFlatFrom, HasFlatRepr.size_pushFlatFrom_aux, HasFlatRepr.size_writeFlat
NumLean/Storage/SetElem.lean
  defs/structures/instances (1): instSetElemFinValOfNat
  theorems (2): instLawfulSetElemFinValOfNat, setElem_fin
NumLean/Tensor/Bucket.lean
  theorems (1): Tensor.bucket?_eq_none_of_key_out_of_range
NumLean/Tensor/Internal/BucketCertificate.lean
  defs/structures/instances (6): Tensor.Bucketed.Certificate.mk, Tensor.Bucketed.LinearCertificate.mk, Tensor.Bucketed.Tables.mk, Tensor.Bucketed.decideCertificate, Tensor.Bucketed.decideLinearCertificate, Tensor.Bucketed.decideTables
  theorems (4): Tensor.Bucketed.LinearCertificate.offset_span_iff, Tensor.Bucketed.certificate_iff, Tensor.Bucketed.linearCertificate_iff, Tensor.Bucketed.tables_iff
NumLean/Tensor/Internal/BucketSort.lean
  defs/structures/instances (2): Tensor.KeysInRange, Tensor.decideKeysInRange
NumLean/Tensor/MaxEntry.lean
  theorems (1): Tensor.foldl_min_eq_neg_foldl_max
NumLean/Tensor/Ragged.lean
  defs/structures/instances (2): Tensor.OffsetsValid.mk, Tensor.decideOffsetsValid
  theorems (1): Tensor.offsetsValid_iff
NumLean/Tensor/Reshape.lean
  theorems (1): Tensor.instIndexTypeOfShapeLeafNatFin
```

</details>

### A.6 The scan script of section 3 (`/tmp/SimpCost.lean`, not part of the repository)

```lean
import NumLeanAll
open Lean Meta

/-! Cost of the simp normal form `x[i]`, `i : Int`, for `R^[n] := Tensor R (Idx 0 n)`.
Run: `lake env lean /tmp/SimpCost.lean` from the repository root. Writes `/tmp/simpcost/decls.tsv`
(one line per `NumLean` theorem or definition that is relevant to (a), (b) or (c): module, kind, name, simp, grind,
and the features) and prints the counts of section 3. -/

def userName (n : Name) : Name := (privateToUserName? n).getD n

/-- Auto-generated or internal names. -/
def skipped (env : Environment) (nm : Name) : Bool :=
  let u := userName nm
  let bad := ["rec", "recOn", "casesOn", "below", "brecOn", "binductionOn", "ibelow", "noConfusion",
    "noConfusionType", "injEq", "inj", "sizeOf_spec", "induct", "fun_cases", "eq_def", "ctorIdx",
    "ctorElim", "ctorElimType", "congr_simp"]
  u.isInternalDetail || isAuxRecursor env nm || isNoConfusion env nm || env.isProjectionFn nm ||
    u.components.any fun c => match c with
      | .str _ s => bad.contains s || s.startsWith "_" || s.startsWith "match_" ||
          s.startsWith "eq_" || s.startsWith "proof_"
      | _ => false

def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- All subterms of `e` whose head is the constant `c` (applied). -/
partial def appsOf (c : Name) (e : Expr) : Array Expr :=
  let here := if e.isApp && e.getAppFn.isConstOf c then #[e] else #[]
  match e with
  | .app f a => here ++ appsOf c f ++ appsOf c a
  | .lam _ t b _ | .forallE _ t b _ => appsOf c t ++ appsOf c b
  | .letE _ t v b _ => appsOf c t ++ appsOf c v ++ appsOf c b
  | .mdata _ b | .proj _ _ b => appsOf c b
  | _ => here

def containsConst (e : Expr) (c : Name) : Bool := (e.find? (·.isConstOf c)).isSome

/-- The container type `coll` of a `getElem` is a tensor-like type of `NumLean`. -/
def isTensorColl (coll : Expr) : Bool :=
  match coll.getAppFn with
  | .const c _ => match c.components with
    | `NumLean :: x :: _ => hasSub x.toString "Tensor" || hasSub x.toString "View"
    | _ => false
  | _ => false

def isSpecColl (coll : Expr) : Bool :=
  match coll.getAppFn with
  | .const c _ => [`Vector, `Array, `List, `ByteArray].contains c.getRoot
  | _ => false

/-- Kind of a raw index type: `fin`, `nat`, `int`, `idx`, `mach` (`Int64`, `Int32`, `USize`),
`htuple` (`FinHTuple`, `HTuple`), `prod`, `generic`. -/
partial def idxKind (t : Expr) : String :=
  if t.isAppOf ``Nat then "nat"
  else if t.isAppOf ``Int then "int"
  else if t.isAppOf ``Fin then "fin"
  else if t.isAppOf `NumLean.Idx || t.isAppOf `NumLean.IdxOf then "idx"
  else if t.isAppOf ``Int64 || t.isAppOf ``Int32 || t.isAppOf ``USize then "mach"
  else if t.isAppOf `NumLean.FinHTuple || t.isAppOf `NumLean.HTuple then "htuple"
  else if t.isAppOf ``Prod then
    s!"prod({idxKind t.appFn!.appArg!},{idxKind t.appArg!})"
  else "generic"

/-- The `getElem` reads of `e`: `(container kind, index kind)`, container kind `fin` (a tensor over `Fin`),
`idx` (over `Idx`), `generic`, `small`, `view`, `spec` (`Vector`, `Array`, ...). -/
def readsH (head : Name) (e : Expr) : Array (String × String) :=
  (appsOf head e).filterMap fun a =>
    let args := a.getAppArgs
    match args[0]?, args[1]? with
    | some coll, some idx =>
      if isSpecColl coll then some ("spec", idxKind idx)
      else if isTensorColl coll then
        let ck :=
          if coll.getAppFn.isConstOf `NumLean.SmallTensor || hasSub coll.getAppFn.constName!.toString "SmallTensor"
            then "small"
          else if hasSub coll.getAppFn.constName!.toString "View" then "view"
          else if containsConst coll `NumLean.IndexType.instFin || containsConst coll ``Fin then "fin"
          else if containsConst coll `NumLean.Idx then "idx"
          else "generic"
        some (ck, idxKind idx)
      else none
    | _, _ => none

def reads (e : Expr) := readsH ``GetElem.getElem e
def sets (e : Expr) := readsH `NumLean.SetElem.setElem e
def opts (e : Expr) := readsH `GetElem?.getElem? e ++ readsH `getElem! e

def finArith : List Name := [``Fin.cast, ``Fin.succ, ``Fin.castSucc, ``Fin.last, ``Fin.clamp, ``Fin.castAdd,
  ``Fin.natAdd, ``Fin.rev, ``Fin.pred, ``Fin.succAbove, ``Fin.cons, ``Fin.snoc, ``Fin.castLE, ``Fin.castLT,
  ``Fin.divNat, ``Fin.modNat, `finProdFinEquiv, ``Fin.add, ``Fin.sub, ``Fin.mul, ``Fin.ofNat]

/-- Natural-number `a % b` and truncating `a - b` with a non-numeral subtrahend. -/
def natModSub (e : Expr) : Bool × Bool :=
  let m := (appsOf ``HMod.hMod e).any fun a => a.getAppArgs[0]? == some (mkConst ``Nat)
  let s := (appsOf ``HSub.hSub e).any fun a =>
    a.getAppArgs[0]? == some (mkConst ``Nat) &&
      match a.getAppArgs[5]? with
      | some r => !(r.isAppOf ``OfNat.ofNat || r.isRawNatLit)
      | none => false
  (m, s)

def isTensVocab (us : Array Name) : Bool := us.any fun u => match u.components with
  | `NumLean :: c :: _ => hasSub c.toString "Tensor" ||
      ["IndexType", "UntypedIndex", "FinHTuple", "FinHTupleMap"].contains c.toString
  | _ => false

def groupOf (m : Name) : String :=
  let s := m.toString
  if hasSub s "NumLean.Tensor.Convert" then "Tensor/Convert"
  else if s == "NumLean.Tensor.Internal.Flat" then "Tensor/Internal/Flat"
  else if hasSub s "NumLean.Interface.Spec." then "Interface/Spec"
  else if s == "NumLean.Tensor.Internal.KernelEntries" || s == "NumLean.Tensor.Internal.ProductEntries" then
    "Tensor/Internal/Entries"
  else if ["NumLean.Interface.TensorKernel", "NumLean.Interface.ComplexTensorKernel",
      "NumLean.Interface.TensorAlgebra", "NumLean.Interface.TensorAlgebraLemmas",
      "NumLean.Interface.TensorScatter", "NumLean.Interface.TensorType"].contains s then "Interface/classes"
  else if hasSub s "NumLean.Interface.Host.Internal." then "Interface/Host/Internal"
  else ""

#eval show CoreM Unit from do
  let env ← getEnv
  let thms ← getSimpTheorems
  let gst := Grind.grindExt.getState env
  let mut out : Array String := #[]
  for (nm, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? nm | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`NumLean).isPrefixOf m do continue
    if (`NumLean.Mathlib).isPrefixOf m then continue
    if skipped env nm then continue
    let kind := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "thm" | .ctorInfo _ => "structure" | _ => "other"
    if kind == "other" then continue
    let ty := ci.type
    let tyCs := ty.getUsedConstants
    let valCs := match ci with | .defnInfo d => d.value.getUsedConstants | .thmInfo d => d.value.getUsedConstants | _ => #[]
    let simp := thms.isLemma (.decl nm)
    let grind := gst.ematch.contains (.decl nm)
    let rs := reads ty
    let rv := match ci with | .defnInfo d => reads d.value | _ => #[]
    let ss := sets ty ++ opts ty
    -- the tensor type itself, and the conversions to the flat specification, in the statement
    let tensT := tyCs.contains `NumLean.Tensor
    let toVec := tyCs.any fun u => [`NumLean.Tensor.toVector, `NumLean.Tensor.ofVector, `NumLean.Tensor.toArray,
      `NumLean.Tensor.ofArray, `NumLean.Tensor.flat, `NumLean.Tensor.ofFlat, `NumLean.Tensor.data,
      `NumLean.Tensor.flatEquiv, `NumLean.Tensor.equivFun].contains u
    let intCast := tyCs.contains ``Int.toNat
    let (md, sb) := natModSub ty
    let (mdv, sbv) := match ci with | .defnInfo d => natModSub d.value | _ => (false, false)
    let fa (cs : Array Name) := finArith.filter (cs.contains ·)
    let tens := isTensVocab tyCs
    let spec := tyCs.any fun u => [`Vector, `Array, `List, `ByteArray].contains u.getRoot
    let finVal := tyCs.contains ``Fin.val
    let g := groupOf m
    let fmt (xs : Array (String × String)) :=
      ";".intercalate (xs.toList.map fun (a, b) => s!"{a}@{b}").eraseDups
    let idxSide := hasSub (userName nm).toString "Idx"
    unless simp || grind || tens || g != "" do continue
    out := out.push <| "\t".intercalate [m.toString, kind, (userName nm).toString, toString simp, toString grind,
      fmt rs, fmt rv, ",".intercalate ((fa tyCs).map toString), ",".intercalate ((fa valCs).map toString),
      toString md, toString sb, toString mdv, toString sbv, toString tens, toString spec, toString finVal, g,
      toString idxSide, fmt ss, toString tensT, toString toVec, toString intCast]
  out := out.qsort (· < ·)
  IO.FS.createDirAll "/tmp/simpcost"
  IO.FS.writeFile "/tmp/simpcost/decls.tsv" ("\n".intercalate out.toList ++ "\n")
  IO.println s!"{out.size} lines written"
```

### A.7 The analysis of section 3 (`/tmp/simpcost/analyze.py`)

Run `python3 -I /tmp/simpcost/analyze.py` after the script of A.6 (it reads `/tmp/simpcost/decls.tsv`). It prints every number of section 3 except the numbers of (d), which are `git diff edd7fb8..HEAD --numstat -- NumLean/Tensor/BasicLemmas.lean` and a count of the `+theorem` lines of that diff per commit (`phase-1/s6` 5, `phase-2/s3` 2, `phase-2/s4` 19, `phase-2/s5` 2).

```python
import collections
rows = [l.rstrip('\n').split('\t') for l in open('/tmp/simpcost/decls.tsv') if l.strip()]
# columns: 0 module, 1 kind, 2 name, 3 simp, 4 grind, 5 getElem reads (type), 6 getElem reads (value), 7 Fin arithmetic in
# type, 8 in value/proof, 9 Nat `%` in type, 10 truncating Nat `-` in type, 11 `%` in value, 12 `-` in value, 13 tensor
# vocabulary, 14 Vector/Array/List in type, 15 Fin.val in type, 16 group of (c), 17 name has `Idx`, 18 setElem/getElem? in
# type, 19 `Tensor` in type, 20 toVector/flat/... in type, 21 Int.toNat in type
short = lambda s: s.replace('NumLean.', '')
def kinds(r): return {x for f in (5, 18) for x in r[f].split(';') if x}
print("declarations in the scan:", len(rows))
simp = [r for r in rows if r[1] == 'thm' and r[3] == 'true']
grind = [r for r in rows if r[1] == 'thm' and r[4] == 'true']
print("simp theorems:", len(simp), " grind theorems:", len(grind),
      " grind theorems with a getElem/setElem read:", len([r for r in grind if kinds(r)]))

print("\n== (a) simp lemmas that read or write a container at a Fin or raw Nat index")
tmpl = set("""getElem_int_eq_getElem_nat getElem_int64_eq_getElem_int_fin getElem_int32_eq_getElem_int_fin
getElem_usize_eq_getElem_nat setElem_int_eq_setElem_nat setElem_int64_eq_setElem_int_fin
setElem_int32_eq_setElem_int_fin setElem_usize_eq_setElem_nat getElem_ofFn_nat getElem_replicate_nat
getElem_setElem_nat_eq getElem_setElem_nat_ne""".split())
F = [r for r in simp if any(x.startswith('fin@') for x in kinds(r))]
Ft = [r for r in F if r[2].replace('NumLean.Tensor.', '') in tmpl]
Fr = [r for r in F if r not in Ft]
print("tensors over Fin: all", len(F), " already the template (Phases 1-2):", len(Ft), " to restate:", len(Fr))
for k, v in collections.Counter(short(r[0]) for r in Fr).most_common(): print("   ", v, k)
S = [r for r in simp if any(x.startswith('small@') for x in kinds(r))]
print("SmallTensor: ", len(S))
for k, v in collections.Counter(short(r[0]) for r in S).most_common(): print("   ", v, k)
G = [r for r in simp if any(x.startswith('generic@') for x in kinds(r))]
print("generic in the index type (unchanged):", len(G))
F2 = [r for r in rows if r[1] == 'thm' and r[3] != 'true' and
      any(x.startswith('fin@') and any(k in x for k in ('nat', 'fin', 'htuple')) for x in kinds(r))]
print("not simp, tensors over Fin read at Fin/Nat/FinHTuple:", len(F2))
for k, v in collections.Counter(short(r[0]) for r in F2).most_common(): print("   ", v, k)

print("\n== (b) Fin arithmetic")
shift = {'succ', 'castSucc', 'castAdd', 'natAdd', 'last', 'clamp', 'succAbove', 'rev', 'pred', 'cons', 'snoc',
         'castLE', 'castLT', 'add', 'sub', 'mul', 'ofNat'}
resh = {'cast', 'finProdFinEquiv', 'divNat', 'modNat', 'mod'}
U = [r for r in rows if r[13] == 'true' and r[17] == 'false']
def feats(r):
    st = {x.split('.')[-1] for x in r[7].split(',') if x}
    if r[9] == 'true': st.add('mod')
    bo = {x.split('.')[-1] for x in r[8].split(',') if x}
    if r[11] == 'true': bo.add('mod')
    return st, bo, r[12] == 'true'
cat = collections.defaultdict(list)
for r in U:
    st, bo, nsb = feats(r)
    if st: cat['statement'].append(r)
    elif r[1] != 'thm' and (bo or nsb): cat['body'].append(r)
    elif r[1] == 'thm' and bo: cat['proof only'].append(r)
print("tensor declarations scanned:", len(U), " with Fin arithmetic:", sum(len(v) for v in cat.values()))
def kind(fs):
    a, b = bool(fs & shift), bool(fs & resh)
    return 'shift+reshape' if a and b else 'shift' if a else 'reshape' if b else 'truncating Nat subtraction only'
for k, v in cat.items():
    c = collections.Counter(kind(feats(r)[0] if k == 'statement' else feats(r)[1]) for r in v)
    print(" ", k, len(v), dict(c))
print("statement-level per file:", collections.Counter(short(r[0]) for r in cat['statement']).most_common())
print("truncating Nat `-` with a non-numeral subtrahend in a statement:", len([r for r in U if r[10] == 'true']))
print("                                                  in a definition body:", [short(r[2]) for r in U if r[12] == 'true'])

print("\n== (c) boundary lemmas")
for g in ['Tensor/Convert', 'Tensor/Internal/Flat', 'Interface/Spec', 'Tensor/Internal/Entries', 'Interface/classes',
          'Interface/Host/Internal']:
    Sg = [r for r in rows if r[16] == g]
    T = [r for r in Sg if r[1] == 'thm']
    bnd = [r for r in T if r[19] == 'true' and r[14] == 'true']
    tv = [r for r in T if r[20] == 'true']
    carry = [r for r in T if any(x.split('@')[0] in ('fin', 'generic', 'small') for x in kinds(r)) and
             (any(x.startswith('spec@') for x in kinds(r)) or r[15] == 'true' or r[21] == 'true')]
    print(f"{g:28} decls {len(Sg):4} theorems {len(T):3} | Tensor and Vector/Array in one statement {len(bnd):3} | "
          f"mentions toVector/flat/data {len(tv):3} | statement with an index meeting a Nat position {len(carry):2}")
extra = [r for r in rows if r[1] == 'thm' and not r[16] and 'toVector' in r[2]]
print("toVector lemmas outside those modules:", [short(r[2]) for r in extra])
```

### A.8 The downstream scan of section 4

Extract and scan (read only; the extraction writes under `/tmp/ds`, not in the repositories):

```
for r in SciLean SciLeanFEM SciLeanFMM SciLeanAMR NumLeanSparse NumLeanOpenCL; do
  mkdir -p /tmp/ds/$r
  git -C ~/scilean/$r archive HEAD -- '*.lean' | tar -x -C /tmp/ds/$r
  (cd /tmp/ds && python3 -I scan.py $r --dump /tmp/ds/$r.tsv)       # counts; the TSV has category, file, line, text
done
python3 -I /tmp/ds/report.py                                          # the table of 4.3 and the files of 4.5
python3 -I /tmp/ds/sample.py <repo>                                   # the sample of 4.4
```

`scan.py`:

```python
#!/usr/bin/env python3
"""Downstream counts of Fin-as-tensor-index sites (a), raw Nat indexing sites (b) and Idx/UntypedIndex uses (c).
Usage: python3 -I scan.py <dir-with-extracted-lean-files> [--dump out.tsv]
The directory is `git -C ~/scilean/<repo> archive HEAD -- '*.lean' | tar -x -C <dir>`: the tracked files of HEAD."""
import os, re, sys, collections

def strip_comments(src):
    """Blank out block comments (nested), doc comments, `--` line comments and strings, keeping line numbers."""
    out = []; i = 0; n = len(src); depth = 0; in_str = False
    while i < n:
        c = src[i]
        if depth == 0 and not in_str and src.startswith('/-', i):
            depth = 1; out.append('  '); i += 2; continue
        if depth > 0:
            if src.startswith('/-', i): depth += 1; out.append('  '); i += 2; continue
            if src.startswith('-/', i): depth -= 1; out.append('  '); i += 2; continue
            out.append('\n' if c == '\n' else ' '); i += 1; continue
        if not in_str and src.startswith('--', i):
            j = src.find('\n', i); j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j; continue
        if c == '"' and (i == 0 or src[i - 1] != '\\'):
            in_str = not in_str; out.append(' '); i += 1; continue
        if in_str and c != '\n':
            out.append(' '); i += 1; continue
        out.append(c); i += 1
    return ''.join(out)

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|partial|unsafe|nonrec)\s+)*'
                  r'(?:def|theorem|lemma|example|instance|abbrev|structure|class|inductive|opaque|macro|syntax|elab|notation)\b')

def chunks(lines):
    starts = [i for i, l in enumerate(lines) if DECL.match(l)]
    return [(s, (starts[k + 1] if k + 1 < len(starts) else len(lines))) for k, s in enumerate(starts)]

def type_vars(text):
    """identifiers bound as types or index types in `text`: `{I J : Type*}`, `[IndexType I n]`."""
    t = set()
    for m in re.finditer(r'((?:[\w\']+\s+)*[\w\']+)\s*:\s*(?:Type|Sort)\b', text):
        t |= set(m.group(1).split())
    for m in re.finditer(r'(?:IndexType|TensorIndexType|TensorIndexTypeOfRank|UntypedIndex)\s+([\w\']+)', text):
        t.add(m.group(1))
    return t

def split_top(s, sep=','):
    parts, depth, cur = [], 0, ''
    for ch in s:
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        if ch == sep and depth == 0: parts.append(cur); cur = ''
        else: cur += ch
    parts.append(cur)
    return [p.strip() for p in parts]

def classify_ty(ty):
    ty = ty.strip().lstrip('(').strip()
    if re.match(r'(ℕ|Nat)\b', ty): return 'nat'
    if re.match(r'Fin\b', ty): return 'fin'
    if re.match(r'(Int64|Int32|UInt64|UInt32)\b', ty): return 'mach'
    if re.match(r'(ℤ|Int)\b', ty): return 'int'
    if re.match(r'USize\b', ty): return 'usize'
    if re.match(r'Idx\w*\b', ty): return 'idx'
    if '^[' in ty or re.search(r'\b(Tensor|SmallTensor)\b', ty): return 'tensor'
    if re.search(r'\b(Array|Vector|List|ByteArray|Buffer|Subarray)\b', ty): return 'other-container'
    return 'other'

def resolve(v, env):
    """class of identifier `v` from its last binding `v : T` in `env` (the `variable` lines and the declaration so far)."""
    m = re.search(r'(?<![\w.\'])(?:[\w\']+\s+)*' + re.escape(v) + r'(?![\w\'])(?:\s+[\w\']+)*\s*:\s*([^,)\]}\n:=]+)', env)
    return classify_ty(m.group(1)) if m else None

LIT = re.compile(r'^\d+$')
def classify_index_comp(e, env):
    e = e.strip()
    if not e: return 'other'
    if LIT.match(e): return 'lit'
    if e.startswith('(') and e.endswith(')') and ',' in e[1:-1]:      # a tuple index `(i, j)`: classify the components
        cs = [classify_index_comp(c, env) for c in split_top(e[1:-1])]
        return 'fin' if all(c == 'fin' for c in cs) else 'unresolved'
    if re.search(r'·', e): return 'unresolved'                          # `x[·]`: a function, the index is not visible
    if re.search(r'\.(val|toNat|toNatClampNeg)\b|↑|\(\s*[\w\' ]+\s*:\s*(ℕ|Nat)\s*\)|\bFin\.val\b', e): return 'nat-cast'
    m = re.fullmatch(r'([A-Za-z_][\w\']*)\.1', e)
    if m and resolve(m.group(1), env) == 'fin': return 'nat-cast'
    if re.search(r'\bIdx\b|\.toIdx\b', e): return 'idx'
    ids = re.findall(r'(?<![\w.\'])[A-Za-z_][\w\']*', e)
    ids = [x for x in ids if x not in ('fun', 'if', 'then', 'else', 'min', 'max', 'by')]
    if re.search(r'[\w\']\s+[\w\'(]', e) and not re.fullmatch(r'[\w\'\s+\-*/%()]+', e): return 'unresolved'
    for x in ids:
        c = resolve(x, env)
        if c in ('nat', 'fin', 'int', 'usize', 'mach', 'idx'): return c
    if not ids: return 'lit'
    return 'unresolved'

def tensor_args_kind(args, tvars):
    kinds = []
    for a in split_top(args):
        a = a.strip()
        if re.match(r'^\[', a): kinds.append('nested')
        elif re.match(r'^Idx\w*\b', a): kinds.append('idx')
        elif re.match(r'^Fin\b', a): kinds.append('fin')
        elif re.match(r'^[\w\']+$', a) and a in tvars: kinds.append('generic')
        elif a in ('Unit', 'Bool'): kinds.append('generic')
        else: kinds.append('size')
    return kinds

IDXB = re.compile(r'(?<![\w.])([\w\'.]+|\))\[')   # base before `[`, no space
def find_brackets(line):
    """`base[...]` subscripts on one line: (col, base, inner)."""
    for m in IDXB.finditer(line):
        base = m.group(1); b = m.end() - 1
        if m.start() > 0 and line[m.start() - 1] in '!#@⊞': continue
        if base in ('h', 'hp', 'fun'): continue
        depth = 0; j = b
        while j < len(line):
            if line[j] == '[': depth += 1
            elif line[j] == ']':
                depth -= 1
                if depth == 0: break
            j += 1
        if j >= len(line): continue
        yield m.start(1), base, line[b + 1:j], line[j + 1:j + 2]

# after `X^[n]` a term argument (`f^[n] x`, `f^[n] (x)`) means `Nat.iterate`, not a tensor type
TERM_START = re.compile(r'^\s+(?!(?:then|else|in|with|where|from|at|using|by|deriving|extends|fun|do|if)\b)[A-Za-z0-9_(⟨]')
def scan_file(path, rel, rec):
    src = open(path, encoding='utf-8').read()
    lines = strip_comments(src).split('\n')
    vtext = ''
    for i, l in enumerate(lines):
        if l.startswith('variable'):
            j = i; blk = l
            while j + 1 < len(lines) and lines[j + 1].startswith(' ') and lines[j + 1].strip(): j += 1; blk += ' ' + lines[j]
            vtext += ' ' + blk
    tv_file = type_vars(vtext)
    for (s, e) in chunks(lines):
        tvars = tv_file | type_vars('\n'.join(lines[s:e]))
        for ln in range(s, e):
            line = lines[ln]
            env = vtext + '\n' + '\n'.join(lines[s:ln + 1])
            # ---- (a1) `X^[args]` tensor types with a size argument
            for m in re.finditer(r'\^\[', line):
                k = m.start(); depth = 0; j = k + 1
                while j < len(line):
                    if line[j] == '[': depth += 1
                    elif line[j] == ']':
                        depth -= 1
                        if depth == 0: break
                    j += 1
                if j >= len(line) or k == 0: continue
                left = line[k - 1]
                if not (left.isalnum() or left in ')ℝℂ_\'' or left in '₀₁₂₃'): continue
                if TERM_START.match(line[j + 1:]): rec('a1-iterate-fp', rel, ln, line); continue
                kinds = tensor_args_kind(line[k + 2:j], tvars)
                if 'idx' in kinds and 'size' not in kinds and 'fin' not in kinds: rec('c-idx-type', rel, ln, line)
                elif 'size' in kinds or 'fin' in kinds: rec('a1', rel, ln, line)
                else: rec('a1-generic', rel, ln, line)
            # ---- (a2)-(a4)
            for m in re.finditer(r'\bTensor\s+(?:[\w.\']+|\([^()]*\))\s+\(?Fin\b', line): rec('a2', rel, ln, line)
            for m in re.finditer(r'\b(?:Small|S)Tensor\s+[\w.\']+\s+h\(', line): rec('a3', rel, ln, line)   # `STensor`: the name in the NumLean revision FMM pins
            for m in re.finditer(r'\bFinHTuple\b', line): rec('a3-finhtuple', rel, ln, line)
            for m in re.finditer(r'⊞\s*\(?\s*(?:[\w\']+\s+)+:\s*Fin\b', line): rec('a4-grid', rel, ln, line)
            for m in re.finditer(r'\bTensor\.ofFn\s+(?:fun|λ)\s+\(?(?:[\w\']+\s+)+:\s*Fin\b', line): rec('a4-ofFn', rel, ln, line)
            for m in re.finditer(r'∑\s+\(?([\w\']+(?:\s+[\w\']+)*)\s*:\s*Fin\b', line):
                body = ' '.join(lines[ln:ln + 3])[m.end():]
                if any(re.search(r'\[[^\]]*\b' + re.escape(v) + r'\b[^\]]*\]', body) for v in m.group(1).split()): rec('a4-sum', rel, ln, line)
            # ---- subscripts
            for col, base, inner, nxt in find_brackets(line):
                if not re.match(r'^[\w\'.]+$', base) and base != ')': continue
                if nxt in '!?': rec('sub-bang', rel, ln, line); continue   # `a[i]!`, `a[i]?`: Array/List/Vector reads
                if inner.strip() == '' or re.match(r'^\s*(ℝ|ℂ|Float|Float32|Float64|Complex\w*|[A-Z]\w*)\s*$', inner): continue
                comps = split_top(inner)
                if any(re.search(r'[:…]|\.\.|&', c) for c in comps): continue
                cls = [classify_index_comp(c, env) for c in comps]
                bcls = None
                if re.match(r'^[A-Za-z_][\w\']*$', base): bcls = resolve(base, env)
                elif base.endswith('.flat'): bcls = 'flat'
                elif base.endswith(('.data', '.toArray', '.toVector')): bcls = 'spec'
                if bcls in ('other-container', 'spec'): rec('sub-other-container', rel, ln, line); continue
                if bcls == 'flat' or 'usize' in cls: rec('b-flat', rel, ln, line); continue
                if bcls == 'tensor' and any(c in ('idx', 'int', 'mach') for c in cls): rec('c-idx-read', rel, ln, line); continue
                if all(c == 'fin' for c in cls): rec('a5-fin-read' if bcls == 'tensor' else 'a5-fin-read-unres', rel, ln, line); continue
                if any(c in ('lit', 'nat-cast', 'nat') for c in cls):
                    rec('b-nat' if bcls == 'tensor' else 'b-nat-unres', rel, ln, line); continue
                rec('sub-unresolved', rel, ln, line)
            for m in re.finditer(r'\buget\b|\.flat\b|\bBuffer\.(?:get|set|uget|uset)\w*|\.getNat!?(?![\w!])|\bArrayType\.(?:get|set)\b', line):
                if re.search(r'\b(?:simp|simp only|simpa|dsimp|rw|erw|rewrite|unfold|simp_all|aesop|grind)\b[^\n]*\[[^\]]*$', line[:m.start()]): continue
                if re.match(r'\s*(theorem|lemma)\b', line) and m.start() < line.find(':'): continue   # a lemma name
                rec('b-flat-api', rel, ln, line)
            for m in re.finditer(r'(?<![\w.])getElem\s', line):
                if line.lstrip().startswith('getElem') and ':=' in line: continue          # an instance field
                rec('b-getElem-call', rel, ln, line)
            for m in re.finditer(r'\bUntypedIndex\b|\bdom_equiv\b', line): rec('c-untyped', rel, ln, line)
            for m in re.finditer(r'(?<![\w.])(?:NumLean\.)?(?:Idx|IdxOf|Idx64|Idx32)\b', line): rec('c-idx-use', rel, ln, line)

def main():
    root = sys.argv[1]
    sites = collections.defaultdict(list)
    def rec(cat, rel, ln, line): sites[cat].append((rel, ln + 1, line.strip()))
    files = 0
    for dp, dn, fn in os.walk(root):
        for f in sorted(fn):
            if f.endswith('.lean'):
                p = os.path.join(dp, f); files += 1
                scan_file(p, os.path.relpath(p, root), rec)
    if '--dump' in sys.argv:
        with open(sys.argv[sys.argv.index('--dump') + 1], 'w') as o:
            for cat, l in sorted(sites.items()):
                for rel, ln, line in sorted(l): o.write(f'{cat}\t{rel}\t{ln}\t{line}\n')
    return files, sites

if __name__ == '__main__':
    files, sites = main()
    print('files', files)
    for cat in sorted(sites):
        print(f'{cat:24} sites {len(sites[cat]):6} files {len({r for r, _, _ in sites[cat]}):4}')
```

`report.py`:

```python
import collections, subprocess, os
REPOS = ['SciLean', 'SciLeanFEM', 'SciLeanFMM', 'SciLeanAMR', 'NumLeanSparse', 'NumLeanOpenCL']
A = ['a1', 'a2', 'a3', 'a3-finhtuple', 'a4-grid', 'a4-ofFn', 'a4-sum', 'a5-fin-read']
AU = ['a5-fin-read-unres', 'sub-unresolved']
B = ['b-nat', 'b-nat-unres', 'b-flat', 'b-flat-api', 'b-getElem-call']
C = ['c-untyped', 'c-idx-use', 'c-idx-type', 'c-idx-read']
def load(r): return [l.rstrip('\n').split('\t') for l in open(f'/tmp/ds/{r}.tsv')]
def agg(rows, cats):
    s = [r for r in rows if r[0] in cats]
    return len(s), len({r[1] for r in s})
print('| repo | A sites/files | by kind (a1 a2 a3 a4 a5) | unresolved subscripts | B sites/files | by kind (nat, nat?, flat, getElem) | C |')
for r in REPOS:
    rows = load(r)
    a = agg(rows, A); au = agg(rows, AU); b = agg(rows, B); c = agg(rows, C)
    ak = [len([x for x in rows if x[0] in k]) for k in (['a1'], ['a2'], ['a3', 'a3-finhtuple'], ['a4-grid', 'a4-ofFn', 'a4-sum'], ['a5-fin-read'])]
    bk = [len([x for x in rows if x[0] in k]) for k in (['b-nat'], ['b-nat-unres'], ['b-flat', 'b-flat-api'], ['b-getElem-call'])]
    gen = len([x for x in rows if x[0] == 'a1-generic'])
    print(r, 'A', a, ak, 'generic R^[I]', gen, 'unres', au, 'B', b, bk, 'C', c)
    for name, cats in (('A+AU', A + ['a5-fin-read-unres']), ('B', B)):
        cnt = collections.Counter(x[1] for x in rows if x[0] in cats)
        print('   top', name, cnt.most_common(5))
```

`sample.py` (the seed is `<repo>-<group>-4`):

```python
import random, sys
GROUPS = {'A': ['a1','a2','a3','a3-finhtuple','a4-grid','a4-ofFn','a4-sum','a5-fin-read'],
          'B': ['b-nat','b-nat-unres','b-flat','b-flat-api','b-getElem-call'],
          'AU': ['a5-fin-read-unres'], 'U': ['sub-unresolved']}
SIZE = {'A': 20, 'B': 20, 'AU': 10, 'U': 10}
repo = sys.argv[1]
rows = [l.rstrip('\n').split('\t') for l in open(f'/tmp/ds/{repo}.tsv')]
for g, cats in GROUPS.items():
    pool = sorted(r for r in rows if r[0] in cats)
    rng = random.Random(f'{repo}-{g}-4')
    pick = rng.sample(pool, min(SIZE[g], len(pool)))
    print(f'#### {repo} {g} (pool {len(pool)})')
    for k, r in enumerate(sorted(pick)):
        print(f'{g}{k:02d} [{r[0]}] {r[1].split("/")[-1]}:{r[2]} | {r[3][:150]}')
```

### A.9 The counts of section 5

The declaration counts of 5.3 are `grep -nE "^(theorem|def|instance|@\[csimp\] theorem)"` on the five files, filtered by `int64|int32|64|32` in the name (each pair is the `64` copy and its `32` copy). The NumLeanSparse counts of 5.5 are from `sparse_count.py` (it reads the tracked files at `HEAD`, extracted as in A.8, and uses `scan.py` of A.8 for the comment stripping and the declaration chunks):

```python
import os, re, sys, collections, importlib.util
spec = importlib.util.spec_from_file_location('scan', '/tmp/ds/scan.py'); scan = importlib.util.module_from_spec(spec); spec.loader.exec_module(scan)
root = '/tmp/ds/NumLeanSparse'      # git -C ~/scilean/NumLeanSparse archive HEAD -- '*.lean' | tar -x -C /tmp/ds/NumLeanSparse
TOK = collections.OrderedDict([
 ('IndexInteger (class and instance binders)', r'\bIndexInteger\b(?!\.)'),
 ('IndexInteger.<field or lemma>', r'\bIndexInteger\.\w+'),
 ('toNat', r'(?<![\w.])toNat\b|\.toNat\b'),
 ('ofNat (IndexInteger.ofNat)', r'(?<![\w.])ofNat\b|IndexInteger\.ofNat\b'),
 ('ofNatUSize', r'\bofNatUSize\b'),
 ('toUSize', r'\btoUSize\b|\.toUSize\b'),
 ('UInt32', r'\bUInt32\b'), ('UInt64', r'\bUInt64\b'),
 ('USize', r'\bUSize\b'), ('Nat.toUInt32/toUInt64', r'\.toUInt(32|64)\b|Nat\.toUInt(32|64)\b'),
])
FIELDS = ['lt_iff_toNat_lt','le_iff_toNat_le','toNat_inj','toNat_ofNat','toNat_lt_of_toNat_ofNat_ne','toUSize_eq',
          'toNat_ofNatUSize','toNat_uget','uget_ofUFn','uget_push','toNat_toUSize','toNat_ofNat_uint64','toNat_ofNat_nat',
          'toNat_ofNatUSize_uint32','toNat_ofNatUSize_uint64','toNat_ofNatUSize_nat','size_ofUFn','size_push']
sites = collections.defaultdict(lambda: [0, set()])
decls = collections.defaultdict(set)
alldecls = 0; declfiles = set(); fields = collections.Counter(); fieldfiles = collections.defaultdict(set)
files = 0; lines = 0
for dp, dn, fn in os.walk(root):
    for f in sorted(fn):
        if not f.endswith('.lean'): continue
        p = os.path.join(dp, f); rel = os.path.relpath(p, root); files += 1
        code = scan.strip_comments(open(p, encoding='utf-8').read()); L = code.split('\n'); lines += len(L)
        for name, rx in TOK.items():
            n = len(re.findall(rx, code))
            if n: sites[name][0] += n; sites[name][1].add(rel)
        for fld in FIELDS:
            n = len(re.findall(r'(?<![\w])' + fld + r'(?![\w])', code))
            if n: fields[fld] += n; fieldfiles[fld].add(rel)
        for (s, e) in scan.chunks(L):
            alldecls += 1
            txt = '\n'.join(L[s:e])
            for name, rx in TOK.items():
                if re.search(rx, txt): decls[name].add((rel, s))
            if re.search(r'\bIndexInteger\b', txt): declfiles.add(rel)
print('files', files, 'declarations (chunks)', alldecls)
for name in TOK: print(f'{name:45} sites {sites[name][0]:5} files {len(sites[name][1]):3} declarations {len(decls[name]):4}')
print('declarations that mention IndexInteger:', len(decls['IndexInteger (class and instance binders)'] | decls['IndexInteger.<field or lemma>']),
      'in', len(declfiles), 'files')
print('fields and lemmas of IndexInteger by use:')
for fld in FIELDS: print(f'   {fld:34} uses {fields[fld]:4} files {len(fieldfiles[fld]):3}')
```
