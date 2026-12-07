/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.Internal.Ger

/-!
# The rank-one update: what it computes

The theorems about `gerGathered`, `gerByRows` and `gerByEntry` (`Ops/Ger.lean`), in the namespace `Ops.Lemmas`,
proved in `Ops/Internal/Ger.lean`:

* `getElem_gerGathered`: **every entry of the result, in every model, in the form of NumLean's
  `getElem_tensorGer`** with the fused product: inside the range of the layout of `A` the fused
  `(alpha * x[xmap i]) * y[ymap j] + A[idx]` for the index `(i, j)` that goes to `idx`, outside it `A[idx]`;
* **`gerByRows_eq`, `gerByEntry_eq`**: `gerByRows` and `gerByEntry` are `gerGathered`, in every model and through
  any `KernelOps` (bit for bit on floats); `gerByEntry_eq_gerByRows`;
* `gerRowsMat_eq`, `gerColsMat_eq`, `gerByRowsMat_eq`, `gerByEntryMat_eq`: for a matrix, every one launch is
  `gerGathered`;
* `gerGathered_eq_tensorGer`, `gerByRows_eq_tensorGer`, `gerByEntry_eq_tensorGer`: **over `ℝ` they are NumLean's
  `tensorGer`**, for layouts of any rank;
* `ger_posA`, `ger_posA_inj`, `gerCols_dest_inj`, `gerByEntry_dest_inj` (in
  `Ops/Ger.lean`): the positions the launches compute, and their independence.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

open Classical in
/-- **Every entry of `gerGathered`, in the form of NumLean's `getElem_tensorGer`**: inside the range of the layout
of `A` the fused `(alpha * x[xmap i]) * y[ymap j] + A[idx]` for the index `(i, j)` that goes to `idx`, outside it
`A[idx]`. -/
theorem getElem_gerGathered {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective)
    (idx : Nat) (hidx : idx < an) :
    (gerGathered alpha x xmap y ymap A amap ha)[idx]
      = if h : idx ∈ amap.rangeNat then
          ROps.fma
            (alpha * x[xmap (FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx h)).1.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
              (FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx h)).1.isLt))
            (y[ymap (FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx h)).2.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
              (FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx h)).2.isLt))
            A[idx]
        else A[idx] :=
  Internal.getElem_gerGathered alpha x xmap y ymap A amap ha idx hidx

/-- **The launch by rows is `gerGathered`** for a matrix: the same entries, in every model. -/
theorem gerRowsMat_eq {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) :
    gerRowsMat alpha x xmap y ymap A amap ha = gerGathered alpha x xmap y ymap A amap ha :=
  Internal.gerRowsMat_eq alpha x xmap y ymap A amap ha

/-- **The launch by columns is `gerGathered`** for a matrix: the same entries, in every model. -/
theorem gerColsMat_eq {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) :
    gerColsMat alpha x xmap y ymap A amap ha = gerGathered alpha x xmap y ymap A amap ha :=
  Internal.gerColsMat_eq alpha x xmap y ymap A amap ha

/-- **The launch of a matrix, by rows or by columns, is `gerGathered`.** -/
theorem gerByRowsMat_eq {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) :
    gerByRowsMat alpha x xmap y ymap A amap ha = gerGathered alpha x xmap y ymap A amap ha :=
  Internal.gerByRowsMat_eq alpha x xmap y ymap A amap ha

/-- **The launch over the entries of a matrix is `gerGathered`**: the same entries, in every model. -/
theorem gerByEntryMat_eq {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn))
    (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) :
    gerByEntryMat alpha x xmap y ymap A amap ha = gerGathered alpha x xmap y ymap A amap ha :=
  Internal.gerByEntryMat_eq alpha x xmap y ymap A amap ha

/-- **`gerByRows` is `gerGathered`**, in every model and through any `KernelOps`: for a matrix the one launch
stores what the gathers and the launch of `gerN` store. So the theorems about `gerGathered` hold for it. -/
theorem gerByRows_eq {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerByRows alpha x xmap y ymap A amap ha = gerGathered alpha x xmap y ymap A amap ha :=
  Internal.gerByRows_eq alpha x xmap y ymap A amap ha

/-- **`gerByEntry` is `gerGathered`**, in every model and through any `KernelOps`: for a matrix the one launch
over the entries stores what the gathers and the launch of `gerN` store. So the theorems about `gerGathered` hold
for it. -/
theorem gerByEntry_eq {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerByEntry alpha x xmap y ymap A amap ha = gerGathered alpha x xmap y ymap A amap ha :=
  Internal.gerByEntry_eq alpha x xmap y ymap A amap ha

/-- **`gerByEntry` is `gerByRows`**: the launch over the entries and the launch by rows or by columns store the
same tensor. -/
theorem gerByEntry_eq_gerByRows {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerByEntry alpha x xmap y ymap A amap ha = gerByRows alpha x xmap y ymap A amap ha :=
  (gerByEntry_eq alpha x xmap y ymap A amap ha).trans (gerByRows_eq alpha x xmap y ymap A amap ha).symm

end

section Real

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]

/-- **Over `ℝ`, `gerGathered` is NumLean's `tensorGer`**, for layouts of any rank. -/
theorem gerGathered_eq_tensorGer {an xn yn : Nat} (alpha : ℝ) (x : ℝ^[xn]) (xmap : Layout rows h(xn)) (y : ℝ^[yn])
    (ymap : Layout cols h(yn)) (A : ℝ^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerGathered alpha x xmap y ymap A amap ha = TensorRingOps.tensorGer (Ks := Rs) alpha x xmap y ymap A amap ha :=
  Internal.gerGathered_eq_tensorGer alpha x xmap y ymap A amap ha

/-- **Over `ℝ`, `gerByRows` is NumLean's `tensorGer`**, for layouts of any rank. -/
theorem gerByRows_eq_tensorGer {an xn yn : Nat} (alpha : ℝ) (x : ℝ^[xn]) (xmap : Layout rows h(xn)) (y : ℝ^[yn])
    (ymap : Layout cols h(yn)) (A : ℝ^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerByRows alpha x xmap y ymap A amap ha = TensorRingOps.tensorGer (Ks := Rs) alpha x xmap y ymap A amap ha :=
  (gerByRows_eq alpha x xmap y ymap A amap ha).trans (gerGathered_eq_tensorGer alpha x xmap y ymap A amap ha)

/-- **Over `ℝ`, `gerByEntry` is NumLean's `tensorGer`**, for layouts of any rank. -/
theorem gerByEntry_eq_tensorGer {an xn yn : Nat} (alpha : ℝ) (x : ℝ^[xn]) (xmap : Layout rows h(xn)) (y : ℝ^[yn])
    (ymap : Layout cols h(yn)) (A : ℝ^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerByEntry alpha x xmap y ymap A amap ha = TensorRingOps.tensorGer (Ks := Rs) alpha x xmap y ymap A amap ha :=
  (gerByEntry_eq alpha x xmap y ymap A amap ha).trans (gerGathered_eq_tensorGer alpha x xmap y ymap A amap ha)

end Real

end NumLean.KernelLang.Ops.Lemmas
