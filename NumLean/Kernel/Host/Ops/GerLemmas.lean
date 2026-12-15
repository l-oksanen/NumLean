/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Compiled.KernelsLemmas
public import NumLean.Kernel.Host.Ops.Ger
public import NumLean.Kernel.Host.Ops.GemvLemmas
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Ops.GerLemmas

/-!
# The rank-one update of a matrix by rows or by columns, compiled: it is `Ops.gerByRows`

* `Host.Ops.Lemmas.gerRowsMat_eq`, `gerColsMat_eq`, `gerByRowsMat_eq`: the compiled launches of a matrix are
  `Ops.gerRowsMat`, `Ops.gerColsMat`, `Ops.gerByRowsMat`;
* **`Host.Ops.Lemmas.gerByRows_eq`**: the compiled `gerByRows`, for any codes, is `Ops.gerByRows`, through any
  instance of `KernelOps R`; `gerByRows_eq_gerGathered`: it is `Ops.gerGathered` (and so `Ops.gerByEntry`,
  `Ops.Lemmas.gerByEntry_eq`). So the theorems about them (`Ops.Lemmas.gerByRows_eq_tensorGer` over the reals,
  `Ops.Lemmas.getElem_gerGathered`, the rounding bound of `Ring/`) hold for the compiled operation;
* `Host.Ops.Lemmas.gerByRows_eq_host`: it is the compiled `Host.Ops.gerGathered` of the library.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Ops

open NumLean.Tensor NumLean.KernelLang.Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The compiled launch by rows is `Ops.gerRowsMat`. -/
theorem Lemmas.gerRowsMat_eq (G : GerCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) {team : Nat} :
    gerRowsMat G alpha x xmap y ymap A amap ha team = KernelLang.Ops.gerRowsMat alpha x xmap y ymap A amap ha :=
  (StoreKernel.Lemmas.runInPlaceHost_eq _ _ _ _ _ _ _ _).trans (KernelLang.Ops.Internal.gerRowsMat_eq_run ..).symm

/-- The compiled launch by columns is `Ops.gerColsMat`. -/
theorem Lemmas.gerColsMat_eq (G : GerCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) {team : Nat} :
    gerColsMat G alpha x xmap y ymap A amap ha team = KernelLang.Ops.gerColsMat alpha x xmap y ymap A amap ha :=
  (StoreKernel.Lemmas.runInPlaceHost_eq _ _ _ _ _ _ _ _).trans (KernelLang.Ops.Internal.gerColsMat_eq_run ..).symm

/-- The compiled launch of a matrix is `Ops.gerByRowsMat`. -/
theorem Lemmas.gerByRowsMat_eq (G : GerCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) {team : Nat} :
    gerByRowsMat G alpha x xmap y ymap A amap ha team = KernelLang.Ops.gerByRowsMat alpha x xmap y ymap A amap ha := by
  unfold gerByRowsMat KernelLang.Ops.gerByRowsMat
  rw [Lemmas.gerRowsMat_eq, Lemmas.gerColsMat_eq]

/-- The compiled launch of a matrix is `Ops.gerGathered`. -/
theorem Lemmas.gerByRowsMat_gathered (G : GerCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) {team : Nat} :
    gerByRowsMat G alpha x xmap y ymap A amap ha team = KernelLang.Ops.gerGathered alpha x xmap y ymap A amap ha :=
  (Lemmas.gerByRowsMat_eq G alpha x xmap y ymap A amap ha).trans
    (KernelLang.Ops.Lemmas.gerByRowsMat_eq alpha x xmap y ymap A amap ha)

/-- **A vector of one axis and its entries gathered** (read row-major, `Layout.rowMajor`) have the same gathered
entries. -/
theorem Lemmas.gather_gather_leaf (L : LibCodes R) {K xn : Nat} (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) :
    Layout.gather (gather L x xmap) (Layout.rowMajor (.leaf K)) = Layout.gather x xmap := by
  refine Tensor.Lemmas.ext fun e => ?_
  have h := Lemmas.read_gather_gather L x xmap e.val e.isLt
  rw [AnyBuf.Lemmas.read_ofTensor _ e, AnyBuf.Lemmas.read_ofTensor _ e] at h
  exact h.symm

/-- `Ops.gerGathered` reads its vectors only through their gathered entries. -/
theorem Lemmas.gerGathered_congr {I J an xn yn xn' yn' : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (x' : R^[xn'])
    (xmap' : Layout (.leaf I) h(xn')) (y' : R^[yn']) (ymap' : Layout (.leaf J) h(yn')) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective)
    (hx : Layout.gather x xmap = Layout.gather x' xmap') (hy : Layout.gather y ymap = Layout.gather y' ymap') :
    KernelLang.Ops.gerGathered alpha x xmap y ymap A amap ha
      = KernelLang.Ops.gerGathered alpha x' xmap' y' ymap' A amap ha := by
  -- the entries of a vector through its layout are those of the other one with the same gathered entries
  have entry : ∀ {K n n' : Nat} (v : R^[n]) (vmap : Layout (.leaf K) h(n)) (v' : R^[n'])
      (vmap' : Layout (.leaf K) h(n')), Layout.gather v vmap = Layout.gather v' vmap' → ∀ t : FinHTuple (.leaf K),
      v[vmap t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt vmap _ t.isLt)
        = v'[vmap' t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt vmap' _ t.isLt) := fun v vmap v' vmap' h t => by
    have h := congrArg (fun w => w[IndexType.toFin t]) h
    simpa only [Layout.Lemmas.getElem_gather, IndexType.fromFin_toFin] using h
  refine Tensor.Lemmas.ext fun i => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat,
    KernelLang.Ops.Lemmas.getElem_gerGathered, KernelLang.Ops.Lemmas.getElem_gerGathered]
  split
  · rw [entry x xmap x' xmap' hx, entry y ymap y' ymap' hy]
  · rfl

/-- `Ops.gerGathered` with `y` gathered first is `Ops.gerGathered`: it reads `y` through its gathered entries. -/
theorem Lemmas.gerGathered_gather_y (L : LibCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) :
    KernelLang.Ops.gerGathered alpha x xmap (gather L y ymap) (Layout.rowMajor (.leaf J)) A amap ha
      = KernelLang.Ops.gerGathered alpha x xmap y ymap A amap ha :=
  Lemmas.gerGathered_congr alpha x xmap _ _ x xmap y ymap A amap ha rfl (Lemmas.gather_gather_leaf L y ymap)

/-- `Ops.gerGathered` with `x` gathered first is `Ops.gerGathered`. -/
theorem Lemmas.gerGathered_gather_x (L : LibCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) :
    KernelLang.Ops.gerGathered alpha (gather L x xmap) (Layout.rowMajor (.leaf I)) y ymap A amap ha
      = KernelLang.Ops.gerGathered alpha x xmap y ymap A amap ha :=
  Lemmas.gerGathered_congr alpha _ _ y ymap x xmap y ymap A amap ha (Lemmas.gather_gather_leaf L x xmap) rfl

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **The compiled `gerByRows` is `Ops.gerGathered`**, for any codes `G`, `L` and through any instance of `KernelOps R`: for
a matrix, one compiled launch by rows or by columns computes the tensor of the gathers and the launch of
`gerN`. -/
theorem Lemmas.gerByRows_eq_gerGathered (G : GerCodes R) (L : LibCodes R) {an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn)) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerByRows G L alpha x xmap y ymap A amap ha = KernelLang.Ops.gerGathered alpha x xmap y ymap A amap ha := by
  unfold gerByRows
  split
  · split
    · exact (Lemmas.gerByRowsMat_gathered G alpha x _ _ _ A _ _).trans
        (Lemmas.gerGathered_gather_y L alpha x _ y _ A _ _)
    · split
      · exact (Lemmas.gerByRowsMat_gathered G alpha _ _ y _ A _ _).trans
          (Lemmas.gerGathered_gather_x L alpha x _ y _ A _ _)
      · exact Lemmas.gerByRowsMat_gathered G alpha x _ y _ A _ _
  · exact Lemmas.gerGathered_eq L alpha x _ y _ A _ _

/-- **The compiled `gerByRows` is `Ops.gerByRows`**, for any codes and through any instance of `KernelOps R`. -/
theorem Lemmas.gerByRows_eq (G : GerCodes R) (L : LibCodes R) {an xn yn : Nat} (alpha : R)
    (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn)) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerByRows G L alpha x xmap y ymap A amap ha = KernelLang.Ops.gerByRows alpha x xmap y ymap A amap ha :=
  (Lemmas.gerByRows_eq_gerGathered G L alpha x xmap y ymap A amap ha).trans
    (KernelLang.Ops.Lemmas.gerByRows_eq alpha x xmap y ymap A amap ha).symm

/-- The compiled `gerByRows` is the compiled `gerGathered` of the library. -/
theorem Lemmas.gerByRows_eq_host (G : GerCodes R) (L : LibCodes R) {an xn yn : Nat} (alpha : R)
    (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn)) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerByRows G L alpha x xmap y ymap A amap ha = gerGathered L alpha x xmap y ymap A amap ha :=
  (Lemmas.gerByRows_eq_gerGathered G L alpha x xmap y ymap A amap ha).trans (Lemmas.gerGathered_eq L alpha x xmap y ymap A amap ha).symm

end NumLean.KernelLang.Host.Ops
