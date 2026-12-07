/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Compiled.KernelsLemmas
public import NumLean.Kernel.Host.Ops.Ger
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
  StoreKernel.Lemmas.runInPlaceHost_eq _ _ _ _ _ _ _ _

/-- The compiled launch by columns is `Ops.gerColsMat`. -/
theorem Lemmas.gerColsMat_eq (G : GerCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) {team : Nat} :
    gerColsMat G alpha x xmap y ymap A amap ha team = KernelLang.Ops.gerColsMat alpha x xmap y ymap A amap ha :=
  StoreKernel.Lemmas.runInPlaceHost_eq _ _ _ _ _ _ _ _

/-- The compiled launch of a matrix is `Ops.gerByRowsMat`. -/
theorem Lemmas.gerByRowsMat_eq (G : GerCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) {team : Nat} :
    gerByRowsMat G alpha x xmap y ymap A amap ha team = KernelLang.Ops.gerByRowsMat alpha x xmap y ymap A amap ha := by
  unfold gerByRowsMat KernelLang.Ops.gerByRowsMat
  rw [Lemmas.gerRowsMat_eq, Lemmas.gerColsMat_eq]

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
  · exact (Lemmas.gerByRowsMat_eq G alpha x _ y _ A _ _).trans (KernelLang.Ops.Lemmas.gerByRowsMat_eq alpha x _ y _ A _ _)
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
