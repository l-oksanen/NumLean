module

public import NumLean.Kernel.Host.FrontPLemmas
public import NumLean.Kernel.Host.GerRows
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Ops.GerRowsLemmas

/-!
# The rank-one update of a matrix by rows or by columns, compiled: it is `Ops.gerR`

* `Host.Ops.Lemmas.gerRowsL_eq`, `gerColsL_eq`, `gerMat_eq`: the compiled launches of a matrix are
  `Ops.gerRowsL`, `Ops.gerColsL`, `Ops.gerMat`;
* **`Host.Ops.Lemmas.gerD_eq`**: the compiled `gerD`, for any codes, is `Ops.gerR`, through any instance of
  `KernelOps R`. So the theorems about `Ops.gerR` (`Ops.Lemmas.gerR_eq_tensorGer` over the reals, the entries
  `Ops.Internal.atLayout_gerR` and the rounding bound of `Ring/`) hold for the compiled operation;
* `Host.Ops.Lemmas.gerD_eq_gerD`: it is `Ops.gerD`;
* `Host.Ops.Lemmas.gerD_eq_host`: it is the compiled `Host.Ops.gerR` of the library.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Ops

open NumLean.Tensor NumLean.KernelLang.Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The compiled launch by rows is `Ops.gerRowsL`. -/
theorem Lemmas.gerRowsL_eq (G : GerCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) :
    gerRowsL G alpha x xmap y ymap A amap ha = KernelLang.Ops.gerRowsL alpha x xmap y ymap A amap ha :=
  StoreKernelP.Lemmas.runInPlaceHost_eq _ _ _ _ _ _ _ _

/-- The compiled launch by columns is `Ops.gerColsL`. -/
theorem Lemmas.gerColsL_eq (G : GerCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) :
    gerColsL G alpha x xmap y ymap A amap ha = KernelLang.Ops.gerColsL alpha x xmap y ymap A amap ha :=
  StoreKernelP.Lemmas.runInPlaceHost_eq _ _ _ _ _ _ _ _

/-- The compiled launch of a matrix is `Ops.gerMat`. -/
theorem Lemmas.gerMat_eq (G : GerCodes R) {I J an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) :
    gerMat G alpha x xmap y ymap A amap ha = KernelLang.Ops.gerMat alpha x xmap y ymap A amap ha := by
  unfold gerMat KernelLang.Ops.gerMat
  rw [Lemmas.gerRowsL_eq, Lemmas.gerColsL_eq]

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **The compiled `gerD` is `Ops.gerR`**, for any codes `G`, `L` and through any instance of `KernelOps R`: for
a matrix, one compiled launch by rows or by columns computes the tensor of the gathers and the launch of
`gerK`. -/
theorem Lemmas.gerD_eq (G : GerCodes R) (L : LibCodes R) {an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn)) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerD G L alpha x xmap y ymap A amap ha = KernelLang.Ops.gerR alpha x xmap y ymap A amap ha := by
  unfold gerD
  split
  · exact (Lemmas.gerMat_eq G alpha x _ y _ A _ _).trans (KernelLang.Ops.Lemmas.gerMat_eq alpha x _ y _ A _ _)
  · exact Lemmas.gerR_eq L alpha x _ y _ A _ _

/-- The compiled `gerD` is `Ops.gerD`. -/
theorem Lemmas.gerD_eq_gerD (G : GerCodes R) (L : LibCodes R) {an xn yn : Nat} (alpha : R)
    (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn)) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerD G L alpha x xmap y ymap A amap ha = KernelLang.Ops.gerD alpha x xmap y ymap A amap ha :=
  (Lemmas.gerD_eq G L alpha x xmap y ymap A amap ha).trans
    (KernelLang.Ops.Lemmas.gerD_eq alpha x xmap y ymap A amap ha).symm

/-- The compiled `gerD` is the compiled `gerR` of the library. -/
theorem Lemmas.gerD_eq_host (G : GerCodes R) (L : LibCodes R) {an xn yn : Nat} (alpha : R)
    (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn)) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerD G L alpha x xmap y ymap A amap ha = gerR L alpha x xmap y ymap A amap ha :=
  (Lemmas.gerD_eq G L alpha x xmap y ymap A amap ha).trans (Lemmas.gerR_eq L alpha x xmap y ymap A amap ha).symm

end NumLean.KernelLang.Host.Ops
