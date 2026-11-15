module

public import NumLean.Tensor.Map
public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.Internal.KernelEntries
public import NumLean.Interface.Spec.TensorAlgebraFoldl

/-!
# Laws of the tensor maps

The laws of the maps and reductions of `Tensor/Map.lean`: the entries of `Tensor.map`, `zipWith` and of the complex `cmap`, `czipWith` (`getElem_map`,
`getElem_zipWith`, `getElem_cmap`, `getElem_czipWith`), their equalities with `Tensor.ofFn`
(`map_eq_ofFn`, …) and the `Fin.foldl` loops of the reductions (`mapMax_eq_foldl`,
`mapSum_eq_foldl`, `mapSum_eq_foldl_fin` and the `cmapMax`/`cmapSum` twins), for storages with
lawful kernels (`LawfulTensorKernelOps`, `LawfulComplexTensorKernelOps`).
-/

@[expose] public section

namespace NumLean.Tensor

open Tensor

section Real

variable {K Ks I : Type} {nI : Nat} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  [IndexType I nI] [TensorKernelOps Ks K]

variable [LawfulTensorKernelOps Ks K] {nparam : Nat}

@[simp]
theorem getElem_map {k : KernelExpr K 1 nparam} {params : Fin nparam → K} (f : K → K)
    (x : Tensor K I) (hk : IsKernel₁ k params f) (i : I) :
    (x.map f hk)[i] = f x[i] := by
  unfold map
  rw [getElem_reindex_of_fin, Tensor.getElem_fin_eq_getElem_nat,
    TensorKernelOps.getElem_tensorMap_id]
  rfl

@[simp]
theorem getElem_zipWith {k : KernelExpr K 2 nparam} {params : Fin nparam → K} (f : K → K → K)
    (x y : Tensor K I) (hk : IsKernel₂ k params f) (i : I) :
    (x.zipWith f y hk)[i] = f x[i] y[i] := by
  unfold zipWith
  rw [getElem_reindex_of_fin, Tensor.getElem_fin_eq_getElem_nat,
    TensorKernelOps.getElem_tensorZip_id]
  rfl

/-- `map` is `Tensor.ofFn` of the function applied to the entries. -/
theorem map_eq_ofFn {k : KernelExpr K 1 nparam} {params : Fin nparam → K} (f : K → K)
    (x : Tensor K I) (hk : IsKernel₁ k params f) :
    x.map f hk = Tensor.ofFn fun i => f x[i] :=
  Tensor.ext fun i => by simp

/-- `zipWith` is `Tensor.ofFn` of the function applied to the entries. -/
theorem zipWith_eq_ofFn {k : KernelExpr K 2 nparam} {params : Fin nparam → K} (f : K → K → K)
    (x y : Tensor K I) (hk : IsKernel₂ k params f) :
    x.zipWith f y hk = Tensor.ofFn fun i => f x[i] y[i] :=
  Tensor.ext fun i => by simp

/-- `mapMax` is the left fold of `ROps.max` over `f` of the entries, starting at the first
entry. -/
theorem mapMax_eq_foldl {k : KernelExpr K 1 nparam} {params : Fin nparam → K} (f : K → K)
    {n : Nat} (x : Tensor K (Fin (n + 1))) (hk : IsKernel₁ k params f) :
    x.mapMax f hk = Fin.foldl n (fun m i => ROps.max m (f x[i.succ])) (f x[0]) := by
  unfold mapMax
  rw [LawfulTensorKernelOps.tensorMapMax_eq_foldl]
  simp only [Tensor.atLayout_id_ofFin]
  rfl

/-- `mapSum` is the left fold of `+` over `f` of the entries, from `0`, in the order of
`IndexType.fromFin`. -/
theorem mapSum_eq_foldl {k : KernelExpr K 1 nparam} {params : Fin nparam → K} (f : K → K)
    (x : Tensor K I) (hk : IsKernel₁ k params f) :
    x.mapSum f hk = Fin.foldl nI (fun s j => s + f x[(IndexType.fromFin j : I)]) 0 := by
  unfold mapSum
  rw [LawfulTensorKernelOps.tensorMapSum_eq_vector_tensorSum]
  exact tensorSum_map_reindex_eq_foldl f x

/-- `mapSum` over `Fin n` is the left fold of `+` over `f` of the entries, from `0`. -/
theorem mapSum_eq_foldl_fin {k : KernelExpr K 1 nparam} {params : Fin nparam → K} (f : K → K)
    {n : Nat} (x : Tensor K (Fin n)) (hk : IsKernel₁ k params f) :
    x.mapSum f hk = Fin.foldl n (fun s i => s + f x[i]) 0 :=
  mapSum_eq_foldl f x hk

end Real

section Complex

variable {R K Ks I : Type} {nI : Nat} [ROps R] [RCOps R K] [ArrayType Ks K]
  [HasDefaultFlatRepr K Ks] [IndexType I nI] [ComplexTensorKernelOps Ks K]

variable [LawfulComplexTensorKernelOps Ks K] {nrparam ncparam : Nat}

@[simp]
theorem getElem_cmap {k : ComplexKernelExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K} (f : K → K) (x : Tensor K I)
    (hk : IsComplexKernel₁ k rparams cparams f) (i : I) :
    (x.cmap f hk)[i] = f x[i] := by
  unfold cmap
  rw [getElem_reindex_of_fin, Tensor.getElem_fin_eq_getElem_nat,
    ComplexTensorKernelOps.getElem_tensorMap_id]
  rfl

@[simp]
theorem getElem_czipWith {k : ComplexKernelExpr R K 2 nrparam ncparam}
    {rparams : Fin nrparam → R} {cparams : Fin ncparam → K} (f : K → K → K)
    (x y : Tensor K I) (hk : IsComplexKernel₂ k rparams cparams f) (i : I) :
    (x.czipWith f y hk)[i] = f x[i] y[i] := by
  unfold czipWith
  rw [getElem_reindex_of_fin, Tensor.getElem_fin_eq_getElem_nat,
    ComplexTensorKernelOps.getElem_tensorZip_id]
  rfl

/-- `cmap` is `Tensor.ofFn` of the function applied to the entries. -/
theorem cmap_eq_ofFn {k : ComplexKernelExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K} (f : K → K) (x : Tensor K I)
    (hk : IsComplexKernel₁ k rparams cparams f) :
    x.cmap f hk = Tensor.ofFn fun i => f x[i] :=
  Tensor.ext fun i => by simp

/-- `czipWith` is `Tensor.ofFn` of the function applied to the entries. -/
theorem czipWith_eq_ofFn {k : ComplexKernelExpr R K 2 nrparam ncparam}
    {rparams : Fin nrparam → R} {cparams : Fin ncparam → K} (f : K → K → K)
    (x y : Tensor K I) (hk : IsComplexKernel₂ k rparams cparams f) :
    x.czipWith f y hk = Tensor.ofFn fun i => f x[i] y[i] :=
  Tensor.ext fun i => by simp

/-- `cmapMax` is the left fold of `ROps.max` over `f` of the entries, starting at the first
entry. -/
theorem cmapMax_eq_foldl {k : RealKernelExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K} (f : K → R) {n : Nat} (x : Tensor K (Fin (n + 1)))
    (hk : IsRealKernel₁ k rparams cparams f) :
    x.cmapMax f hk = Fin.foldl n (fun m i => ROps.max m (f x[i.succ])) (f x[0]) := by
  unfold cmapMax
  rw [LawfulComplexTensorKernelOps.tensorMapMax_eq_foldl]
  simp only [Tensor.atLayout_id_ofFin]
  rfl

/-- `cmapSum` is the left fold of `+` over `f` of the entries, from `0`, in the order of
`IndexType.fromFin`. -/
theorem cmapSum_eq_foldl {k : RealKernelExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K} (f : K → R) (x : Tensor K I)
    (hk : IsRealKernel₁ k rparams cparams f) :
    x.cmapSum f hk = Fin.foldl nI (fun s j => s + f x[(IndexType.fromFin j : I)]) 0 := by
  unfold cmapSum
  rw [LawfulComplexTensorKernelOps.tensorMapSum_eq_vector_tensorSum]
  exact tensorSum_map_reindex_eq_foldl f x

/-- `cmapSum` over `Fin n` is the left fold of `+` over `f` of the entries, from `0`. -/
theorem cmapSum_eq_foldl_fin {k : RealKernelExpr R K 1 nrparam ncparam}
    {rparams : Fin nrparam → R} {cparams : Fin ncparam → K} (f : K → R) {n : Nat}
    (x : Tensor K (Fin n)) (hk : IsRealKernel₁ k rparams cparams f) :
    x.cmapSum f hk = Fin.foldl n (fun s i => s + f x[i]) 0 :=
  cmapSum_eq_foldl f x hk

end Complex

end NumLean.Tensor
