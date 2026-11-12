module

public import NumLean.Interfaces.TensorKernel
public import NumLean.Interfaces.Kernel
public import NumLean.Data.Tensor.Basic
public import NumLean.Data.Tensor.Reshape
public import NumLean.Data.Vector.TensorAlgebra.Foldl

/-!
# Element-wise maps `Tensor.map`, `Tensor.zipWith`; map-reductions `Tensor.mapMax`, `mapSum`

`x.map f` applies the scalar function `f` to every entry of a tensor of scalars, and
`x.zipWith f y` combines two tensors entry by entry. They replace `Tensor.ofFn fun i => f x[i]`:
the function runs as one loop over the storage (and, on a device storage, as one kernel) instead of
an index computation per entry. `x.mapMax f` and `x.mapSum f` are the maximum and the sum of `f`
over the entries, computed in one pass without building the mapped tensor; their laws
`mapMax_eq_foldl` and `mapSum_eq_foldl` are the `Fin.foldl` loops of `Tensor.maxEntry` and of a
left-to-right sum from `0`.

The kernel expression `k`, its parameters `params` and the proof `hk` that `k` computes `f` are
implicit and default arguments: the `compile_kernel` tactic (`NumLean.Interfaces.Kernel`) finds
them from the lambda, so `x.map fun v => 2 * ROps.sin v + ROps.exp v` needs nothing else. Callers
must import `NumLean.Interfaces.Kernel` (or `NumLean`); this module imports it publicly. A host
storage runs `f` and ignores `k`; the laws mention `f` only (`LawfulTensorKernelOps`).
-/

@[expose] public section

namespace NumLean.Tensor

open Tensor

variable {K Ks I : Type} {nI : Nat} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  [IndexType I nI] [TensorKernelOps Ks K]

/-- `f` applied to every entry of `x`. The kernel `k`, `params` and the proof `hk` are filled by
`compile_kernel`, which needs `NumLean.Interfaces.Kernel` imported by the caller. Use it instead of
`Tensor.ofFn fun i => f x[i]`. The storage of `x` is updated in place when `x` is not shared. -/
@[inline] def map (f : K → K) (x : Tensor K I) {nparam : Nat} {k : KernelExpr K 1 nparam}
    {params : Fin nparam → K} (hk : IsKernel₁ k params f := by compile_kernel) : Tensor K I :=
  (TensorKernelOps.tensorMap (Ks := Ks) f k params hk (x.reindex (J := Fin nI) rfl)
    (Layout.id h(nI)) (Layout.injective_id h(nI))).reindex (I := Fin nI) (J := I) rfl

/-- `f x[i] y[i]` for every entry `i`. The kernel `k`, `params` and the proof `hk` are filled by
`compile_kernel`, which needs `NumLean.Interfaces.Kernel` imported by the caller. Use it instead of
`Tensor.ofFn fun i => f x[i] y[i]`. The result is written into the storage of `x` (in place when `x`
is not shared). -/
@[inline] def zipWith (f : K → K → K) (x y : Tensor K I) {nparam : Nat} {k : KernelExpr K 2 nparam}
    {params : Fin nparam → K} (hk : IsKernel₂ k params f := by compile_kernel) : Tensor K I :=
  (TensorKernelOps.tensorZip (Ks := Ks) f k params hk (x.reindex (J := Fin nI) rfl)
    (Layout.id h(nI)) (Layout.injective_id h(nI)) (y.reindex (J := Fin nI) rfl)
    (Layout.id h(nI))).reindex (I := Fin nI) (J := I) rfl

/-- The maximum of `f x[i]` over the entries of a nonempty `x`: the left fold
`ROps.max (… (ROps.max (f x[0]) (f x[1])) …) (f x[n])`, in the same order as `Tensor.maxEntry`.
The maximum is `NaN`-propagating like `ROps.max`. The kernel `k`, `params` and the proof `hk` are
filled by `compile_kernel`, which needs `NumLean.Interfaces.Kernel` imported by the caller. Use it
instead of `(x.map f).maxEntry`: no mapped tensor is built. -/
@[inline] def mapMax (f : K → K) {n : Nat} (x : Tensor K (Fin (n + 1))) {nparam : Nat}
    {k : KernelExpr K 1 nparam} {params : Fin nparam → K}
    (hk : IsKernel₁ k params f := by compile_kernel) : K :=
  TensorKernelOps.tensorMapMax (Ks := Ks) f k params hk x (Layout.id h(n + 1))

/-- The sum of `f x[i]` over the entries of `x`, as a left fold from `0` in the order of
`IndexType.fromFin`. The kernel `k`, `params` and the proof `hk` are filled by `compile_kernel`,
which needs `NumLean.Interfaces.Kernel` imported by the caller. No mapped tensor is built. -/
@[inline] def mapSum (f : K → K) (x : Tensor K I) {nparam : Nat} {k : KernelExpr K 1 nparam}
    {params : Fin nparam → K} (hk : IsKernel₁ k params f := by compile_kernel) : K :=
  TensorKernelOps.tensorMapSum (Ks := Ks) f k params hk (x.reindex (J := Fin nI) rfl)
    (Layout.id h(nI))

section Lawful

variable [LawfulTensorKernelOps Ks K] {nparam : Nat}

omit [ROps K] [TensorKernelOps Ks K] [LawfulTensorKernelOps Ks K] in
/-- The entry `i` of a tensor reindexed from `Fin nI` is the entry `toFin i`. -/
private theorem getElem_reindex_of_fin (y : Tensor K (Fin nI)) (i : I) :
    (y.reindex (I := Fin nI) (J := I) rfl)[i] = y[IndexType.toFin i] := rfl

omit [ROps K] [TensorKernelOps Ks K] [LawfulTensorKernelOps Ks K] in
/-- The entry `j` of `x` reindexed to `Fin nI` is the entry `fromFin j`. -/
private theorem getElem_reindex_to_fin (x : Tensor K I) (j : Fin nI) :
    (x.reindex (J := Fin nI) rfl)[j] = x[(IndexType.fromFin j : I)] := by
  simp only [getElem_eq_get, get]
  congr 1
  simp [offset, IndexType.toFin_fromFin]
  rfl

@[simp]
theorem getElem_map {k : KernelExpr K 1 nparam} {params : Fin nparam → K} (f : K → K)
    (x : Tensor K I) (hk : IsKernel₁ k params f) (i : I) :
    (x.map f hk)[i] = f x[i] := by
  unfold map
  rw [getElem_reindex_of_fin, Tensor.getElem_fin_eq_getElem_nat,
    TensorKernelOps.get_tensorMap_id]
  rfl

@[simp]
theorem getElem_zipWith {k : KernelExpr K 2 nparam} {params : Fin nparam → K} (f : K → K → K)
    (x y : Tensor K I) (hk : IsKernel₂ k params f) (i : I) :
    (x.zipWith f y hk)[i] = f x[i] y[i] := by
  unfold zipWith
  rw [getElem_reindex_of_fin, Tensor.getElem_fin_eq_getElem_nat,
    TensorKernelOps.get_tensorZip_id]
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
  rw [LawfulTensorKernelOps.tensorMapSum_eq_vector_tensorSum, Vector.tensorSum_id_eq_foldl]
  congr 1
  funext s j
  rw [Fin.getElem_fin, Vector.getElem_map, Tensor.getElem_toVector]
  exact congrArg (s + f ·) (getElem_reindex_to_fin x j)

/-- `mapSum` over `Fin n` is the left fold of `+` over `f` of the entries, from `0`. -/
theorem mapSum_eq_foldl_fin {k : KernelExpr K 1 nparam} {params : Fin nparam → K} (f : K → K)
    {n : Nat} (x : Tensor K (Fin n)) (hk : IsKernel₁ k params f) :
    x.mapSum f hk = Fin.foldl n (fun s i => s + f x[i]) 0 :=
  mapSum_eq_foldl f x hk

end Lawful

end NumLean.Tensor
