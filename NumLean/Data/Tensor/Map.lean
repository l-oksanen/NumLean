module

public import NumLean.Interfaces.TensorKernel
public import NumLean.Interfaces.Kernel
public import NumLean.Data.Tensor.Basic
public import NumLean.Data.Tensor.Reshape

/-!
# Element-wise maps `Tensor.map`, `Tensor.zipWith`

`x.map f` applies the scalar function `f` to every entry of a tensor of scalars, and
`x.zipWith f y` combines two tensors entry by entry. They replace `Tensor.ofFn fun i => f x[i]`:
the function runs as one loop over the storage (and, on a device storage, as one kernel) instead of
an index computation per entry.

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

section Lawful

variable [LawfulTensorKernelOps Ks K] {nparam : Nat}

omit [ROps K] [TensorKernelOps Ks K] [LawfulTensorKernelOps Ks K] in
/-- The entry `i` of a tensor reindexed from `Fin nI` is the entry `toFin i`. -/
private theorem getElem_reindex_of_fin (y : Tensor K (Fin nI)) (i : I) :
    (y.reindex (I := Fin nI) (J := I) rfl)[i] = y[IndexType.toFin i] := rfl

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

end Lawful

end NumLean.Tensor
