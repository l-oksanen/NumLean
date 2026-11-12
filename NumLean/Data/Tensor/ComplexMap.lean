module

public import NumLean.Interfaces.ComplexTensorKernel
public import NumLean.Interfaces.Kernel
public import NumLean.Data.Tensor.Basic
public import NumLean.Data.Tensor.Reshape
public import NumLean.Data.Tensor.Map
public import NumLean.Data.Vector.TensorAlgebra.Foldl

/-!
# Complex element-wise maps `Tensor.cmap`, `czipWith`; map-reductions `cmapMax`, `cmapSum`

The complex counterpart of `NumLean.Data.Tensor.Map`, for tensors of a complex scalar `K` over its
real scalar `R` (`[RCOps R K]`). `x.cmap f` and `x.czipWith f y` are complex-to-complex;
`x.cmapMax f` and `x.cmapSum f` take a **real-valued** `f : K → R` and give a real result: the
maximum modulus of a complex tensor is `x.cmapMax fun z => RCOps.cabs z`, its squared Frobenius norm
`x.cmapSum fun z => RCOps.re z * RCOps.re z + RCOps.im z * RCOps.im z`.

The names take the `c` prefix of `RCOps.cexp`/`cabs`: the real `Tensor.map`/`zipWith`/`mapMax`/
`mapSum` are bound to `ROps K` and `KernelExpr`, and one name cannot serve both without changing
the real API.

The kernel trees (`ComplexKernelExpr`, `RealKernelExpr`), the parameters of the two sorts
(`rparams`, `cparams`) and the proof `hk` that the tree computes `f` are implicit and default
arguments, filled by the `compile_kernel` tactic (`NumLean.Interfaces.Kernel`). Callers must import
`NumLean.Interfaces.Kernel` (or `NumLean`); this module imports it publicly. A host storage runs `f`
and ignores the tree; the laws mention `f` only (`LawfulComplexTensorKernelOps`).
-/

@[expose] public section

namespace NumLean.Tensor

open Tensor

variable {R K Ks I : Type} {nI : Nat} [ROps R] [RCOps R K] [ArrayType Ks K]
  [HasDefaultFlatRepr K Ks] [IndexType I nI] [ComplexTensorKernelOps Ks K]

/-- `f` applied to every entry of `x`. The kernel `k`, its parameters and the proof `hk` are filled
by `compile_kernel`, which needs `NumLean.Interfaces.Kernel` imported by the caller. Use it instead
of `Tensor.ofFn fun i => f x[i]`. The storage of `x` is updated in place when `x` is not shared. -/
@[inline] def cmap (f : K → K) (x : Tensor K I) {nrparam ncparam : Nat}
    {k : ComplexKernelExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K}
    (hk : IsComplexKernel₁ k rparams cparams f := by compile_kernel) : Tensor K I :=
  (ComplexTensorKernelOps.tensorMap (Ks := Ks) f k rparams cparams hk
    (x.reindex (J := Fin nI) rfl) (Layout.id h(nI)) (Layout.injective_id h(nI))).reindex
    (I := Fin nI) (J := I) rfl

/-- `f x[i] y[i]` for every entry `i`. The kernel `k`, its parameters and the proof `hk` are filled
by `compile_kernel`, which needs `NumLean.Interfaces.Kernel` imported by the caller. Use it instead
of `Tensor.ofFn fun i => f x[i] y[i]`. The result is written into the storage of `x` (in place when
`x` is not shared). -/
@[inline] def czipWith (f : K → K → K) (x y : Tensor K I) {nrparam ncparam : Nat}
    {k : ComplexKernelExpr R K 2 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K}
    (hk : IsComplexKernel₂ k rparams cparams f := by compile_kernel) : Tensor K I :=
  (ComplexTensorKernelOps.tensorZip (Ks := Ks) f k rparams cparams hk
    (x.reindex (J := Fin nI) rfl) (Layout.id h(nI)) (Layout.injective_id h(nI))
    (y.reindex (J := Fin nI) rfl) (Layout.id h(nI))).reindex (I := Fin nI) (J := I) rfl

/-- The maximum of the real values `f x[i]` over the entries of a nonempty `x`: the left fold
`ROps.max (… (ROps.max (f x[0]) (f x[1])) …) (f x[n])` of the real scalar. The maximum is
`NaN`-propagating like `ROps.max`. With `f = RCOps.cabs` it is the maximum modulus. The kernel `k`,
its parameters and the proof `hk` are filled by `compile_kernel`, which needs
`NumLean.Interfaces.Kernel` imported by the caller. No mapped tensor is built. -/
@[inline] def cmapMax (f : K → R) {n : Nat} (x : Tensor K (Fin (n + 1))) {nrparam ncparam : Nat}
    {k : RealKernelExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K}
    (hk : IsRealKernel₁ k rparams cparams f := by compile_kernel) : R :=
  ComplexTensorKernelOps.tensorMapMax (Ks := Ks) f k rparams cparams hk x (Layout.id h(n + 1))

/-- The sum, in the real scalar, of the real values `f x[i]` over the entries of `x`, as a left fold
from `0` in the order of `IndexType.fromFin`. The kernel `k`, its parameters and the proof `hk` are
filled by `compile_kernel`, which needs `NumLean.Interfaces.Kernel` imported by the caller. No
mapped tensor is built. -/
@[inline] def cmapSum (f : K → R) (x : Tensor K I) {nrparam ncparam : Nat}
    {k : RealKernelExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K}
    (hk : IsRealKernel₁ k rparams cparams f := by compile_kernel) : R :=
  ComplexTensorKernelOps.tensorMapSum (Ks := Ks) f k rparams cparams hk
    (x.reindex (J := Fin nI) rfl) (Layout.id h(nI))

section Lawful

variable [LawfulComplexTensorKernelOps Ks K] {nrparam ncparam : Nat}

@[simp]
theorem getElem_cmap {k : ComplexKernelExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K} (f : K → K) (x : Tensor K I)
    (hk : IsComplexKernel₁ k rparams cparams f) (i : I) :
    (x.cmap f hk)[i] = f x[i] := by
  unfold cmap
  rw [getElem_reindex_of_fin, Tensor.getElem_fin_eq_getElem_nat,
    ComplexTensorKernelOps.get_tensorMap_id]
  rfl

@[simp]
theorem getElem_czipWith {k : ComplexKernelExpr R K 2 nrparam ncparam}
    {rparams : Fin nrparam → R} {cparams : Fin ncparam → K} (f : K → K → K)
    (x y : Tensor K I) (hk : IsComplexKernel₂ k rparams cparams f) (i : I) :
    (x.czipWith f y hk)[i] = f x[i] y[i] := by
  unfold czipWith
  rw [getElem_reindex_of_fin, Tensor.getElem_fin_eq_getElem_nat,
    ComplexTensorKernelOps.get_tensorZip_id]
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
  rw [LawfulComplexTensorKernelOps.tensorMapSum_eq_vector_tensorSum,
    Vector.tensorSum_id_eq_foldl]
  congr 1
  funext s j
  rw [Fin.getElem_fin, Vector.getElem_map, Tensor.getElem_toVector]
  exact congrArg (s + f ·) (getElem_reindex_to_fin x j)

/-- `cmapSum` over `Fin n` is the left fold of `+` over `f` of the entries, from `0`. -/
theorem cmapSum_eq_foldl_fin {k : RealKernelExpr R K 1 nrparam ncparam}
    {rparams : Fin nrparam → R} {cparams : Fin ncparam → K} (f : K → R) {n : Nat}
    (x : Tensor K (Fin n)) (hk : IsRealKernel₁ k rparams cparams f) :
    x.cmapSum f hk = Fin.foldl n (fun s i => s + f x[i]) 0 :=
  cmapSum_eq_foldl f x hk

end Lawful

end NumLean.Tensor
