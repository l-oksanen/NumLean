module

public import NumLean.Kernel
public import NumLean.Interface.TensorKernel
public import NumLean.Interface.ComplexTensorKernel
public import NumLean.Tensor.Basic
public import NumLean.Tensor.Reshape

/-!
# Element-wise maps and map-reductions of tensors

`x.map f` applies the scalar function `f` to every entry of a tensor of scalars, and
`x.zipWith f y` combines two tensors entry by entry. They replace `Tensor.ofFn fun i => f x[i]`:
the function runs as one loop over the storage (and, on a device storage, as one kernel) instead of
an index computation per entry. `x.mapMax f` and `x.mapSum f` are the maximum and the sum of `f`
over the entries, computed in one pass without building the mapped tensor; their laws
`mapMax_eq_foldl` and `mapSum_eq_foldl` (`Tensor/MapLemmas.lean`) are the `Fin.foldl` loops of
`Tensor.maxEntry` and of a left-to-right sum from `0`.

The complex counterparts, for tensors of a complex scalar `K` over its real scalar `R`
(`[RCOps R K]`), are `x.cmap f` and `x.czipWith f y` (complex-to-complex), and `x.cmapMax f` and
`x.cmapSum f`, which take a **real-valued** `f : K → R` and give a real result: the maximum
modulus of a complex tensor is `x.cmapMax fun z => RCOps.cabs z`, its squared Frobenius norm
`x.cmapSum fun z => RCOps.re z * RCOps.re z + RCOps.im z * RCOps.im z`. The names take the `c`
prefix of `RCOps.cexp`/`cabs`: the real maps are bound to `ROps K` and `KernelExpr`, and one name
cannot serve both without changing the real API.

The kernel expression `k`, its parameters (`params`, or `rparams` and `cparams`) and the proof `hk`
that `k` computes `f` are implicit and default arguments: the `compile_kernel` tactic
(`NumLean.Kernel`) finds them from the lambda, so `x.map fun v => 2 * ROps.sin v + ROps.exp v`
needs nothing else. This module imports `NumLean.Kernel` publicly, which provides the rules (see
`Kernel.lean`). A host storage runs `f` and ignores the kernel expression; the laws mention `f` only
(`LawfulTensorKernelOps`, `LawfulComplexTensorKernelOps`).

`x.mapMax fun v => v` is `Tensor.maxEntry x` (`Tensor/MaxEntry.lean`, which also says why there is no
min kernel: `minEntry` is the max kernel on negated entries). `softmax` (`Algorithms/LogSumExp.lean`)
is one max, two maps and one sum, with `exp` run once per entry. The laws are in
`Tensor/MapLemmas.lean`; they mention `f` only, never the kernel: the proofs reason about `f` as a
function, and `compile_kernel` only has to make the kernel agree with it (`IsKernel₁ k params f`).
-/

@[expose] public section

namespace NumLean.Tensor

open Tensor

section Real

variable {K Ks I : Type} {nI : Nat} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  [IndexType I nI] [TensorKernelOps Ks K]

/-- `f` applied to every entry of `x`. The kernel `k`, `params` and the proof `hk` are filled by
`compile_kernel`, which needs `NumLean.Kernel` imported by the caller. Use it instead of
`Tensor.ofFn fun i => f x[i]`. The storage of `x` is updated in place when `x` is not shared. -/
@[inline] def map (f : K → K) (x : Tensor K I) {nparam : Nat} {k : KernelExpr K 1 nparam}
    {params : Fin nparam → K} (hk : IsKernel₁ k params f := by compile_kernel) : Tensor K I :=
  (TensorKernelOps.tensorMap (Ks := Ks) f k params hk (x.reindex (J := Fin nI) rfl)
    (Layout.id h(nI)) (Layout.injective_id h(nI))).reindex (I := Fin nI) (J := I) rfl

/-- `f x[i] y[i]` for every entry `i`. The kernel `k`, `params` and the proof `hk` are filled by
`compile_kernel`, which needs `NumLean.Kernel` imported by the caller. Use it instead of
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
filled by `compile_kernel`, which needs `NumLean.Kernel` imported by the caller. Use it
instead of `(x.map f).maxEntry`: no mapped tensor is built. -/
@[inline] def mapMax (f : K → K) {n : Nat} (x : Tensor K (Fin (n + 1))) {nparam : Nat}
    {k : KernelExpr K 1 nparam} {params : Fin nparam → K}
    (hk : IsKernel₁ k params f := by compile_kernel) : K :=
  TensorKernelOps.tensorMapMax (Ks := Ks) f k params hk x (Layout.id h(n + 1))

/-- The sum of `f x[i]` over the entries of `x`, as a left fold from `0` in the order of
`IndexType.fromFin`. The kernel `k`, `params` and the proof `hk` are filled by `compile_kernel`,
which needs `NumLean.Kernel` imported by the caller. No mapped tensor is built. -/
@[inline] def mapSum (f : K → K) (x : Tensor K I) {nparam : Nat} {k : KernelExpr K 1 nparam}
    {params : Fin nparam → K} (hk : IsKernel₁ k params f := by compile_kernel) : K :=
  TensorKernelOps.tensorMapSum (Ks := Ks) f k params hk (x.reindex (J := Fin nI) rfl)
    (Layout.id h(nI))

end Real

section Complex

variable {R K Ks I : Type} {nI : Nat} [ROps R] [RCOps R K] [ArrayType Ks K]
  [HasDefaultFlatRepr K Ks] [IndexType I nI] [ComplexTensorKernelOps Ks K]

/-- `f` applied to every entry of `x`. The kernel `k`, its parameters and the proof `hk` are filled
by `compile_kernel`, which needs `NumLean.Kernel` imported by the caller. Use it instead
of `Tensor.ofFn fun i => f x[i]`. The storage of `x` is updated in place when `x` is not shared. -/
@[inline] def cmap (f : K → K) (x : Tensor K I) {nrparam ncparam : Nat}
    {k : ComplexKernelExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K}
    (hk : IsComplexKernel₁ k rparams cparams f := by compile_kernel) : Tensor K I :=
  (ComplexTensorKernelOps.tensorMap (Ks := Ks) f k rparams cparams hk
    (x.reindex (J := Fin nI) rfl) (Layout.id h(nI)) (Layout.injective_id h(nI))).reindex
    (I := Fin nI) (J := I) rfl

/-- `f x[i] y[i]` for every entry `i`. The kernel `k`, its parameters and the proof `hk` are filled
by `compile_kernel`, which needs `NumLean.Kernel` imported by the caller. Use it instead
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
`NumLean.Kernel` imported by the caller. No mapped tensor is built. -/
@[inline] def cmapMax (f : K → R) {n : Nat} (x : Tensor K (Fin (n + 1))) {nrparam ncparam : Nat}
    {k : RealKernelExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K}
    (hk : IsRealKernel₁ k rparams cparams f := by compile_kernel) : R :=
  ComplexTensorKernelOps.tensorMapMax (Ks := Ks) f k rparams cparams hk x (Layout.id h(n + 1))

/-- The sum, in the real scalar, of the real values `f x[i]` over the entries of `x`, as a left fold
from `0` in the order of `IndexType.fromFin`. The kernel `k`, its parameters and the proof `hk` are
filled by `compile_kernel`, which needs `NumLean.Kernel` imported by the caller. No
mapped tensor is built. -/
@[inline] def cmapSum (f : K → R) (x : Tensor K I) {nrparam ncparam : Nat}
    {k : RealKernelExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K}
    (hk : IsRealKernel₁ k rparams cparams f := by compile_kernel) : R :=
  ComplexTensorKernelOps.tensorMapSum (Ks := Ks) f k rparams cparams hk
    (x.reindex (J := Fin nI) rfl) (Layout.id h(nI))

end Complex

end NumLean.Tensor
