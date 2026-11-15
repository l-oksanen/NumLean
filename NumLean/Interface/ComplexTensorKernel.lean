module

public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.Internal.KernelEntries
public import NumLean.Kernel.ComplexExpr
public import NumLean.Kernel.ComplexExprLemmas
public import NumLean.Interface.Spec.TensorAlgebraLemmas
public import NumLean.Interface.Spec.TensorKernelLemmas

/-!
Interfaces for element-wise maps and map-reductions over tensors of complex scalars
`Tensor K (Fin n)`, stored in any `ArrayType`, written so that a backend can run each one as a
single kernel. This is the complex counterpart of `NumLean.Interface.TensorKernel`.

Every method takes the function `f` **and** a two-sorted kernel expression `k`
(`ComplexKernelExpr` or `RealKernelExpr`, see `NumLean.Kernel.ComplexExpr`) with a proof
`hk` that `k` computes `f` (`IsComplexKernel₁`, `IsComplexKernel₂`, `IsRealKernel₁`); the user
normally leaves `k`, `rparams`, `cparams` and `hk` to the `compile_kernel` tactic.

* A **host** instance (CPU storage) runs `f` as a tight loop and ignores `k` and the two parameter
  vectors: no tree, no closure, no boxed float in the loop (`Tests/IR/ComplexTensorKernelIR.lean`).
* A **device** instance (NumLeanOpenCL) prints `k` as one kernel and ignores `f`. The reference printers
  are `ComplexKernelExpr.toCExpr` and `RealKernelExpr.toCExpr` (`Kernel/ComplexCExpr.lean`), with the names of
  the operations from a `ComplexKernelCNames` (`ComplexKernelCNames.cComplex64` and `cComplex32` in
  `Scalar/Internal/Complex64/CNames.lean` and `Scalar/Internal/Complex32/CNames.lean`); a backend without
  complex types prints its own expression from the trees.

The maps and the zip go from complex to complex; the two reductions go from complex to the **real**
scalar `R` (so `f = RCOps.cabs` gives the maximum modulus, and `f z = re z * re z + im z * im z`
the squared Frobenius norm). The laws of `LawfulComplexTensorKernelOps` mention only `f`, never
`eval`, so they are the specification a user reasons with. A device instance is **not** lawful:
its `exp`, `sin`, … are not the host's.

The methods take the same layouts as `TensorKernelOps`: the map and zip write into the first
operand through an injective layout, the reductions are map-then-reduce over one input.
-/

@[expose] public section

namespace NumLean

open Tensor

/--
Element-wise maps and map-reductions for complex scalar tensors `Tensor K (Fin n)` stored in `Ks`,
over the real scalar `R` of `K`.

The class has no laws; `LawfulComplexTensorKernelOps` states each method against `f`. Host
instances run `f` and ignore `k`, `rparams` and `cparams`; device instances run `k` with them and
ignore `f`.
The specifications are `Vector.tensorMap` and `Vector.tensorZip` in
`NumLean/Interface/Spec/TensorKernel.lean`, and `Vector.tensorSum` for the sums. The instances are listed in `NumLean/Interface/Host.lean`.
-/
@[hierarchy_graph algebra_ops]
class ComplexTensorKernelOps (Ks : Type) (K : Type) {R : outParam Type} [ROps R] [RCOps R K]
    [ArrayType Ks K] [HasDefaultFlatRepr K Ks] where

  /-- Replace the entries of `xs` selected by the injective layout `xmap` by `f` of themselves;
  the other entries are unchanged. -/
  tensorMap {nrparam ncparam : Nat} (f : K → K) (k : ComplexKernelExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsComplexKernel₁ k rparams cparams f) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    Tensor K (Fin n)

  /-- Replace the entries of `xs` selected by the injective layout `xmap` by `f xᵢ yᵢ`, where `yᵢ`
  is the entry of `ys` at the same logical index under `ymap`. The first operand is the
  destination, as in `Buffer.zipWithInPlace`. -/
  tensorZip {nrparam ncparam : Nat} (f : K → K → K) (k : ComplexKernelExpr R K 2 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsComplexKernel₂ k rparams cparams f) {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) : Tensor K (Fin n)

  /-- The maximum of the real-valued `f` over the `m + 1` entries selected by a rank-1 layout of
  `m + 1` entries (`ROps.max` of the real scalar, `NaN`-propagating). The layout has `m + 1`
  entries so that the maximum exists without a nonemptiness hypothesis, and it is rank 1 so that
  the entries have a first-to-last order, which the `Fin.foldl` of the law needs. -/
  tensorMapMax {nrparam ncparam : Nat} (f : K → R) (k : RealKernelExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsRealKernel₁ k rparams cparams f) {m n : Nat} (xs : Tensor K (Fin n))
    (xmap : Layout h(m + 1) h(n)) : R

  /-- The sum, in `R`, of the real-valued `f` over the entries selected by a layout. -/
  tensorMapSum {nrparam ncparam : Nat} (f : K → R) (k : RealKernelExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsRealKernel₁ k rparams cparams f) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : R


/--
Laws relating `ComplexTensorKernelOps` implementations to their `Vector` counterparts.

Each law is stated against `f` only (never `eval`), so it fixes what a host instance computes:
`tensorMap` and `tensorZip` are `Vector.tensorMap`/`Vector.tensorZip`, `tensorMapMax` is the left
fold of the real `ROps.max` over `f` of the entries in layout order, starting at the first entry
(as `Tensor.maxEntry`), and `tensorMapSum` is `Vector.tensorSum` of the mapped vector in `R`, so the
sum needs no new floating-point law. The laws hold on every host storage, floats included. A device
instance is not lawful: its `exp`, `sin`, … are not those of the host.
The specification is `NumLean/Interface/Spec/TensorKernel.lean`. The instances are listed in `NumLean/Interface/Host.lean`.
-/
@[hierarchy_graph algebra_lawful]
class LawfulComplexTensorKernelOps (Ks : Type) (K : Type) {R : outParam Type} [ROps R]
    [RCOps R K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [ComplexTensorKernelOps Ks K] :
    Prop where

  toVector_tensorMap {nrparam ncparam : Nat} (f : K → K)
    (k : ComplexKernelExpr R K 1 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsComplexKernel₁ k rparams cparams f)
    {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    (ComplexTensorKernelOps.tensorMap (Ks := Ks) f k rparams cparams hk xs xmap hxmap).toVector
    =
    Vector.tensorMap f xs.toVector xmap hxmap

  toVector_tensorZip {nrparam ncparam : Nat} (f : K → K → K)
    (k : ComplexKernelExpr R K 2 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsComplexKernel₂ k rparams cparams f)
    {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    (ComplexTensorKernelOps.tensorZip (Ks := Ks) f k rparams cparams hk xs xmap hxmap
      ys ymap).toVector
    =
    Vector.tensorZip f xs.toVector xmap hxmap ys.toVector ymap

  tensorMapMax_eq_foldl {nrparam ncparam : Nat} (f : K → R)
    (k : RealKernelExpr R K 1 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsRealKernel₁ k rparams cparams f)
    {m n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout h(m + 1) h(n)) :
    ComplexTensorKernelOps.tensorMapMax (Ks := Ks) f k rparams cparams hk xs xmap
    =
    Fin.foldl m
      (fun acc i => ROps.max acc (f (xs.atLayout xmap (FinHTuple.ofFin i.succ))))
      (f (xs.atLayout xmap (FinHTuple.ofFin 0)))

  tensorMapSum_eq_vector_tensorSum {nrparam ncparam : Nat} (f : K → R)
    (k : RealKernelExpr R K 1 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsRealKernel₁ k rparams cparams f)
    {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    ComplexTensorKernelOps.tensorMapSum (Ks := Ks) f k rparams cparams hk xs xmap
    =
    Vector.tensorSum (xs.toVector.map f) xmap

namespace ComplexTensorKernelOps

open Classical

variable {Ks : Type} {K : Type} {R : Type} {r : Rank} [ROps R] [RCOps R K] [ArrayType Ks K]
  [HasDefaultFlatRepr K Ks] [ComplexTensorKernelOps Ks K] [LawfulComplexTensorKernelOps Ks K]

/-! Entry-wise lemmas for the lawful instances, in the style of `TensorKernelOps.getElem_tensorMap`. -/

@[simp]
theorem getElem_tensorMap {nrparam ncparam : Nat} (f : K → K)
    (k : ComplexKernelExpr R K 1 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsComplexKernel₁ k rparams cparams f) {n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (tensorMap (Ks := Ks) f k rparams cparams hk xs xmap hxmap)[idx]
    =
    if _hi : idx ∈ xmap.rangeNat then
      f xs[idx]
    else
      xs[idx] := by
  exact Tensor.getElem_of_toVector_eq_tensorMap
    (LawfulComplexTensorKernelOps.toVector_tensorMap ..) idx hidx

@[simp]
theorem getElem_tensorZip {nrparam ncparam : Nat} (f : K → K → K)
    (k : ComplexKernelExpr R K 2 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsComplexKernel₂ k rparams cparams f) {m n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (idx : Nat)
    (hidx : idx < n) :
    (tensorZip (Ks := Ks) f k rparams cparams hk xs xmap hxmap ys ymap)[idx]
    =
    if hi : idx ∈ xmap.rangeNat then
      f xs[idx] ys[ymap (xmap.rangeNatInv idx hi)]
    else
      xs[idx] := by
  exact Tensor.getElem_of_toVector_eq_tensorZip
    (LawfulComplexTensorKernelOps.toVector_tensorZip ..) idx hidx

@[simp mid+1]
theorem getElem_tensorMap_id {nrparam ncparam : Nat} (f : K → K)
    (k : ComplexKernelExpr R K 1 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsComplexKernel₁ k rparams cparams f) {n : Nat}
    (xs : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorMap (Ks := Ks) f k rparams cparams hk xs (Layout.id h(n))
      (Layout.injective_id h(n)))[idx]
    =
    f xs[idx] := by
  simp [hidx]

@[simp mid+1]
theorem getElem_tensorZip_id {nrparam ncparam : Nat} (f : K → K → K)
    (k : ComplexKernelExpr R K 2 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsComplexKernel₂ k rparams cparams f) {n : Nat}
    (xs ys : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorZip (Ks := Ks) f k rparams cparams hk xs (Layout.id h(n)) (Layout.injective_id h(n))
      ys (Layout.id h(n)))[idx]
    =
    f xs[idx] ys[idx] := by
  simp [hidx]

end ComplexTensorKernelOps

end NumLean
