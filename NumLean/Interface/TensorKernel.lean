module

public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.Internal.KernelEntries
public import NumLean.Kernel.Expr
public import NumLean.Kernel.ExprLemmas
public import NumLean.Interface.Spec.TensorAlgebraLemmas
public import NumLean.Interface.Spec.TensorKernelLemmas

/-!
Interfaces for element-wise maps and map-reductions over tensors of real scalars
`Tensor K (Fin n)`, stored in any `ArrayType`, written so that a backend can run each one as a
single kernel.

Every method takes the function `f` **and** a kernel expression `k` with a proof `hk` that `k`
computes `f` (`IsKernel₁`, `IsKernel₂`, see `NumLean.Kernel.Expr`); the user normally
leaves `k`, `params` and `hk` to the `compile_kernel` tactic.

* A **host** instance (CPU storage) runs `f` as a tight loop and ignores `k` and the parameters: no
  `KernelExpr`, no closure, no boxed float in the loop (`Tests/IR/TensorKernelIR.lean`).
* A **device** instance (NumLeanOpenCL) prints `k` (`KernelExpr.toCExpr`) as one kernel, passes the
  parameters as arguments and ignores `f`.

The laws of `LawfulTensorKernelOps` mention only `f`, never `KernelExpr.eval`, so they are the
specification a user reasons with. A device instance is **not** lawful: its `exp`, `sin`, … are
not the host's, so `k` on the device differs from `f` in the last bits.

The methods take the same layouts as `TensorRingOps`. The map and zip write into the first
operand through an injective layout (the other entries are unchanged), like `tensorScal` and
`tensorMul`. The reductions are map-then-reduce over one input; there are two: a maximum and a
sum.
-/

@[expose] public section

namespace NumLean

open Tensor

/--
Element-wise maps and map-reductions for scalar tensors `Tensor K (Fin n)` stored in `Ks`.

The class has no laws; `LawfulTensorKernelOps` states each method against `f`. Host instances
run `f` and ignore `k` and `params`; device instances run `k` with `params` and ignore `f`.
The specifications are `Vector.tensorMap` and `Vector.tensorZip` in
`NumLean/Interface/Spec/TensorKernel.lean`, and `Vector.tensorSum` for the sums. The instances are listed in `NumLean/Interface/Host.lean`.
-/
@[hierarchy_graph algebra_ops]
class TensorKernelOps (Ks : Type) (K : Type)
    [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] where

  /-- Replace the entries of `xs` selected by the injective layout `xmap` by `f` of themselves;
  the other entries are unchanged. -/
  tensorMap {nparam : Nat} (f : K → K) (k : KernelExpr K 1 nparam) (params : Fin nparam → K)
    (hk : IsKernel₁ k params f) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    Tensor K (Fin n)

  /-- Replace the entries of `xs` selected by the injective layout `xmap` by `f xᵢ yᵢ`, where `yᵢ`
  is the entry of `ys` at the same logical index under `ymap`. The first operand is the
  destination, as in `Buffer.zipWithInPlace`. -/
  tensorZip {nparam : Nat} (f : K → K → K) (k : KernelExpr K 2 nparam) (params : Fin nparam → K)
    (hk : IsKernel₂ k params f) {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) : Tensor K (Fin n)

  /-- The maximum of `f` over the `m + 1` entries selected by a rank-1 layout of `m + 1` entries
  (`ROps.max`, `NaN`-propagating). The layout has `m + 1` entries so that the maximum exists
  without a nonemptiness hypothesis, and it is rank 1 so that the entries have a first-to-last
  order, which the `Fin.foldl` of the law needs. -/
  tensorMapMax {nparam : Nat} (f : K → K) (k : KernelExpr K 1 nparam) (params : Fin nparam → K)
    (hk : IsKernel₁ k params f) {m n : Nat} (xs : Tensor K (Fin n))
    (xmap : Layout h(m + 1) h(n)) : K

  /-- The sum of `f` over the entries selected by a layout. -/
  tensorMapSum {nparam : Nat} (f : K → K) (k : KernelExpr K 1 nparam) (params : Fin nparam → K)
    (hk : IsKernel₁ k params f) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : K


/--
Laws relating `TensorKernelOps` implementations to their `Vector` counterparts.

Each law is stated against `f` only (never `KernelExpr.eval`), so it fixes what a host instance
computes: `tensorMap` and `tensorZip` are `Vector.tensorMap`/`Vector.tensorZip`, `tensorMapMax` is
the left fold of `ROps.max` over `f` of the entries in layout order, starting at the first entry
(as `Tensor.maxEntry`), and `tensorMapSum` is `Vector.tensorSum` of the mapped vector, so the sum
needs no new floating-point law. A device instance is not lawful: its `exp`, `sin`, … are not
those of the host.
The specification is `NumLean/Interface/Spec/TensorKernel.lean`. The instances are listed in `NumLean/Interface/Host.lean`.
-/
@[hierarchy_graph algebra_lawful]
class LawfulTensorKernelOps (Ks : Type) (K : Type)
    [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorKernelOps Ks K] : Prop where

  toVector_tensorMap {nparam : Nat} (f : K → K) (k : KernelExpr K 1 nparam)
    (params : Fin nparam → K) (hk : IsKernel₁ k params f)
    {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    (TensorKernelOps.tensorMap (Ks := Ks) f k params hk xs xmap hxmap).toVector
    =
    Vector.tensorMap f xs.toVector xmap hxmap

  toVector_tensorZip {nparam : Nat} (f : K → K → K) (k : KernelExpr K 2 nparam)
    (params : Fin nparam → K) (hk : IsKernel₂ k params f)
    {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    (TensorKernelOps.tensorZip (Ks := Ks) f k params hk xs xmap hxmap ys ymap).toVector
    =
    Vector.tensorZip f xs.toVector xmap hxmap ys.toVector ymap

  tensorMapMax_eq_foldl {nparam : Nat} (f : K → K) (k : KernelExpr K 1 nparam)
    (params : Fin nparam → K) (hk : IsKernel₁ k params f)
    {m n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout h(m + 1) h(n)) :
    TensorKernelOps.tensorMapMax (Ks := Ks) f k params hk xs xmap
    =
    Fin.foldl m
      (fun acc i => ROps.max acc (f (xs.atLayout xmap (FinHTuple.ofFin i.succ))))
      (f (xs.atLayout xmap (FinHTuple.ofFin 0)))

  tensorMapSum_eq_vector_tensorSum {nparam : Nat} (f : K → K) (k : KernelExpr K 1 nparam)
    (params : Fin nparam → K) (hk : IsKernel₁ k params f)
    {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    TensorKernelOps.tensorMapSum (Ks := Ks) f k params hk xs xmap
    =
    Vector.tensorSum (xs.toVector.map f) xmap

namespace TensorKernelOps

open Classical

variable {Ks : Type} {K : Type} {r : Rank} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  [TensorKernelOps Ks K] [LawfulTensorKernelOps Ks K]

/-! Entry-wise lemmas for the lawful instances, in the style of `TensorRingOps.getElem_tensorScal`. -/

@[simp]
theorem getElem_tensorMap {nparam : Nat} (f : K → K) (k : KernelExpr K 1 nparam)
    (params : Fin nparam → K) (hk : IsKernel₁ k params f) {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (idx : Nat) (hidx : idx < n) :
    (tensorMap (Ks := Ks) f k params hk xs xmap hxmap)[idx]
    =
    if _hi : idx ∈ xmap.rangeNat then
      f xs[idx]
    else
      xs[idx] := by
  exact Tensor.getElem_of_toVector_eq_tensorMap
    (LawfulTensorKernelOps.toVector_tensorMap ..) idx hidx

@[simp]
theorem getElem_tensorZip {nparam : Nat} (f : K → K → K) (k : KernelExpr K 2 nparam)
    (params : Fin nparam → K) (hk : IsKernel₂ k params f) {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (idx : Nat) (hidx : idx < n) :
    (tensorZip (Ks := Ks) f k params hk xs xmap hxmap ys ymap)[idx]
    =
    if hi : idx ∈ xmap.rangeNat then
      f xs[idx] ys[ymap (xmap.rangeNatInv idx hi)]
    else
      xs[idx] := by
  exact Tensor.getElem_of_toVector_eq_tensorZip
    (LawfulTensorKernelOps.toVector_tensorZip ..) idx hidx

@[simp mid+1]
theorem getElem_tensorMap_id {nparam : Nat} (f : K → K) (k : KernelExpr K 1 nparam)
    (params : Fin nparam → K) (hk : IsKernel₁ k params f) {n : Nat}
    (xs : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorMap (Ks := Ks) f k params hk xs (Layout.id h(n)) (Layout.injective_id h(n)))[idx]
    =
    f xs[idx] := by
  simp [hidx]

@[simp mid+1]
theorem getElem_tensorZip_id {nparam : Nat} (f : K → K → K) (k : KernelExpr K 2 nparam)
    (params : Fin nparam → K) (hk : IsKernel₂ k params f) {n : Nat}
    (xs ys : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorZip (Ks := Ks) f k params hk xs (Layout.id h(n)) (Layout.injective_id h(n))
      ys (Layout.id h(n)))[idx]
    =
    f xs[idx] ys[idx] := by
  simp [hidx]

end TensorKernelOps

end NumLean
