/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.Internal.KernelEntries
public import NumLean.Interface.MapExpr.Complex
public import NumLean.Interface.MapExpr.ComplexLemmas
public import NumLean.Interface.Spec.TensorAlgebraLemmas
public import NumLean.Interface.Spec.TensorKernelLemmas

/-!
Interfaces for element-wise maps and map-reductions over tensors of complex scalars
`Tensor K (Fin n)`, stored in any `ArrayType`, written so that a backend can run each one as a
single kernel. This is the complex counterpart of `NumLean.Interface.TensorKernel`.

Every method takes the function `f` **and** a two-sorted kernel expression `k`
(`ComplexMapExpr` or `RealMapExpr`, see `NumLean.Interface.MapExpr.Complex`) with a proof
`hk` that `k` computes `f` (`IsComplexMap₁`, `IsComplexMap₂`, `IsRealMap₁`); the user
normally leaves `k`, `rparams`, `cparams` and `hk` to the `compile_map` tactic.

* A **host** instance (CPU storage) runs `f` as a tight loop and ignores `k` and the two parameter
  vectors: no tree, no closure, no boxed float in the loop (`Tests/IR/ComplexTensorKernelIR.lean`).
* A **device** instance (NumLeanOpenCL) runs `k` as a kernel of NumLean's kernel language on the parts of the
  complex entries (`KernelLang.Ops.cmap`, `Ops.czip`, exactly `Vector.tensorMap f`, `Vector.tensorZip f` for a
  complex scalar that computes on pairs, `ComplexPairMapArith`), and the reductions as kernels of a gather and a
  fold.
* **Compiled code of a tree** (`CMapCode₁`, `CMapCode₂`, at the end of this file): `Tensor.cmap`, `Tensor.czipWith`
  take the code of the tree found at the call site (`map_code`); on the host at `Complex32`, `Complex64` the kernel
  of the tree compiled to C at the call site (`Kernel/Host/MapCode.lean`).

The maps and the zip go from complex to complex; the two reductions go from complex to the **real**
scalar `R` (so `f = RCOps.cabs` gives the maximum modulus, and `f z = re z * re z + im z * im z`
the squared Frobenius norm). The laws of `LawfulComplexTensorKernelOps` mention only `f`, never
`eval`, so they are the specification a user reasons with. A device instance is **not** lawful: its sum adds in
the order of the device's reduction.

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
  tensorMap {nrparam ncparam : Nat} (f : K → K) (k : ComplexMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsComplexMap₁ k rparams cparams f) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    Tensor K (Fin n)

  /-- Replace the entries of `xs` selected by the injective layout `xmap` by `f xᵢ yᵢ`, where `yᵢ`
  is the entry of `ys` at the same logical index under `ymap`. The first operand is the
  destination, as in `Buffer.zipWithInPlace`. -/
  tensorZip {nrparam ncparam : Nat} (f : K → K → K) (k : ComplexMapExpr R K 2 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsComplexMap₂ k rparams cparams f) {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) : Tensor K (Fin n)

  /-- The maximum of the real-valued `f` over the `m + 1` entries selected by a rank-1 layout of
  `m + 1` entries (`ROps.max` of the real scalar, `NaN`-propagating). The layout has `m + 1`
  entries so that the maximum exists without a nonemptiness hypothesis, and it is rank 1 so that
  the entries have a first-to-last order, which the `Fin.foldl` of the law needs. -/
  tensorMapMax {nrparam ncparam : Nat} (f : K → R) (k : RealMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsRealMap₁ k rparams cparams f) {m n : Nat} (xs : Tensor K (Fin n))
    (xmap : Layout h(m + 1) h(n)) : R

  /-- The sum, in `R`, of the real-valued `f` over the entries selected by a layout. -/
  tensorMapSum {nrparam ncparam : Nat} (f : K → R) (k : RealMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsRealMap₁ k rparams cparams f) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : R


/--
Laws relating `ComplexTensorKernelOps` implementations to their `Vector` counterparts.

Each law is stated against `f` only (never `eval`), so it fixes what a host instance computes:
`tensorMap` and `tensorZip` are `Vector.tensorMap`/`Vector.tensorZip`, `tensorMapMax` is the left
fold of the real `ROps.max` over `f` of the entries in layout order, starting at the first entry
(as `Tensor.maxEntry`), and `tensorMapSum` is `Vector.tensorSum` of the mapped vector in `R`, so the
sum needs no new floating-point law. The laws hold on every host storage, floats included. A device
instance is not lawful: its sum adds in another order.
The specification is `NumLean/Interface/Spec/TensorKernel.lean`. The instances are listed in `NumLean/Interface/Host.lean`.
-/
@[hierarchy_graph algebra_lawful]
class LawfulComplexTensorKernelOps (Ks : Type) (K : Type) {R : outParam Type} [ROps R]
    [RCOps R K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [ComplexTensorKernelOps Ks K] :
    Prop where

  toVector_tensorMap {nrparam ncparam : Nat} (f : K → K)
    (k : ComplexMapExpr R K 1 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsComplexMap₁ k rparams cparams f)
    {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    (ComplexTensorKernelOps.tensorMap (Ks := Ks) f k rparams cparams hk xs xmap hxmap).toVector
    =
    Vector.tensorMap f xs.toVector xmap hxmap

  toVector_tensorZip {nrparam ncparam : Nat} (f : K → K → K)
    (k : ComplexMapExpr R K 2 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsComplexMap₂ k rparams cparams f)
    {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    (ComplexTensorKernelOps.tensorZip (Ks := Ks) f k rparams cparams hk xs xmap hxmap
      ys ymap).toVector
    =
    Vector.tensorZip f xs.toVector xmap hxmap ys.toVector ymap

  tensorMapMax_eq_foldl {nrparam ncparam : Nat} (f : K → R)
    (k : RealMapExpr R K 1 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsRealMap₁ k rparams cparams f)
    {m n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout h(m + 1) h(n)) :
    ComplexTensorKernelOps.tensorMapMax (Ks := Ks) f k rparams cparams hk xs xmap
    =
    Fin.foldl m
      (fun acc i => ROps.max acc (f (xs.atLayout xmap (FinHTuple.ofFin i.succ))))
      (f (xs.atLayout xmap (FinHTuple.ofFin 0)))

  tensorMapSum_eq_vector_tensorSum {nrparam ncparam : Nat} (f : K → R)
    (k : RealMapExpr R K 1 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsRealMap₁ k rparams cparams f)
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

section Unary

variable {nrparam ncparam : Nat} (f : K → K) (k : ComplexMapExpr R K 1 nrparam ncparam)
  (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
  (hk : IsComplexMap₁ k rparams cparams f)

@[simp]
theorem getElem_tensorMap {n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (tensorMap (Ks := Ks) f k rparams cparams hk xs xmap hxmap)[idx]
    =
    if _hi : idx ∈ xmap.rangeNat then
      f xs[idx]
    else
      xs[idx] := by
  exact Tensor.Lemmas.getElem_of_toVector_eq_tensorMap
    (LawfulComplexTensorKernelOps.toVector_tensorMap ..) idx hidx

@[simp mid+1]
theorem getElem_tensorMap_id {n : Nat}
    (xs : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorMap (Ks := Ks) f k rparams cparams hk xs (Layout.id h(n))
      (Layout.Lemmas.injective_id h(n)))[idx]
    =
    f xs[idx] := by
  simp [hidx]

end Unary

section Binary

variable {nrparam ncparam : Nat} (f : K → K → K) (k : ComplexMapExpr R K 2 nrparam ncparam)
  (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
  (hk : IsComplexMap₂ k rparams cparams f)

@[simp]
theorem getElem_tensorZip {m n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (idx : Nat)
    (hidx : idx < n) :
    (tensorZip (Ks := Ks) f k rparams cparams hk xs xmap hxmap ys ymap)[idx]
    =
    if hi : idx ∈ xmap.rangeNat then
      f xs[idx] ys[ymap (xmap.rangeNatInv idx hi)]
    else
      xs[idx] := by
  exact Tensor.Lemmas.getElem_of_toVector_eq_tensorZip
    (LawfulComplexTensorKernelOps.toVector_tensorZip ..) idx hidx

@[simp mid+1]
theorem getElem_tensorZip_id {n : Nat}
    (xs ys : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorZip (Ks := Ks) f k rparams cparams hk xs (Layout.id h(n)) (Layout.Lemmas.injective_id h(n))
      ys (Layout.id h(n)))[idx]
    =
    f xs[idx] ys[idx] := by
  simp [hidx]

end Binary

end ComplexTensorKernelOps

/-! ## Compiled code of a complex tree: `CMapCode₁`, `CMapCode₂`

The complex counterpart of `MapCode₁`, `MapCode₂` (`Interface/TensorKernel.lean`): `Tensor.cmap`, `Tensor.czipWith`
take the code of the tree found by instance search at the call site (`map_code`), run it when there is one
(`ComplexTensorKernelOps.tensorMapCode`, `tensorZipCode`) and the instance of `ComplexTensorKernelOps` otherwise. On
the host at `Complex32`, `Complex64` it is the kernel of the tree on pairs of reals compiled at the call site
(`Kernel/Host/MapCode.lean`). The law is exact: `Vector.tensorMap f`, `Vector.tensorZip f`. -/

/-- **A run of the map of the complex tree `k` on the storage `Ks`**, with its law. -/
structure CMapRun₁ (Ks : Type) {K R : Type} [ROps R] [RCOps R K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
    {nrparam ncparam : Nat} (k : ComplexMapExpr R K 1 nrparam ncparam) where
  /-- The entries of `xs` selected by the injective layout `xmap` replaced by `f` of themselves. -/
  run (f : K → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (hk : IsComplexMap₁ k rparams cparams f)
    {r : Rank} {n : Nat} {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    Tensor K (Fin n)
  /-- It is `Vector.tensorMap f`. -/
  toVector_run (f : K → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsComplexMap₁ k rparams cparams f) {r : Rank} {n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    (run f rparams cparams hk xs xmap hxmap).toVector = Vector.tensorMap f xs.toVector xmap hxmap

/-- **A run of the zip of the complex tree `k` on the storage `Ks`**, with its law. -/
structure CMapRun₂ (Ks : Type) {K R : Type} [ROps R] [RCOps R K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
    {nrparam ncparam : Nat} (k : ComplexMapExpr R K 2 nrparam ncparam) where
  /-- The entries of `xs` selected by the injective layout `xmap` replaced by `f xᵢ yᵢ`. -/
  run (f : K → K → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsComplexMap₂ k rparams cparams f) {r : Rank} {m n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (hxmap : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    Tensor K (Fin n)
  /-- It is `Vector.tensorZip f`. -/
  toVector_run (f : K → K → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsComplexMap₂ k rparams cparams f) {r : Rank} {m n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (hxmap : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    (run f rparams cparams hk xs xmap hxmap ys ymap).toVector
      = Vector.tensorZip f xs.toVector xmap hxmap ys.toVector ymap

/-- **The compiled code of the map of the complex tree `k` on the storage `Ks`**, or none: found by instance
search, filled at the call site by `map_code`. -/
class CMapCode₁ (Ks : Type) {K R : Type} [ROps R] [RCOps R K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
    {nrparam ncparam : Nat} (k : ComplexMapExpr R K 1 nrparam ncparam) where
  /-- The run of the code, if any. -/
  run? : Option (CMapRun₁ Ks k)

/-- **The compiled code of the zip of the complex tree `k` on the storage `Ks`**, or none. -/
class CMapCode₂ (Ks : Type) {K R : Type} [ROps R] [RCOps R K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
    {nrparam ncparam : Nat} (k : ComplexMapExpr R K 2 nrparam ncparam) where
  /-- The run of the code, if any. -/
  run? : Option (CMapRun₂ Ks k)

/-- No code: `ComplexTensorKernelOps` runs the map. -/
instance (priority := low) CMapCode₁.none {Ks K R : Type} [ROps R] [RCOps R K] [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] {nrparam ncparam : Nat} (k : ComplexMapExpr R K 1 nrparam ncparam) :
    CMapCode₁ Ks k := ⟨Option.none⟩

/-- No code: `ComplexTensorKernelOps` runs the zip. -/
instance (priority := low) CMapCode₂.none {Ks K R : Type} [ROps R] [RCOps R K] [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] {nrparam ncparam : Nat} (k : ComplexMapExpr R K 2 nrparam ncparam) :
    CMapCode₂ Ks k := ⟨Option.none⟩

namespace ComplexTensorKernelOps

variable {Ks K R : Type} [ROps R] [RCOps R K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  [ComplexTensorKernelOps Ks K]

/-- **The map with the code of the tree**: the run of the code when there is one, `tensorMap` otherwise. -/
@[inline] def tensorMapCode {nrparam ncparam : Nat} {k : ComplexMapExpr R K 1 nrparam ncparam} (c : CMapCode₁ Ks k)
    (f : K → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (hk : IsComplexMap₁ k rparams cparams f)
    {r : Rank} {n : Nat} {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) : Tensor K (Fin n) :=
  match c.run? with
  | some m => m.run f rparams cparams hk xs xmap hxmap
  | Option.none => tensorMap f k rparams cparams hk xs xmap hxmap

/-- **The zip with the code of the tree**: the run of the code when there is one, `tensorZip` otherwise. -/
@[inline] def tensorZipCode {nrparam ncparam : Nat} {k : ComplexMapExpr R K 2 nrparam ncparam} (c : CMapCode₂ Ks k)
    (f : K → K → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (hk : IsComplexMap₂ k rparams cparams f)
    {r : Rank} {m n : Nat} {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) : Tensor K (Fin n) :=
  match c.run? with
  | some m => m.run f rparams cparams hk xs xmap hxmap ys ymap
  | Option.none => tensorZip f k rparams cparams hk xs xmap hxmap ys ymap

variable [LawfulComplexTensorKernelOps Ks K]

/-- **The map with the code of the tree is `Vector.tensorMap f`**, whatever the code. -/
theorem toVector_tensorMapCode {nrparam ncparam : Nat} {k : ComplexMapExpr R K 1 nrparam ncparam}
    (c : CMapCode₁ Ks k) (f : K → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsComplexMap₁ k rparams cparams f) {r : Rank} {n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    (tensorMapCode c f rparams cparams hk xs xmap hxmap).toVector = Vector.tensorMap f xs.toVector xmap hxmap := by
  unfold tensorMapCode
  split
  · exact CMapRun₁.toVector_run _ f rparams cparams hk xs xmap hxmap
  · exact LawfulComplexTensorKernelOps.toVector_tensorMap f k rparams cparams hk xs xmap hxmap

/-- **The zip with the code of the tree is `Vector.tensorZip f`**, whatever the code. -/
theorem toVector_tensorZipCode {nrparam ncparam : Nat} {k : ComplexMapExpr R K 2 nrparam ncparam}
    (c : CMapCode₂ Ks k) (f : K → K → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsComplexMap₂ k rparams cparams f) {r : Rank} {m n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (hxmap : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    (tensorZipCode c f rparams cparams hk xs xmap hxmap ys ymap).toVector
      = Vector.tensorZip f xs.toVector xmap hxmap ys.toVector ymap := by
  unfold tensorZipCode
  split
  · exact CMapRun₂.toVector_run _ f rparams cparams hk xs xmap hxmap ys ymap
  · exact LawfulComplexTensorKernelOps.toVector_tensorZip f k rparams cparams hk xs xmap hxmap ys ymap

open Classical in
@[simp]
theorem getElem_tensorMapCode {nrparam ncparam : Nat} {k : ComplexMapExpr R K 1 nrparam ncparam}
    (c : CMapCode₁ Ks k) (f : K → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsComplexMap₁ k rparams cparams f) {r : Rank} {n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (hxmap : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (tensorMapCode c f rparams cparams hk xs xmap hxmap)[idx]
    =
    if _hi : idx ∈ xmap.rangeNat then f xs[idx] else xs[idx] :=
  Tensor.Lemmas.getElem_of_toVector_eq_tensorMap (toVector_tensorMapCode c f rparams cparams hk xs xmap hxmap) idx
    hidx

open Classical in
@[simp]
theorem getElem_tensorZipCode {nrparam ncparam : Nat} {k : ComplexMapExpr R K 2 nrparam ncparam}
    (c : CMapCode₂ Ks k) (f : K → K → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsComplexMap₂ k rparams cparams f) {r : Rank} {m n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (hxmap : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (idx : Nat) (hidx : idx < n) :
    (tensorZipCode c f rparams cparams hk xs xmap hxmap ys ymap)[idx]
    =
    if hi : idx ∈ xmap.rangeNat then f xs[idx] ys[ymap (xmap.rangeNatInv idx hi)] else xs[idx] :=
  Tensor.Lemmas.getElem_of_toVector_eq_tensorZip
    (toVector_tensorZipCode c f rparams cparams hk xs xmap hxmap ys ymap) idx hidx

@[simp mid+1]
theorem getElem_tensorMapCode_id {nrparam ncparam : Nat} {k : ComplexMapExpr R K 1 nrparam ncparam}
    (c : CMapCode₁ Ks k) (f : K → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsComplexMap₁ k rparams cparams f) {n : Nat} (xs : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorMapCode c f rparams cparams hk xs (Layout.id h(n)) (Layout.Lemmas.injective_id h(n)))[idx]
      = f xs[idx] := by
  simp [hidx]

@[simp mid+1]
theorem getElem_tensorZipCode_id {nrparam ncparam : Nat} {k : ComplexMapExpr R K 2 nrparam ncparam}
    (c : CMapCode₂ Ks k) (f : K → K → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K)
    (hk : IsComplexMap₂ k rparams cparams f) {n : Nat} (xs ys : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorZipCode c f rparams cparams hk xs (Layout.id h(n)) (Layout.Lemmas.injective_id h(n)) ys
      (Layout.id h(n)))[idx] = f xs[idx] ys[idx] := by
  simp [hidx]

end ComplexTensorKernelOps

end NumLean
