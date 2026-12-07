/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.Internal.KernelEntries
public import NumLean.Interface.MapExpr.Basic
public import NumLean.Interface.MapExpr.BasicLemmas
public import NumLean.Interface.Spec.TensorAlgebraLemmas
public import NumLean.Interface.Spec.TensorKernelLemmas
public import NumLean.Storage.HostScalar

/-!
Interfaces for element-wise maps and map-reductions over tensors of real scalars
`Tensor K (Fin n)`, stored in any `ArrayType`, written so that a backend can run each one as a
single kernel.

Every method takes the function `f` **and** a kernel expression `k` with a proof `hk` that `k`
computes `f` (`IsMap₁`, `IsMap₂`, see `NumLean.Interface.MapExpr.Basic`); the user normally
leaves `k`, `params` and `hk` to the `compile_map` tactic.

* A **host** instance (CPU storage) runs `f` as a tight loop and ignores `k` and the parameters: no
  `MapExpr`, no closure, no boxed float in the loop (`Tests/IR/TensorKernelIR.lean`).
* A **device** instance (NumLeanOpenCL) runs `k` as a kernel of NumLean's kernel language through its
  `KernelOps` (`KernelLang.Ops.map`, `Ops.zip`, whose results are exactly `Vector.tensorMap f`,
  `Vector.tensorZip f` in the model of the device scalars), its maximum as the left fold of the law by one work
  item (`Ops.mapMax`) and its sum as a gather (`Ops.gatherMap`) and the device's parallel sum.
* **Compiled code of a tree** (`MapCode₁`, `MapCode₂`, at the end of this file): `Tensor.map` and
  `Tensor.zipWith` also take the code of the tree, found by instance search at the call site (`map_code`); on the
  host at `Float32`, `Float64` it is the kernel of the tree compiled to C at the call site
  (`Kernel/Host/MapCode.lean`), which runs from a size on, exactly `Vector.tensorMap f`.

The laws of `LawfulTensorKernelOps` mention only `f`, never `MapExpr.eval`, so they are the
specification a user reasons with. A device instance is **not** lawful: its sum is not the left fold of the law
bit for bit.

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
  tensorMap {nparam : Nat} (f : K → K) (k : MapExpr K 1 nparam) (params : Fin nparam → K)
    (hk : IsMap₁ k params f) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    Tensor K (Fin n)

  /-- Replace the entries of `xs` selected by the injective layout `xmap` by `f xᵢ yᵢ`, where `yᵢ`
  is the entry of `ys` at the same logical index under `ymap`. The first operand is the
  destination, as in `Buffer.zipWithInPlace`. -/
  tensorZip {nparam : Nat} (f : K → K → K) (k : MapExpr K 2 nparam) (params : Fin nparam → K)
    (hk : IsMap₂ k params f) {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) : Tensor K (Fin n)

  /-- The maximum of `f` over the `m + 1` entries selected by a rank-1 layout of `m + 1` entries
  (`ROps.max`, `NaN`-propagating). The layout has `m + 1` entries so that the maximum exists
  without a nonemptiness hypothesis, and it is rank 1 so that the entries have a first-to-last
  order, which the `Fin.foldl` of the law needs. -/
  tensorMapMax {nparam : Nat} (f : K → K) (k : MapExpr K 1 nparam) (params : Fin nparam → K)
    (hk : IsMap₁ k params f) {m n : Nat} (xs : Tensor K (Fin n))
    (xmap : Layout h(m + 1) h(n)) : K

  /-- The sum of `f` over the entries selected by a layout. -/
  tensorMapSum {nparam : Nat} (f : K → K) (k : MapExpr K 1 nparam) (params : Fin nparam → K)
    (hk : IsMap₁ k params f) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : K

  /-- **The certificate of a host scalar** (`HostScalar`, `Storage/HostScalar.lean`): `some` at `Float32` and
  `Float64` with their `Buffer` storage, whose instances carry the certificate NumLean makes; `none` (the default)
  at every other scalar. No logical definition reads it: the compiled code of the host's launches of generic code
  does (`Kernel/Host/Jit/KernelOps.lean`), to run the compiled kernels at a host scalar and the class methods as
  they are otherwise. -/
  hostScalar : Option (HostScalar K Ks) := none


/--
Laws relating `TensorKernelOps` implementations to their `Vector` counterparts.

Each law is stated against `f` only (never `MapExpr.eval`), so it fixes what a host instance
computes: `tensorMap` and `tensorZip` are `Vector.tensorMap`/`Vector.tensorZip`, `tensorMapMax` is
the left fold of `ROps.max` over `f` of the entries in layout order, starting at the first entry
(as `Tensor.maxEntry`), and `tensorMapSum` is `Vector.tensorSum` of the mapped vector, so the sum
needs no new floating-point law. A device instance is not lawful: its sum adds in another order.
The specification is `NumLean/Interface/Spec/TensorKernel.lean`. The instances are listed in `NumLean/Interface/Host.lean`.
-/
@[hierarchy_graph algebra_lawful]
class LawfulTensorKernelOps (Ks : Type) (K : Type)
    [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorKernelOps Ks K] : Prop where

  toVector_tensorMap {nparam : Nat} (f : K → K) (k : MapExpr K 1 nparam)
    (params : Fin nparam → K) (hk : IsMap₁ k params f)
    {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    (TensorKernelOps.tensorMap (Ks := Ks) f k params hk xs xmap hxmap).toVector
    =
    Vector.tensorMap f xs.toVector xmap hxmap

  toVector_tensorZip {nparam : Nat} (f : K → K → K) (k : MapExpr K 2 nparam)
    (params : Fin nparam → K) (hk : IsMap₂ k params f)
    {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    (TensorKernelOps.tensorZip (Ks := Ks) f k params hk xs xmap hxmap ys ymap).toVector
    =
    Vector.tensorZip f xs.toVector xmap hxmap ys.toVector ymap

  tensorMapMax_eq_foldl {nparam : Nat} (f : K → K) (k : MapExpr K 1 nparam)
    (params : Fin nparam → K) (hk : IsMap₁ k params f)
    {m n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout h(m + 1) h(n)) :
    TensorKernelOps.tensorMapMax (Ks := Ks) f k params hk xs xmap
    =
    Fin.foldl m
      (fun acc i => ROps.max acc (f (xs.atLayout xmap (FinHTuple.ofFin i.succ))))
      (f (xs.atLayout xmap (FinHTuple.ofFin 0)))

  tensorMapSum_eq_vector_tensorSum {nparam : Nat} (f : K → K) (k : MapExpr K 1 nparam)
    (params : Fin nparam → K) (hk : IsMap₁ k params f)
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

section Unary

variable {nparam : Nat} (f : K → K) (k : MapExpr K 1 nparam) (params : Fin nparam → K)
  (hk : IsMap₁ k params f)

@[simp]
theorem getElem_tensorMap {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (idx : Nat) (hidx : idx < n) :
    (tensorMap (Ks := Ks) f k params hk xs xmap hxmap)[idx]
    =
    if _hi : idx ∈ xmap.rangeNat then
      f xs[idx]
    else
      xs[idx] := by
  exact Tensor.Lemmas.getElem_of_toVector_eq_tensorMap
    (LawfulTensorKernelOps.toVector_tensorMap ..) idx hidx

@[simp mid+1]
theorem getElem_tensorMap_id {n : Nat}
    (xs : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorMap (Ks := Ks) f k params hk xs (Layout.id h(n)) (Layout.Lemmas.injective_id h(n)))[idx]
    =
    f xs[idx] := by
  simp [hidx]

end Unary

section Binary

variable {nparam : Nat} (f : K → K → K) (k : MapExpr K 2 nparam) (params : Fin nparam → K)
  (hk : IsMap₂ k params f)

@[simp]
theorem getElem_tensorZip {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (idx : Nat) (hidx : idx < n) :
    (tensorZip (Ks := Ks) f k params hk xs xmap hxmap ys ymap)[idx]
    =
    if hi : idx ∈ xmap.rangeNat then
      f xs[idx] ys[ymap (xmap.rangeNatInv idx hi)]
    else
      xs[idx] := by
  exact Tensor.Lemmas.getElem_of_toVector_eq_tensorZip
    (LawfulTensorKernelOps.toVector_tensorZip ..) idx hidx

@[simp mid+1]
theorem getElem_tensorZip_id {n : Nat}
    (xs ys : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorZip (Ks := Ks) f k params hk xs (Layout.id h(n)) (Layout.Lemmas.injective_id h(n))
      ys (Layout.id h(n)))[idx]
    =
    f xs[idx] ys[idx] := by
  simp [hidx]

end Binary

end TensorKernelOps

/-! ## Compiled code of a tree: `MapCode₁`, `MapCode₂`

A tree `k` that `compile_map` finds at a call site at a concrete scalar can have compiled code: a backend registers
it by instance search (`Kernel/Host/Compiled/Registry.lean`: `@[kernel_extern]` declares `Host.HasFamilyCode` of the kernel
of the tree, and the host's instances of `MapCode₁`, `MapCode₂` read it; `map_code` at the call site compiles the
kernel). `Tensor.map`, `Tensor.zipWith` take a `MapCode₁`, `MapCode₂` filled by `map_code` and run it when it is
there (`TensorKernelOps.tensorMapCode`, `tensorZipCode`), and the instance of `TensorKernelOps` otherwise. The
default instance (low priority) has no code: generic code, and every storage without a backend that compiles, runs
`TensorKernelOps`.

The law of the code is exact, the law of `LawfulTensorKernelOps`: `Vector.tensorMap f`, `Vector.tensorZip f`.
`f` is an argument of the run, so a backend may run the Lean function itself where it does not run the code. -/

/-- **A run of the map of the tree `k` on the storage `Ks`**, with its law: what a backend registers for a tree
that it compiled. -/
structure MapRun₁ (Ks : Type) {K : Type} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] {nparam : Nat}
    (k : MapExpr K 1 nparam) where
  /-- The entries of `xs` selected by the injective layout `xmap` replaced by `f` of themselves. -/
  run (f : K → K) (params : Fin nparam → K) (hk : IsMap₁ k params f) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) : Tensor K (Fin n)
  /-- It is `Vector.tensorMap f`. -/
  toVector_run (f : K → K) (params : Fin nparam → K) (hk : IsMap₁ k params f) {r : Rank} {n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    (run f params hk xs xmap hxmap).toVector = Vector.tensorMap f xs.toVector xmap hxmap

/-- **A run of the zip of the tree `k` on the storage `Ks`**, with its law. -/
structure MapRun₂ (Ks : Type) {K : Type} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] {nparam : Nat}
    (k : MapExpr K 2 nparam) where
  /-- The entries of `xs` selected by the injective layout `xmap` replaced by `f xᵢ yᵢ`. -/
  run (f : K → K → K) (params : Fin nparam → K) (hk : IsMap₂ k params f) {r : Rank} {m n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) : Tensor K (Fin n)
  /-- It is `Vector.tensorZip f`. -/
  toVector_run (f : K → K → K) (params : Fin nparam → K) (hk : IsMap₂ k params f) {r : Rank} {m n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    (run f params hk xs xmap hxmap ys ymap).toVector = Vector.tensorZip f xs.toVector xmap hxmap ys.toVector ymap

/-- **The compiled code of the map of the tree `k` on the storage `Ks`**, or none: found by instance search, filled
at the call site by `map_code`. -/
class MapCode₁ (Ks : Type) {K : Type} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] {nparam : Nat}
    (k : MapExpr K 1 nparam) where
  /-- The run of the code, if any. -/
  run? : Option (MapRun₁ Ks k)

/-- **The compiled code of the zip of the tree `k` on the storage `Ks`**, or none. -/
class MapCode₂ (Ks : Type) {K : Type} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] {nparam : Nat}
    (k : MapExpr K 2 nparam) where
  /-- The run of the code, if any. -/
  run? : Option (MapRun₂ Ks k)

/-- No code: `TensorKernelOps` runs the map. -/
instance (priority := low) MapCode₁.none {Ks K : Type} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
    {nparam : Nat} (k : MapExpr K 1 nparam) : MapCode₁ Ks k := ⟨Option.none⟩

/-- No code: `TensorKernelOps` runs the zip. -/
instance (priority := low) MapCode₂.none {Ks K : Type} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
    {nparam : Nat} (k : MapExpr K 2 nparam) : MapCode₂ Ks k := ⟨Option.none⟩

/-- **The code of the map of a tree at a call site**: the instance of `MapCode₁ Ks k` (`MapCode₂`). A backend that
compiles adds its own rules first (the host at `Float32`, `Float64`: `Kernel/Host/MapCode.lean`), which compile the
kernel of the tree at the call site and register it. Meant as a default argument after `compile_map`:
`(c : MapCode₁ Ks k := by map_code)`. -/
elab "map_code" : tactic => do
  Lean.Elab.Tactic.evalTactic (← `(tactic| exact inferInstance))

namespace TensorKernelOps

variable {Ks : Type} {K : Type} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorKernelOps Ks K]

/-- **The map with the code of the tree**: the run of the code when there is one, `tensorMap` otherwise. -/
@[inline] def tensorMapCode {nparam : Nat} {k : MapExpr K 1 nparam} (c : MapCode₁ Ks k) (f : K → K)
    (params : Fin nparam → K) (hk : IsMap₁ k params f) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) : Tensor K (Fin n) :=
  match c.run? with
  | some m => m.run f params hk xs xmap hxmap
  | Option.none => tensorMap f k params hk xs xmap hxmap

/-- **The zip with the code of the tree**: the run of the code when there is one, `tensorZip` otherwise. -/
@[inline] def tensorZipCode {nparam : Nat} {k : MapExpr K 2 nparam} (c : MapCode₂ Ks k) (f : K → K → K)
    (params : Fin nparam → K) (hk : IsMap₂ k params f) {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) : Tensor K (Fin n) :=
  match c.run? with
  | some m => m.run f params hk xs xmap hxmap ys ymap
  | Option.none => tensorZip f k params hk xs xmap hxmap ys ymap

variable [LawfulTensorKernelOps Ks K]

/-- **The map with the code of the tree is `Vector.tensorMap f`**, whatever the code. -/
theorem toVector_tensorMapCode {nparam : Nat} {k : MapExpr K 1 nparam} (c : MapCode₁ Ks k) (f : K → K)
    (params : Fin nparam → K) (hk : IsMap₁ k params f) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    (tensorMapCode c f params hk xs xmap hxmap).toVector = Vector.tensorMap f xs.toVector xmap hxmap := by
  unfold tensorMapCode
  split
  · exact MapRun₁.toVector_run _ f params hk xs xmap hxmap
  · exact LawfulTensorKernelOps.toVector_tensorMap f k params hk xs xmap hxmap

/-- **The zip with the code of the tree is `Vector.tensorZip f`**, whatever the code. -/
theorem toVector_tensorZipCode {nparam : Nat} {k : MapExpr K 2 nparam} (c : MapCode₂ Ks k) (f : K → K → K)
    (params : Fin nparam → K) (hk : IsMap₂ k params f) {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) :
    (tensorZipCode c f params hk xs xmap hxmap ys ymap).toVector
      = Vector.tensorZip f xs.toVector xmap hxmap ys.toVector ymap := by
  unfold tensorZipCode
  split
  · exact MapRun₂.toVector_run _ f params hk xs xmap hxmap ys ymap
  · exact LawfulTensorKernelOps.toVector_tensorZip f k params hk xs xmap hxmap ys ymap

open Classical in
@[simp]
theorem getElem_tensorMapCode {nparam : Nat} {k : MapExpr K 1 nparam} (c : MapCode₁ Ks k) (f : K → K)
    (params : Fin nparam → K) (hk : IsMap₁ k params f) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (tensorMapCode c f params hk xs xmap hxmap)[idx]
    =
    if _hi : idx ∈ xmap.rangeNat then f xs[idx] else xs[idx] :=
  Tensor.Lemmas.getElem_of_toVector_eq_tensorMap (toVector_tensorMapCode c f params hk xs xmap hxmap) idx hidx

open Classical in
@[simp]
theorem getElem_tensorZipCode {nparam : Nat} {k : MapExpr K 2 nparam} (c : MapCode₂ Ks k) (f : K → K → K)
    (params : Fin nparam → K) (hk : IsMap₂ k params f) {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) (idx : Nat) (hidx : idx < n) :
    (tensorZipCode c f params hk xs xmap hxmap ys ymap)[idx]
    =
    if hi : idx ∈ xmap.rangeNat then f xs[idx] ys[ymap (xmap.rangeNatInv idx hi)] else xs[idx] :=
  Tensor.Lemmas.getElem_of_toVector_eq_tensorZip (toVector_tensorZipCode c f params hk xs xmap hxmap ys ymap)
    idx hidx

@[simp mid+1]
theorem getElem_tensorMapCode_id {nparam : Nat} {k : MapExpr K 1 nparam} (c : MapCode₁ Ks k) (f : K → K)
    (params : Fin nparam → K) (hk : IsMap₁ k params f) {n : Nat} (xs : Tensor K (Fin n)) (idx : Nat)
    (hidx : idx < n) :
    (tensorMapCode c f params hk xs (Layout.id h(n)) (Layout.Lemmas.injective_id h(n)))[idx] = f xs[idx] := by
  simp [hidx]

@[simp mid+1]
theorem getElem_tensorZipCode_id {nparam : Nat} {k : MapExpr K 2 nparam} (c : MapCode₂ Ks k) (f : K → K → K)
    (params : Fin nparam → K) (hk : IsMap₂ k params f) {n : Nat} (xs ys : Tensor K (Fin n)) (idx : Nat)
    (hidx : idx < n) :
    (tensorZipCode c f params hk xs (Layout.id h(n)) (Layout.Lemmas.injective_id h(n)) ys
      (Layout.id h(n)))[idx] = f xs[idx] ys[idx] := by
  simp [hidx]

end TensorKernelOps

end NumLean
