/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.ComplexTensorKernel
public import NumLean.Interface.TensorKernel
public import NumLean.Interface.Host.Internal.StridedTensorKernel
public import NumLean.Interface.Spec.TensorAlgebraLemmas
public import NumLean.Interface.Spec.TensorKernelLemmas

/-!
# `TensorKernelOps` and `ComplexTensorKernelOps` for every `ArrayType`

One kernel-free set of logical definitions (`ArrayType.tensorMap`, `tensorZip`, `tensorMapMax`,
`tensorMapSum`) serves every storage `Ks` of scalars `K`, real and complex alike. The operations
are the `Vector` specifications (`Vector.tensorMap`, `Vector.tensorZip`, `Vector.tensorSum` of the
mapped vector) and the `Fin.foldl` of `ROps.max` over `f`, run through `Tensor.toVector` and
`Tensor.ofVector`, so each refinement law is `Tensor.Lemmas.toVector_ofVector` or `rfl`. The reductions
take a result type `R`: `R = K` for the real instance, the real scalar of `K` for the complex one.
At run time each operation is an `unsafe` strided loop that calls `f` directly
(`NumLean/Interface/Host/Internal/StridedTensorKernel.lean`), attached with `@[implemented_by]`.

The two structures (`instTensorKernelOpsOfArrayType`,
`instComplexTensorKernelOpsOfArrayType`) are tables over these definitions: they drop the kernel
tree `k`, its parameters and the proof, since a host runs `f`. The real one is a definition that a storage
declares its instance with (`Interface/Host/TensorKernel.lean`); the complex one is an instance of `low`
priority, the only one of the library.

Unlike `LawfulTensorRingOps`, which is registered only at the specification storage `Array K`
because the float loops add in an order that differs from any mathematical sum, the lawful
instances here hold on **every** storage, floats included. The laws only say what the loops
compute: `f` applied entry by entry, the maximum folded left to right from the first entry, and
the sum in the order of `Vector.tensorSum`; the loops visit the entries in exactly that order. A
device instance that evaluates the tree `k` is not lawful (its `exp`/`sin` differ from the host's).

**Trusted.** Nothing in the logic checks that the `implemented_by` loops do what the laws say. The
assumption is that the strided loops and the `Buffer.mapInPlace`/`zipWithInPlace` fast path compute `f`
entry by entry, and the reductions in the order of the specifications: `Tensor.walk1`/`walk2` visit
the index space in the order of the `Fold.fold` over `0...shape`, and the accumulators are folded left to
right from one `0` or from the first entry. The tests that pin it compare the compiled results bit for
bit with the specifications: `Tests/Interface/TensorKernelLayouts.lean`,
`Tests/Interface/ComplexTensorKernelLayouts.lean`, `Tests/Interface/TensorKernelBuffer.lean`,
`Tests/Tensor/TensorMapEval.lean` and `Tests/Tensor/ComplexTensorMap.lean` (the complex maps, the
maximum modulus and the Frobenius sum), and `Tests/IR/TensorKernelIR.lean` and
`Tests/IR/ComplexTensorKernelIR.lean` check that the loops have no tree, closure or boxing.
-/

@[expose] public section

namespace NumLean

namespace ArrayType

open Tensor

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks]

/-- `xs[xmap i] := f xs[xmap i]`: `Vector.tensorMap`. -/
@[implemented_by tensorMapImpl]
def tensorMap (f : K → K) {r : Rank} {n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (hxmap : xmap.Injective) : Tensor K (Fin n) :=
  ofVector (Vector.tensorMap f xs.toVector xmap hxmap)

/-- `xs[xmap i] := f xs[xmap i] ys[ymap i]`: `Vector.tensorZip`. -/
@[implemented_by tensorZipImpl]
def tensorZip (f : K → K → K) {r : Rank} {m n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (hxmap : xmap.Injective) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) : Tensor K (Fin n) :=
  ofVector (Vector.tensorZip f xs.toVector xmap hxmap ys.toVector ymap)

/-- The maximum in `R` of `f` over the `m + 1` entries of a rank-1 layout, folded left to right
from the first entry with `ROps.max`. -/
@[implemented_by tensorMapMaxImpl]
def tensorMapMax {R : Type} [ROps R] (f : K → R) {m n : Nat} (xs : Tensor K (Fin n))
    (xmap : Layout h(m + 1) h(n)) : R :=
  Fin.foldl m (fun acc i => ROps.max acc (f (xs.atLayout xmap (FinHTuple.ofFin i.succ))))
    (f (xs.atLayout xmap (FinHTuple.ofFin 0)))

/-- The sum in `R` of `f` over the entries of a layout: `Vector.tensorSum` of the mapped
vector. -/
@[implemented_by tensorMapSumImpl]
def tensorMapSum {R : Type} [Add R] [Zero R] (f : K → R) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : R :=
  Vector.tensorSum (xs.toVector.map f) xmap

end ArrayType

/-- The construction of the instance `TensorKernelOps Ks K` (declared in
`Interface/Host/TensorKernel.lean`). -/
@[instance_reducible]
def Internal.instTensorKernelOpsOfArrayType {Ks : Type} {K : Type} [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] [ROps K] : TensorKernelOps Ks K where
  tensorMap f _ _ _ := ArrayType.tensorMap f
  tensorZip f _ _ _ := ArrayType.tensorZip f
  tensorMapMax f _ _ _ := ArrayType.tensorMapMax f
  tensorMapSum f _ _ _ := ArrayType.tensorMapSum f

attribute [local instance] Internal.instTensorKernelOpsOfArrayType

/-- Lawful on every storage, floats included: the laws only fix the evaluation order (`f` entry by
entry, the sum as `Vector.tensorSum`, the maximum as a left `Fin.foldl`), and they add no arithmetic law.
Trusted: the `implemented_by` loops of `ArrayType.tensorMap`, `tensorZip`, `tensorMapMax` and
`tensorMapSum` run in that order, as pinned by the tests named in the module doc. -/
instance instLawfulTensorKernelOpsOfArrayType {Ks : Type} {K : Type} [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] [ROps K] : LawfulTensorKernelOps Ks K where
  toVector_tensorMap := by intros; exact Tensor.Lemmas.toVector_ofVector _
  toVector_tensorZip := by intros; exact Tensor.Lemmas.toVector_ofVector _
  tensorMapMax_eq_foldl := by intros; rfl
  tensorMapSum_eq_vector_tensorSum := by intros; rfl

/-- The construction of the instance `ComplexTensorKernelOps Ks K` (declared in
`Interface/Host/TensorKernel.lean`). -/
@[instance_reducible] def Internal.instComplexTensorKernelOpsOfArrayType {Ks : Type} {K : Type}
    {R : Type} [ROps R] [RCOps R K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] : ComplexTensorKernelOps Ks K where
  tensorMap f _ _ _ _ := ArrayType.tensorMap f
  tensorZip f _ _ _ _ := ArrayType.tensorZip f
  tensorMapMax f _ _ _ _ := ArrayType.tensorMapMax f
  tensorMapSum f _ _ _ _ := ArrayType.tensorMapSum f

attribute [local instance] Internal.instComplexTensorKernelOpsOfArrayType

/-- Lawful on every storage, floats included, for the same reason as `instLawfulTensorKernelOpsOfArrayType`
(the maps, and the reductions with a real result, only fix the evaluation order). Trusted: the same
`implemented_by` loops run in that order, as pinned by the tests named in the module doc. -/
instance instLawfulComplexTensorKernelOpsOfArrayType {Ks : Type} {K : Type} {R : Type}
    [ROps R] [RCOps R K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] :
    LawfulComplexTensorKernelOps Ks K where
  toVector_tensorMap := by intros; exact Tensor.Lemmas.toVector_ofVector _
  toVector_tensorZip := by intros; exact Tensor.Lemmas.toVector_ofVector _
  tensorMapMax_eq_foldl := by intros; rfl
  tensorMapSum_eq_vector_tensorSum := by intros; rfl

end NumLean
