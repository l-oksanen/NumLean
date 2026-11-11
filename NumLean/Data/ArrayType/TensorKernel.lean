module

public import NumLean.Interfaces.TensorKernel
public import NumLean.Data.ArrayType.StridedTensorKernel
public import NumLean.Data.Vector.TensorAlgebra.Lemmas

/-!
# `TensorKernelOps` for every `ArrayType`

One generic instance serves every storage `Ks` of scalars `K` with `[ROps K]`. The operations are
the `Vector` specifications (`Vector.tensorMap`, `Vector.tensorZip`, `Vector.tensorSum` of the
mapped vector) and the `Fin.foldl` of `ROps.max` over `f`, run through `Tensor.toVector` and
`Tensor.ofVector`, so each refinement law is `Tensor.toVector_ofVector` or `rfl`. At run time
each operation is an `unsafe` strided loop that calls `f` directly
(`NumLean/Data/ArrayType/StridedTensorKernel.lean`), attached with `@[implemented_by]`; the
kernel tree `k`, its parameters and the proof are ignored: a host runs `f`.

The instance has `low` priority so that storage-specific instances (a device storage that runs
the tree, a native host kernel) take precedence.

Unlike `LawfulTensorRingOps`, which is registered only at the specification storage `Array K`
because the float loops add in an order that differs from any mathematical sum, the lawful
instance here holds on **every** storage, floats included. The laws only say what the loops
compute: `f` applied entry by entry, the maximum folded left to right from the first entry, and
the sum in the order of `Vector.tensorSum`; the loops visit the entries in exactly that order. A
device instance that evaluates the tree `k` is not lawful (its `exp`/`sin` differ from the host's).
-/

@[expose] public section

namespace NumLean

namespace ArrayType

open Tensor

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [ROps K]

/-- `xs[xmap i] := f xs[xmap i]`: `Vector.tensorMap`. -/
@[implemented_by tensorMapImpl]
def tensorMap {nparam : Nat} (f : K → K) (_k : KernelExpr K 1 nparam)
    (_params : Fin nparam → K) (_hk : IsKernel₁ _k _params f) {r : Rank} {n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) : Tensor K (Fin n) :=
  ofVector (Vector.tensorMap f xs.toVector xmap hxmap)

/-- `xs[xmap i] := f xs[xmap i] ys[ymap i]`: `Vector.tensorZip`. -/
@[implemented_by tensorZipImpl]
def tensorZip {nparam : Nat} (f : K → K → K) (_k : KernelExpr K 2 nparam)
    (_params : Fin nparam → K) (_hk : IsKernel₂ _k _params f) {r : Rank} {m n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    Tensor K (Fin n) :=
  ofVector (Vector.tensorZip f xs.toVector xmap hxmap ys.toVector ymap)

/-- The maximum of `f` over the `m + 1` entries of a rank-1 layout, folded left to right from the
first entry with `ROps.max`. -/
@[implemented_by tensorMapMaxImpl]
def tensorMapMax {nparam : Nat} (f : K → K) (_k : KernelExpr K 1 nparam)
    (_params : Fin nparam → K) (_hk : IsKernel₁ _k _params f) {m n : Nat}
    (xs : Tensor K (Fin n)) (xmap : Layout h(m + 1) h(n)) : K :=
  Fin.foldl m (fun acc i => ROps.max acc (f (xs.atLayout xmap (FinHTuple.ofFin i.succ))))
    (f (xs.atLayout xmap (FinHTuple.ofFin 0)))

/-- The sum of `f` over the entries of a layout: `Vector.tensorSum` of the mapped vector. -/
@[implemented_by tensorMapSumImpl]
def tensorMapSum {nparam : Nat} (f : K → K) (_k : KernelExpr K 1 nparam)
    (_params : Fin nparam → K) (_hk : IsKernel₁ _k _params f) {r : Rank} {n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : K :=
  Vector.tensorSum (xs.toVector.map f) xmap

end ArrayType

/-- The element-wise maps and map-reductions on every storage of scalars. Low priority:
storage-specific instances (a device storage that runs the tree) take precedence. -/
instance (priority := low) instTensorKernelOpsOfArrayType {Ks : Type} {K : Type} [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] [ROps K] : TensorKernelOps Ks K where
  tensorMap := ArrayType.tensorMap
  tensorZip := ArrayType.tensorZip
  tensorMapMax := ArrayType.tensorMapMax
  tensorMapSum := ArrayType.tensorMapSum

/-- Lawful on every storage, floats included: the loops compute `f` in the order of the
specification (see the module doc). -/
instance instLawfulTensorKernelOpsOfArrayType {Ks : Type} {K : Type} [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] [ROps K] : LawfulTensorKernelOps Ks K where
  toVector_tensorMap := by intros; exact Tensor.toVector_ofVector _
  toVector_tensorZip := by intros; exact Tensor.toVector_ofVector _
  tensorMapMax_eq_foldl := by intros; rfl
  tensorMapSum_eq_vector_tensorSum := by intros; rfl

end NumLean
