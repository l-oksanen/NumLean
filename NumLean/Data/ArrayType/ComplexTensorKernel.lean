module

public import NumLean.Interfaces.ComplexTensorKernel
public import NumLean.Data.ArrayType.StridedTensorKernel
public import NumLean.Data.Vector.TensorAlgebra.Lemmas

/-!
# `ComplexTensorKernelOps` for every `ArrayType`

One generic instance serves every storage `Ks` of complex scalars `K` with `[RCOps R K]`, as
`NumLean/Data/ArrayType/TensorKernel.lean` does for real scalars. The operations are the `Vector`
specifications (`Vector.tensorMap`, `Vector.tensorZip`, `Vector.tensorSum` of the mapped vector,
in the real scalar `R`) and the `Fin.foldl` of `ROps.max` over `f`, run through `Tensor.toVector`
and `Tensor.ofVector`, so each refinement law is `Tensor.toVector_ofVector` or `rfl`. At run time
each operation is an `unsafe` strided loop that calls `f` directly, the loops of
`NumLean/Data/ArrayType/StridedTensorKernel.lean` shared with the real instance, attached with
`@[implemented_by]`; the kernel tree, its two parameter vectors and the proof are ignored: a host
runs `f`.

The instance has `low` priority so that storage-specific instances take precedence. The lawful
instance holds on **every** storage, floats included, for the reason given in
`NumLean/Data/ArrayType/TensorKernel.lean`.
-/

@[expose] public section

namespace NumLean

namespace ArrayType

open Tensor

variable {Ks : Type} {K : Type} {R : Type} [ROps R] [RCOps R K] [ArrayType Ks K]
  [HasDefaultFlatRepr K Ks]

/-- `xs[xmap i] := f xs[xmap i]`: `Vector.tensorMap`. -/
@[implemented_by complexTensorMapImpl]
def complexTensorMap {nrparam ncparam : Nat} (f : K → K)
    (_k : ComplexKernelExpr R K 1 nrparam ncparam) (_rparams : Fin nrparam → R)
    (_cparams : Fin ncparam → K) (_hk : IsComplexKernel₁ _k _rparams _cparams f) {r : Rank}
    {n : Nat} {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) : Tensor K (Fin n) :=
  ofVector (Vector.tensorMap f xs.toVector xmap hxmap)

/-- `xs[xmap i] := f xs[xmap i] ys[ymap i]`: `Vector.tensorZip`. -/
@[implemented_by complexTensorZipImpl]
def complexTensorZip {nrparam ncparam : Nat} (f : K → K → K)
    (_k : ComplexKernelExpr R K 2 nrparam ncparam) (_rparams : Fin nrparam → R)
    (_cparams : Fin ncparam → K) (_hk : IsComplexKernel₂ _k _rparams _cparams f) {r : Rank}
    {m n : Nat} {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    Tensor K (Fin n) :=
  ofVector (Vector.tensorZip f xs.toVector xmap hxmap ys.toVector ymap)

/-- The maximum of the real-valued `f` over the `m + 1` entries of a rank-1 layout, folded left to
right from the first entry with `ROps.max`. -/
@[implemented_by complexTensorMapMaxImpl]
def complexTensorMapMax {nrparam ncparam : Nat} (f : K → R)
    (_k : RealKernelExpr R K 1 nrparam ncparam) (_rparams : Fin nrparam → R)
    (_cparams : Fin ncparam → K) (_hk : IsRealKernel₁ _k _rparams _cparams f) {m n : Nat}
    (xs : Tensor K (Fin n)) (xmap : Layout h(m + 1) h(n)) : R :=
  Fin.foldl m (fun acc i => ROps.max acc (f (xs.atLayout xmap (FinHTuple.ofFin i.succ))))
    (f (xs.atLayout xmap (FinHTuple.ofFin 0)))

/-- The sum, in `R`, of the real-valued `f` over the entries of a layout: `Vector.tensorSum` of
the mapped vector. -/
@[implemented_by complexTensorMapSumImpl]
def complexTensorMapSum {nrparam ncparam : Nat} (f : K → R)
    (_k : RealKernelExpr R K 1 nrparam ncparam) (_rparams : Fin nrparam → R)
    (_cparams : Fin ncparam → K) (_hk : IsRealKernel₁ _k _rparams _cparams f) {r : Rank}
    {n : Nat} {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : R :=
  Vector.tensorSum (xs.toVector.map f) xmap

end ArrayType

/-- The element-wise maps and map-reductions on every storage of complex scalars. Low priority:
storage-specific instances (a device storage that runs the tree) take precedence. -/
instance (priority := low) instComplexTensorKernelOpsOfArrayType {Ks : Type} {K : Type}
    {R : Type} [ROps R] [RCOps R K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] :
    ComplexTensorKernelOps Ks K where
  tensorMap := ArrayType.complexTensorMap
  tensorZip := ArrayType.complexTensorZip
  tensorMapMax := ArrayType.complexTensorMapMax
  tensorMapSum := ArrayType.complexTensorMapSum

/-- Lawful on every storage, floats included: the loops compute `f` in the order of the
specification (see the module doc). -/
instance instLawfulComplexTensorKernelOpsOfArrayType {Ks : Type} {K : Type} {R : Type}
    [ROps R] [RCOps R K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] :
    LawfulComplexTensorKernelOps Ks K where
  toVector_tensorMap := by intros; exact Tensor.toVector_ofVector _
  toVector_tensorZip := by intros; exact Tensor.toVector_ofVector _
  tensorMapMax_eq_foldl := by intros; rfl
  tensorMapSum_eq_vector_tensorSum := by intros; rfl

end NumLean
