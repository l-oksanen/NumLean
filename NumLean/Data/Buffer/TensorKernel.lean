module

public import NumLean.Data.Buffer.ArrayType
public import NumLean.Data.Buffer.InPlace
public import NumLean.Data.ArrayType.TensorKernel

/-!
# `TensorKernelOps (Buffer K) K`

The generic instance `instTensorKernelOpsOfArrayType` (`NumLean/Data/ArrayType/TensorKernel.lean`)
already serves `Buffer K`; this module adds a `Buffer`-specific instance on top of it, at default
priority so that it wins over the generic instance (`priority := low`).

The two instances have the same logical definitions: `Buffer.tensorMap` and `Buffer.tensorZip` are
`ArrayType.tensorMap` and `ArrayType.tensorZip` (equal by `rfl`), and the reductions are the generic
ones. They differ at run time only. When the layout covers the whole storage contiguously
(`layoutCount r shape == n.toUSize`, `layoutContiguous r shape xmap.stride`, offset `0`: the walk
visits the offsets `0, 1, …, n - 1` in order) the map is `Buffer.mapInPlace f xs.data` and the zip
is `Buffer.zipWithInPlace f xs.data ys.data`, with the layout of `ys` passing the same test. These
are in place when the input `xs` is exclusive, and otherwise read `xs` and write into fresh
uninitialised memory instead of copying `xs` first and overwriting the copy. Every other layout runs
the strided walk loops of `NumLean/Data/ArrayType/StridedTensorKernel.lean`, which update `xs.data`
(a copy if `xs` is shared) element by element.

The reductions write nothing, so `tensorMapMax` and `tensorMapSum` reuse the generic ones.

The module is not part of the `NumLean/Data/Buffer.lean` umbrella: the scalar `HasFlatRepr` modules
import that umbrella, and this module needs `ROps` and the tensor layer, which would be an import
cycle.
-/

@[expose] public section

namespace NumLean

open Tensor

namespace Buffer

variable {K : Type} {nb : Nat} [ByteRepr K nb] [NeZero nb] [ROps K] [HasDefaultFlatRepr K (Buffer K)]

/-- Run-time body of `Buffer.tensorMap`. If the layout is the whole storage in order, it is
`Buffer.mapInPlace`; otherwise `ArrayType.tensorMapImpl`. -/
@[inline] unsafe def tensorMapImpl {nparam : Nat} (f : K → K) (k : KernelExpr K 1 nparam)
    (params : Fin nparam → K) (hk : IsKernel₁ k params f) {r : Rank} {n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) : Tensor K (Fin n) :=
  if layoutCount r shape == n.toUSize && layoutContiguous r shape xmap.stride
      && xmap.offsetUSize == 0 then
    ArrayType.tensorOfData (Buffer.mapInPlace f xs.data)
  else
    ArrayType.tensorMapImpl f k params hk xs xmap hxmap

/-- Run-time body of `Buffer.tensorZip`. If both layouts are the whole storage (of the same size)
in order, it is `Buffer.zipWithInPlace`; otherwise `ArrayType.tensorZipImpl`. -/
@[inline] unsafe def tensorZipImpl {nparam : Nat} (f : K → K → K) (k : KernelExpr K 2 nparam)
    (params : Fin nparam → K) (hk : IsKernel₂ k params f) {r : Rank} {m n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    Tensor K (Fin n) :=
  if layoutCount r shape == n.toUSize && layoutCount r shape == m.toUSize
      && layoutContiguous r shape xmap.stride && xmap.offsetUSize == 0
      && layoutContiguous r shape ymap.stride && ymap.offsetUSize == 0 then
    ArrayType.tensorOfData (Buffer.zipWithInPlace f xs.data ys.data lcProof)
  else
    ArrayType.tensorZipImpl f k params hk xs xmap hxmap ys ymap

/-- `f` on the entries of `xs` selected by the injective layout `xmap`. The logical body is
`ArrayType.tensorMap`; at run time a layout that is the whole storage in order runs
`Buffer.mapInPlace`. -/
@[implemented_by tensorMapImpl]
def tensorMap {nparam : Nat} (f : K → K) (k : KernelExpr K 1 nparam)
    (params : Fin nparam → K) (hk : IsKernel₁ k params f) {r : Rank} {n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) : Tensor K (Fin n) :=
  ArrayType.tensorMap f k params hk xs xmap hxmap

/-- `f xᵢ yᵢ` into the entries of `xs` selected by the injective layout `xmap`. The logical body is
`ArrayType.tensorZip`; at run time two layouts that are the whole storage in order run
`Buffer.zipWithInPlace`. -/
@[implemented_by tensorZipImpl]
def tensorZip {nparam : Nat} (f : K → K → K) (k : KernelExpr K 2 nparam)
    (params : Fin nparam → K) (hk : IsKernel₂ k params f) {r : Rank} {m n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    Tensor K (Fin n) :=
  ArrayType.tensorZip f k params hk xs xmap hxmap ys ymap

end Buffer

/-- The element-wise maps and map-reductions on packed `Buffer` storage: the contiguous whole-storage
case runs `Buffer.mapInPlace`/`zipWithInPlace` (see the module doc). Default priority, so it wins
over the generic `low` instance. -/
instance instTensorKernelOpsBuffer {K : Type} {nb : Nat} [ByteRepr K nb] [NeZero nb] [ROps K]
    [HasDefaultFlatRepr K (Buffer K)] : TensorKernelOps (Buffer K) K where
  tensorMap := Buffer.tensorMap
  tensorZip := Buffer.tensorZip
  tensorMapMax := ArrayType.tensorMapMax
  tensorMapSum := ArrayType.tensorMapSum

/-- Lawful on every `Buffer`, floats included: the generic laws (the methods equal the generic ones
by `rfl`). -/
instance instLawfulTensorKernelOpsBuffer {K : Type} {nb : Nat} [ByteRepr K nb] [NeZero nb]
    [ROps K] [HasDefaultFlatRepr K (Buffer K)] : LawfulTensorKernelOps (Buffer K) K where
  toVector_tensorMap := by intros; exact Tensor.toVector_ofVector _
  toVector_tensorZip := by intros; exact Tensor.toVector_ofVector _
  tensorMapMax_eq_foldl := by intros; rfl
  tensorMapSum_eq_vector_tensorSum := by intros; rfl

end NumLean
