/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.Buffer
public import NumLean.Storage.Buffer.Build
public import NumLean.Storage.Buffer.BuildLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Interface.Host.TensorKernel

/-!
# `TensorKernelOps (Buffer K) K`

The generic structure `instTensorKernelOpsOfArrayType` (`NumLean/Interface/Host/Internal/TensorKernel.lean`)
serves any storage; this module has the `Buffer`-specific one. Neither is an instance: a storage and a scalar
declare theirs (`Interface/Host/TensorKernel.lean`, `Interface/Host/BufferTensorKernel.lean`).

The two structures have the same logical definitions: `Buffer.tensorMap` and `Buffer.tensorZip` are
`ArrayType.tensorMap` and `ArrayType.tensorZip` (equal by `rfl`), and the reductions are the generic
ones. They differ at run time only. When the layout covers the whole storage contiguously
(`layoutCount r shape == n.toUSize`, `layoutContiguous r shape xmap.stride`, offset `0`: the walk
visits the offsets `0, 1, …, n - 1` in order) the map is `Buffer.mapInPlace f xs.data` and the zip
is `Buffer.zipWithInPlace f xs.data ys.data`, with the layout of `ys` passing the same test. These
are in place when the input `xs` is exclusive, and otherwise read `xs` and write into fresh
uninitialised memory instead of copying `xs` first and overwriting the copy. Every other layout runs
the strided walk loops of `NumLean/Interface/Host/Internal/StridedTensorKernel.lean`, which update `xs.data`
(a copy if `xs` is shared) element by element.

The reductions write nothing, so `tensorMapMax` and `tensorMapSum` reuse the generic ones. The
instance is a table that drops the kernel tree, its parameters and the proof, as the generic ones do.

The scalar `HasFlatRepr` modules import `NumLean/Storage/Buffer*.lean` and
`NumLean/Interface/Host/Internal/Buffer.lean`, not this module: it needs `ROps` and the tensor
layer, so importing it from them would be an import cycle.
-/

@[expose] public section

namespace NumLean

open Tensor

namespace Buffer

variable {K : Type} {nb : Nat} [ByteRepr K nb] [NeZero nb] [ROps K] [HasDefaultFlatRepr K (Buffer K)]

/-- Run-time body of `Buffer.tensorMap`. If the layout is the whole storage in order, it is
`Buffer.mapInPlace`; otherwise `ArrayType.tensorMapImpl`. Logical definition: `ArrayType.tensorMap`.
Sound because a layout of `n` entries, contiguous from offset `0`, visits the entries `0, …, n - 1`
in storage order, which is what `Buffer.mapInPlace` does, and the result has the size of `xs`
(`tensorOfData`). -/
@[inline] unsafe def tensorMapImpl (f : K → K) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    Tensor K (Fin n) :=
  if layoutCount r shape == n.toUSize && layoutContiguous r shape xmap.stride
      && xmap.offsetUSize == 0 then
    ArrayType.tensorOfData (Buffer.mapInPlace f xs.data)
  else
    ArrayType.tensorMapImpl f xs xmap hxmap

/-- Run-time body of `Buffer.tensorZip`. If both layouts are the whole storage (of the same size)
in order, it is `Buffer.zipWithInPlace`; otherwise `ArrayType.tensorZipImpl`. Logical definition:
`ArrayType.tensorZip`. Sound because the test checks that both layouts cover `n` entries and `m = n`
(`layoutCount` is both `n.toUSize` and `m.toUSize`), contiguous from offset `0`, so the `lcProof` size
hypothesis of `Buffer.zipWithInPlace` holds and the entries pair up in storage order. -/
@[inline] unsafe def tensorZipImpl (f : K → K → K) {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) : Tensor K (Fin n) :=
  if layoutCount r shape == n.toUSize && layoutCount r shape == m.toUSize
      && layoutContiguous r shape xmap.stride && xmap.offsetUSize == 0
      && layoutContiguous r shape ymap.stride && ymap.offsetUSize == 0 then
    ArrayType.tensorOfData (Buffer.zipWithInPlace f xs.data ys.data lcProof)
  else
    ArrayType.tensorZipImpl f xs xmap hxmap ys ymap

/-- `f` on the entries of `xs` selected by the injective layout `xmap`. The logical body is
`ArrayType.tensorMap`; at run time a layout that is the whole storage in order runs
`Buffer.mapInPlace`. -/
@[implemented_by tensorMapImpl]
def tensorMap (f : K → K) {r : Rank} {n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (hxmap : xmap.Injective) : Tensor K (Fin n) :=
  ArrayType.tensorMap f xs xmap hxmap

/-- `f xᵢ yᵢ` into the entries of `xs` selected by the injective layout `xmap`. The logical body is
`ArrayType.tensorZip`; at run time two layouts that are the whole storage in order run
`Buffer.zipWithInPlace`. -/
@[implemented_by tensorZipImpl]
def tensorZip (f : K → K → K) {r : Rank} {m n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (hxmap : xmap.Injective) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) : Tensor K (Fin n) :=
  ArrayType.tensorZip f xs xmap hxmap ys ymap

end Buffer

/-- The construction of the instance `TensorKernelOps (Buffer K) K` (declared in
`Interface/Host/BufferTensorKernel.lean`). -/
@[instance_reducible]
def Internal.instTensorKernelOpsBuffer {K : Type} {nb : Nat} [ByteRepr K nb] [NeZero nb] [ROps K]
    [HasDefaultFlatRepr K (Buffer K)] : TensorKernelOps (Buffer K) K where
  tensorMap f _ _ _ := Buffer.tensorMap f
  tensorZip f _ _ _ := Buffer.tensorZip f
  tensorMapMax f _ _ _ := ArrayType.tensorMapMax f
  tensorMapSum f _ _ _ := ArrayType.tensorMapSum f

attribute [local instance] Internal.instTensorKernelOpsBuffer

/-- Lawful on every `Buffer`, floats included: the generic laws (the methods equal the generic ones
by `rfl`). Trusted: the `Buffer.mapInPlace`/`zipWithInPlace` fast path of `Buffer.tensorMap` and
`Buffer.tensorZip` computes `f` entry by entry in storage order, which is the order of the
specification on a layout that is the whole storage in order; see the module doc of
`NumLean/Interface/Host/Internal/TensorKernel.lean` for the tests that pin it. -/
instance instLawfulTensorKernelOpsBuffer {K : Type} {nb : Nat} [ByteRepr K nb] [NeZero nb]
    [ROps K] [HasDefaultFlatRepr K (Buffer K)] : LawfulTensorKernelOps (Buffer K) K where
  toVector_tensorMap := by intros; exact Tensor.Lemmas.toVector_ofVector _
  toVector_tensorZip := by intros; exact Tensor.Lemmas.toVector_ofVector _
  tensorMapMax_eq_foldl := by intros; rfl
  tensorMapSum_eq_vector_tensorSum := by intros; rfl

end NumLean
