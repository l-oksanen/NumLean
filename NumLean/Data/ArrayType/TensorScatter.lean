module

public import NumLean.Interfaces.TensorScatter
public import NumLean.Data.ArrayType.Impl.TensorType
public import NumLean.Data.Tensor.LoopShape

/-!
# `TensorScatterAddOps` for every `ArrayType`

Ordered scatter-add: the logical definition is the `Vector` fold `Vector.tensorScatterAdd` run
through `Tensor.toVector`/`Tensor.ofVector`. At run time it is an `unsafe` `USize`-stride loop over
`ArrayType.uget`/`uset` (`@[implemented_by]`), a port of the earlier `Float`-specific kernel: the
axes before the last loop with `for_all` and recurse (outer axes first), the last axis is a
count-down loop advancing both offsets by their strides, so destinations that are visited several
times are updated left to right, in the traversal order of the specification.

The instance has `low` priority (storage-specific kernels take precedence). The lawful instance is
registered only at the specification storage `Array K`: the ordered accumulation is observable for
floating-point scalars, so float storages deliberately have no `LawfulTensorScatterAddOps`.
-/

@[expose] public section

namespace NumLean

namespace ArrayType

open Tensor

set_option backward.do.legacy false

section Loops

variable {Ks : Type} {K : Type} [ArrayType Ks K] [Add K]

/-- `dst[dstIdx] := dst[dstIdx] + src[srcIdx]` for `count` strided pairs, left to right. -/
@[specialize] unsafe def scatterStrided (src : Ks) (srcIdx srcStride : USize) (dst : Ks)
    (dstIdx dstStride : USize) (count : USize) : Ks :=
  if count == 0 then
    dst
  else
    let y := ArrayType.uget dst dstIdx lcProof + ArrayType.uget src srcIdx lcProof
    scatterStrided src (srcIdx + srcStride) srcStride (ArrayType.uset dst dstIdx y lcProof)
      (dstIdx + dstStride) dstStride (count - 1)

/-- Ordered scatter-add from axis `dim` on. The recursive loops visit the outer logical axes
before the inner ones, matching `for_all i in 0...shape`. -/
@[specialize] unsafe def scatterRec {r : Nat} (dim : Nat) (shape : Vector USize r)
    (src : Ks) (srcOff : USize) (srcStrides : Vector USize r)
    (dst : Ks) (dstOff : USize) (dstStrides : Vector USize r) : Ks := Id.run do
  let mut dst := dst
  if dim + 1 < r then
    let size := shape[dim]!
    let srcStride := srcStrides[dim]!
    let dstStride := dstStrides[dim]!
    for_all i in 0...size do
      dst := scatterRec (dim + 1) shape src (srcOff + i * srcStride) srcStrides
        dst (dstOff + i * dstStride) dstStrides
  else if dim < r then
    dst := scatterStrided src srcOff srcStrides[dim]! dst dstOff dstStrides[dim]! shape[dim]!
  return dst

end Loops

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [Add K]

/-- Run-time body of `ArrayType.tensorScatterAdd` (ordered scatter-add through two layouts),
attached with `@[implemented_by]`. Offsets and strides are `USize` (from
`loopShape`/`loopStrides`) and elements are read with `ArrayType.uget`/`uset` with `lcProof`
bounds: sound because arrays have fewer than `USize.size` elements and the offsets stay in
range by the layout hypotheses of the logical function. The result is wrapped by
`tensorOfData`, which trusts that the size of `dst` is kept. -/
@[inline] unsafe def tensorScatterAddImpl {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) : Tensor K (Fin m) :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let srcOff := srcMap.offset.toScalar.toUSize
  let srcStrides := loopStrides (srcMap.stride.toVector.map (·.toScalar.toUSize))
  let dstOff := dstMap.offset.toScalar.toUSize
  let dstStrides := loopStrides (dstMap.stride.toVector.map (·.toScalar.toUSize))
  tensorOfData (scatterRec 0 shape src.data srcOff srcStrides dst.data dstOff dstStrides)

/-- Ordered scatter-add through arbitrary layouts: `dst[dstMap i] := dst[dstMap i] + src[srcMap i]`
for `i` in `for_all` traversal order of the shape. Repeated destinations are updated repeatedly. -/
@[implemented_by tensorScatterAddImpl]
def tensorScatterAdd {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) : Tensor K (Fin m) :=
  ofVector (Vector.tensorScatterAdd src.toVector srcMap dst.toVector dstMap)

theorem toVector_tensorScatterAdd {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) :
    (tensorScatterAdd src srcMap dst dstMap).toVector =
      Vector.tensorScatterAdd src.toVector srcMap dst.toVector dstMap :=
  Tensor.toVector_ofVector _

end ArrayType

/-- Ordered scatter-add on every storage of scalars. Low priority: storage-specific instances
take precedence. -/
instance (priority := low) instTensorScatterAddOpsOfArrayType {Ks : Type} {K : Type} [Add K]
    [ArrayType Ks K] [HasDefaultFlatRepr K Ks] : TensorScatterAddOps Ks K where
  tensorScatterAdd := ArrayType.tensorScatterAdd

/-- Lawful at the specification storage `Array K` (`ℝ`, `ℂ`). There is deliberately no lawful
instance for `Buffer` storages: float accumulation order is observable. -/
instance instLawfulTensorScatterAddOpsArray {K : Type} [Add K] [HasDefaultFlatRepr K (Array K)] :
    LawfulTensorScatterAddOps (Array K) K where
  toVector_tensorScatterAdd := ArrayType.toVector_tensorScatterAdd

end NumLean
