/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.HTuple
public import NumLean.Index.Layout
public import NumLean.Index.FinHTuple.MapLemmas

/-!
# Run-time descriptors of the native kernels

`pushTo` and `pushAllTo` (with the recursive `pushToRec`, `pushAllToRec`) serialise a shape, an
offset or a tuple of strides into the flat `Array Nat` descriptor that the native kernels take. They
serve `HTuple` in `NumLean/Index/HTuple.lean`.
-/

@[expose] public section

namespace NumLean

namespace HTuple

/-- Append the leaves of `x` to `acc` in row-major axis order, by recursion on the profile.
`pushTo` is the `@[inline]` entry of this function. -/
def pushToRec : {p : Profile} → HTuple Nat p → Array Nat → Array Nat
  | _, .unit, acc => acc
  | _, .leaf n, acc => acc.push n
  | _, .prod x y, acc => y.pushToRec (x.pushToRec acc)

/-- Append the leaves of `x` to `acc` in row-major axis order: the serialisation of a shape or an
offset into the flat `Array Nat` descriptor of the native kernels.

The first level of `pushToRec` is unfolded and `@[inline]`: the native `Complex64` kernels call it
eight times per `gemv`, and a call to a function of another module (which clang cannot inline) cost
about 10 ns per call of a 1x1 `gemv`. -/
@[inline] def pushTo {p : Profile} (x : HTuple Nat p) (acc : Array Nat) : Array Nat :=
  match x with
  | .unit => acc
  | .leaf n => acc.push n
  | .prod x y => y.pushToRec (x.pushToRec acc)

/-- Append the leaves of every entry of `x` to `acc` in row-major axis order, by recursion on the
profile of `x`. `pushAllTo` is the `@[inline]` entry of this function. -/
def pushAllToRec : {p q : Profile} → HTuple (HTuple Nat q) p → Array Nat → Array Nat
  | _, _, .unit, acc => acc
  | _, _, .leaf s, acc => s.pushToRec acc
  | _, _, .prod x y, acc => y.pushAllToRec (x.pushAllToRec acc)

/-- Append the leaves of every entry of `x` to `acc` in row-major axis order: `pushTo` for a tuple
of tuples, such as the strides of an `HTupleMap` (one entry per source axis). The first level of
`pushAllToRec` and the leaf case are unfolded and `@[inline]`, like `pushTo`. -/
@[inline] def pushAllTo {p q : Profile} (x : HTuple (HTuple Nat q) p) (acc : Array Nat) :
    Array Nat :=
  match x with
  | .unit => acc
  | .leaf s =>
    match s with
    | .unit => acc
    | .leaf n => acc.push n
    | .prod x y => y.pushToRec (x.pushToRec acc)
  | .prod x y => y.pushAllToRec (x.pushAllToRec acc)

end HTuple


namespace Tensor

/-- Append the offset and then the strides of a layout to `acc`, in row-major axis order: the
descriptor of the native kernels (`HTuple.pushTo`, `HTuple.pushAllTo`). -/
@[inline] def Layout.pushTo {p q : Rank} {src : Shape p} {dst : Shape q} (l : Layout src dst)
    (acc : Array Nat) : Array Nat :=
  l.stride.pushAllTo (l.offset.pushTo acc)

/-- The offset of a layout as a `USize`, for the run-time strided kernels
(`NumLean/Interface/Host/Internal/StridedTensorAlgebra.lean`). -/
@[inline] def Layout.offsetUSize {p : Rank} {src : Shape p} {n : Nat} (map : Layout src h(n)) :
    USize :=
  map.offset.toScalar.toUSize

end Tensor

end NumLean
