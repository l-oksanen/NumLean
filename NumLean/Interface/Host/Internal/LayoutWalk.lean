/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.Shape
public import NumLean.Index.ShapeLemmas
public import NumLean.Index.Internal.Pretty
public import NumLean.Loop

/-!
# Profile-specialized traversal of the index space of a layout

`walk1`, `walk2` and `walk3` run over the index space of a shape with one, two and three layouts
(strides into flat storage) for the `unsafe` tensor kernels behind `@[implemented_by]`
(`NumLean/Interface/Host/Internal/StridedTensorAlgebra.lean`). They recurse on the profile (`Rank`), not on an
axis number, and read the extents and strides straight from the `HTuple`s: no `Vector`, no `Array`.

* **Order.** The order of the logical `for_all` loops: leaves left to right, outer axes first, a
  `.unit` group is one index. The last leaf is not a loop here: `body` is the strided kernel of
  that leaf and gets the offsets, the strides and the count (a `.unit` group is one element, stride
  `0`). Reductions threaded through `acc` therefore add in the order of the specification.
* **Specialization.** The profile is a literal at every call site, so `@[specialize body p]` and
  `@[specialize body p q]` unroll the recursion: at rank 2 the code is a row loop around `body`.
  Both arguments are named: naming only the profile drops the default specialization of `body`,
  which then stays a closure called through `lean_apply`.
* **No continuations.** The axes after the current one are passed as data (`walk2Then p q` runs all
  indices of `q` for each index of `p`), not as a continuation, which would stay a closure with
  boxed offsets on every row. A left-nested product `.prod (.prod a b) q` is regrouped to
  `.prod a (.prod b q)`, which builds one `HTuple` node per regrouping at run time.
* **Count and contiguity.** `layoutCount` and `layoutContiguous` are profile recursions of the same
  kind (no vector): the product of the extents, and whether the strides are those of a row-major
  walk of the shape (the test of `copySlice` for one `memcpy`).
* **Inline entry.** `walk1`/`walk2`/`walk3` are `@[inline]` and do the first `match`, so at rank 1
  the caller passes the extent and the stride straight to `body` and the `.leaf n` node of a run-time
  shape is never built. The recursion is `walk1Rec`/`walk1Then`, `walk2Rec`/`walk2Then` and
  `walk3Rec`/`walk3Then` (a function of a mutual block is never inlined).
-/

@[expose] public section

namespace NumLean
namespace Tensor

set_option backward.do.legacy false

/-! ### One layout -/

mutual

/-- All indices of `shape`, the last leaf through `body off stride count acc`. -/
@[specialize body p] unsafe def walk1Rec {β : Type} (body : USize → USize → USize → β → β)
    (p : Rank) (shape : Shape p) (strides : HTuple (HTuple Nat .leaf) p)
    (off : USize) (acc : β) : β :=
  match p, shape, strides with
  | .unit, _, _ => body off 0 1 acc
  | .leaf, .leaf n, .leaf s => body off s.toScalar.toUSize n.toUSize acc
  | .prod l r, .prod shapeL shapeR, .prod stridesL stridesR =>
    walk1Then body l r shapeL shapeR stridesL stridesR off acc

/-- For each index of `shape` (outer), all indices of `shapeQ` through `walk1Rec`. -/
@[specialize body p q] unsafe def walk1Then {β : Type} (body : USize → USize → USize → β → β)
    (p q : Rank) (shape : Shape p) (shapeQ : Shape q)
    (strides : HTuple (HTuple Nat .leaf) p) (stridesQ : HTuple (HTuple Nat .leaf) q)
    (off : USize) (acc : β) : β :=
  match p, shape, strides with
  | .unit, _, _ => walk1Rec body q shapeQ stridesQ off acc
  | .leaf, .leaf n, .leaf s => Id.run do
    let s := s.toScalar.toUSize
    let mut acc := acc
    for_all i in 0...n.toUSize do
      acc := walk1Rec body q shapeQ stridesQ (off + i * s) acc
    return acc
  | .prod a b, .prod shapeA shapeB, .prod stridesA stridesB =>
    walk1Then body a (.prod b q) shapeA (.prod shapeB shapeQ) stridesA (.prod stridesB stridesQ)
      off acc

end

/-- `walk1Rec` with its first `match` inlined into the caller. -/
@[inline] unsafe def walk1 {β : Type} (body : USize → USize → USize → β → β)
    (p : Rank) (shape : Shape p) (strides : HTuple (HTuple Nat .leaf) p)
    (off : USize) (acc : β) : β :=
  match p, shape, strides with
  | .unit, _, _ => body off 0 1 acc
  | .leaf, .leaf n, .leaf s => body off s.toScalar.toUSize n.toUSize acc
  | .prod l r, .prod shapeL shapeR, .prod stridesL stridesR =>
    walk1Then body l r shapeL shapeR stridesL stridesR off acc

/-! ### Two layouts -/

mutual

/-- All indices of `shape` through two layouts, the last leaf through
`body xOff xStride yOff yStride count acc`. -/
@[specialize body p] unsafe def walk2Rec {β : Type}
    (body : USize → USize → USize → USize → USize → β → β)
    (p : Rank) (shape : Shape p) (xStrides yStrides : HTuple (HTuple Nat .leaf) p)
    (xOff yOff : USize) (acc : β) : β :=
  match p, shape, xStrides, yStrides with
  | .unit, _, _, _ => body xOff 0 yOff 0 1 acc
  | .leaf, .leaf n, .leaf xs, .leaf ys =>
    body xOff xs.toScalar.toUSize yOff ys.toScalar.toUSize n.toUSize acc
  | .prod l r, .prod shapeL shapeR, .prod xStridesL xStridesR, .prod yStridesL yStridesR =>
    walk2Then body l r shapeL shapeR xStridesL xStridesR yStridesL yStridesR xOff yOff acc

/-- For each index of `shape` (outer), all indices of `shapeQ` through `walk2Rec`. -/
@[specialize body p q] unsafe def walk2Then {β : Type}
    (body : USize → USize → USize → USize → USize → β → β)
    (p q : Rank) (shape : Shape p) (shapeQ : Shape q)
    (xStrides : HTuple (HTuple Nat .leaf) p) (xStridesQ : HTuple (HTuple Nat .leaf) q)
    (yStrides : HTuple (HTuple Nat .leaf) p) (yStridesQ : HTuple (HTuple Nat .leaf) q)
    (xOff yOff : USize) (acc : β) : β :=
  match p, shape, xStrides, yStrides with
  | .unit, _, _, _ => walk2Rec body q shapeQ xStridesQ yStridesQ xOff yOff acc
  | .leaf, .leaf n, .leaf xs, .leaf ys => Id.run do
    let xs := xs.toScalar.toUSize
    let ys := ys.toScalar.toUSize
    let mut acc := acc
    for_all i in 0...n.toUSize do
      acc := walk2Rec body q shapeQ xStridesQ yStridesQ (xOff + i * xs) (yOff + i * ys) acc
    return acc
  | .prod a b, .prod shapeA shapeB, .prod xStridesA xStridesB, .prod yStridesA yStridesB =>
    walk2Then body a (.prod b q) shapeA (.prod shapeB shapeQ) xStridesA
      (.prod xStridesB xStridesQ) yStridesA (.prod yStridesB yStridesQ) xOff yOff acc

end

/-- `walk2Rec` with its first `match` inlined into the caller. -/
@[inline] unsafe def walk2 {β : Type} (body : USize → USize → USize → USize → USize → β → β)
    (p : Rank) (shape : Shape p) (xStrides yStrides : HTuple (HTuple Nat .leaf) p)
    (xOff yOff : USize) (acc : β) : β :=
  match p, shape, xStrides, yStrides with
  | .unit, _, _, _ => body xOff 0 yOff 0 1 acc
  | .leaf, .leaf n, .leaf xs, .leaf ys =>
    body xOff xs.toScalar.toUSize yOff ys.toScalar.toUSize n.toUSize acc
  | .prod l r, .prod shapeL shapeR, .prod xStridesL xStridesR, .prod yStridesL yStridesR =>
    walk2Then body l r shapeL shapeR xStridesL xStridesR yStridesL yStridesR xOff yOff acc

/-! ### Three layouts -/

mutual

/-- All indices of `shape` through three layouts, the last leaf through
`body xOff xStride yOff yStride zOff zStride count acc`. -/
@[specialize body p] unsafe def walk3Rec {β : Type}
    (body : USize → USize → USize → USize → USize → USize → USize → β → β)
    (p : Rank) (shape : Shape p) (xStrides yStrides zStrides : HTuple (HTuple Nat .leaf) p)
    (xOff yOff zOff : USize) (acc : β) : β :=
  match p, shape, xStrides, yStrides, zStrides with
  | .unit, _, _, _, _ => body xOff 0 yOff 0 zOff 0 1 acc
  | .leaf, .leaf n, .leaf xs, .leaf ys, .leaf zs =>
    body xOff xs.toScalar.toUSize yOff ys.toScalar.toUSize zOff zs.toScalar.toUSize n.toUSize acc
  | .prod l r, .prod shapeL shapeR, .prod xStridesL xStridesR, .prod yStridesL yStridesR,
      .prod zStridesL zStridesR =>
    walk3Then body l r shapeL shapeR xStridesL xStridesR yStridesL yStridesR zStridesL zStridesR
      xOff yOff zOff acc

/-- For each index of `shape` (outer), all indices of `shapeQ` through `walk3Rec`. -/
@[specialize body p q] unsafe def walk3Then {β : Type}
    (body : USize → USize → USize → USize → USize → USize → USize → β → β)
    (p q : Rank) (shape : Shape p) (shapeQ : Shape q)
    (xStrides : HTuple (HTuple Nat .leaf) p) (xStridesQ : HTuple (HTuple Nat .leaf) q)
    (yStrides : HTuple (HTuple Nat .leaf) p) (yStridesQ : HTuple (HTuple Nat .leaf) q)
    (zStrides : HTuple (HTuple Nat .leaf) p) (zStridesQ : HTuple (HTuple Nat .leaf) q)
    (xOff yOff zOff : USize) (acc : β) : β :=
  match p, shape, xStrides, yStrides, zStrides with
  | .unit, _, _, _, _ => walk3Rec body q shapeQ xStridesQ yStridesQ zStridesQ xOff yOff zOff acc
  | .leaf, .leaf n, .leaf xs, .leaf ys, .leaf zs => Id.run do
    let xs := xs.toScalar.toUSize
    let ys := ys.toScalar.toUSize
    let zs := zs.toScalar.toUSize
    let mut acc := acc
    for_all i in 0...n.toUSize do
      acc := walk3Rec body q shapeQ xStridesQ yStridesQ zStridesQ
        (xOff + i * xs) (yOff + i * ys) (zOff + i * zs) acc
    return acc
  | .prod a b, .prod shapeA shapeB, .prod xStridesA xStridesB, .prod yStridesA yStridesB,
      .prod zStridesA zStridesB =>
    walk3Then body a (.prod b q) shapeA (.prod shapeB shapeQ) xStridesA
      (.prod xStridesB xStridesQ) yStridesA (.prod yStridesB yStridesQ) zStridesA
      (.prod zStridesB zStridesQ) xOff yOff zOff acc

end

/-- `walk3Rec` with its first `match` inlined into the caller. -/
@[inline] unsafe def walk3 {β : Type}
    (body : USize → USize → USize → USize → USize → USize → USize → β → β)
    (p : Rank) (shape : Shape p) (xStrides yStrides zStrides : HTuple (HTuple Nat .leaf) p)
    (xOff yOff zOff : USize) (acc : β) : β :=
  match p, shape, xStrides, yStrides, zStrides with
  | .unit, _, _, _, _ => body xOff 0 yOff 0 zOff 0 1 acc
  | .leaf, .leaf n, .leaf xs, .leaf ys, .leaf zs =>
    body xOff xs.toScalar.toUSize yOff ys.toScalar.toUSize zOff zs.toScalar.toUSize n.toUSize acc
  | .prod l r, .prod shapeL shapeR, .prod xStridesL xStridesR, .prod yStridesL yStridesR,
      .prod zStridesL zStridesR =>
    walk3Then body l r shapeL shapeR xStridesL xStridesR yStridesL yStridesR zStridesL zStridesR
      xOff yOff zOff acc

/-! ### Count and contiguity -/

/-- The number of indices of `shape`, from axis to axis: see `layoutCount`. -/
@[specialize p] def layoutCountRec (p : Rank) (shape : Shape p) : USize :=
  match p, shape with
  | .unit, _ => 1
  | .leaf, .leaf n => n.toUSize
  | .prod l r, .prod shapeL shapeR => layoutCountRec l shapeL * layoutCountRec r shapeR

/-- The number of indices of `shape`: the product of its extents, as `USize` (a `.unit` group is
one index). Recursion on the profile, no allocation; the first `match` is inlined into the caller,
so at rank 1 the `.leaf n` node of a run-time shape is never built. -/
@[inline] def layoutCount (p : Rank) (shape : Shape p) : USize :=
  match p, shape with
  | .unit, _ => 1
  | .leaf, .leaf n => n.toUSize
  | .prod l r, shape => layoutCountRec (.prod l r) shape

/-- `layoutContiguousRec p shape strides expected`: the layout with these strides visits consecutive
flat offsets on the axes of `shape`, given that the axes after them have `expected` indices in all.
Walking the leaves from the last one: an axis of extent `1` is skipped (any stride), every other
axis needs its stride to be `expected`, and `expected` grows by its extent. A `.unit` group has no
axis. -/
@[specialize p] def layoutContiguousRec (p : Rank) (shape : Shape p)
    (strides : HTuple (HTuple Nat .leaf) p) (expected : USize) : Bool :=
  match p, shape, strides with
  | .unit, _, _ => true
  | .leaf, .leaf n, .leaf s => n.toUSize == 1 || s.toScalar.toUSize == expected
  | .prod l r, .prod shapeL shapeR, .prod stridesL stridesR =>
    layoutContiguousRec r shapeR stridesR expected &&
      layoutContiguousRec l shapeL stridesL (expected * layoutCountRec r shapeR)

/-- `true` iff, walking the axes from the last one, every axis whose extent is not `1` has a stride
equal to the product of the extents after it. Then the layout with these strides visits
`off, off + 1, …, off + count - 1` in the order of the walk (`count = layoutCount p shape`), so a
copy between two such layouts is one `ArrayType.copyRange`. A rank-0 shape is contiguous. Recursion
on the profile, no allocation; the first `match` is inlined into the caller. -/
@[inline] def layoutContiguous (p : Rank) (shape : Shape p)
    (strides : HTuple (HTuple Nat .leaf) p) : Bool :=
  match p, shape, strides with
  | .unit, _, _ => true
  | .leaf, .leaf n, .leaf s => n.toUSize == 1 || s.toScalar.toUSize == 1
  | .prod l r, shape, strides => layoutContiguousRec (.prod l r) shape strides 1

end Tensor
end NumLean
