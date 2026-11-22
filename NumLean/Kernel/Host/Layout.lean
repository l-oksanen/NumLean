module

public import NumLean.Kernel.Run.Layout

/-!
# Layouts that are row-major

Predicates of NumLean's layouts that the host decides by a walk over the strides, which builds no list:

* `Layout.plain l`: **the layout is the row-major one from position `0`**: the entry of an index is at its
  row-major position (`Layout.Lemmas.pos_plain`, `Host/LayoutLemmas.lean`). An operand with a plain layout is
  read as it is, without a gather (`Host.Ops.rowMajorBuf`, `Host/GemmFast.lean`);
* `Layout.isRowMajor l` (`Layout.rowGo shape l.stride 2 != 0`): the layout has the row-major strides of its shape,
  from any offset: its entries are consecutive memory (the class `fast` of a dispatch, `Host/Dispatch.lean`);
* `Layout.rowGo`: the walk; `Layout.rowStrides`, `Layout.rowStridesAcc`, `Layout.rowMajorStrides`: its
  specification.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The row-major strides of axes with the extents `dims`: the stride of an axis is the product of the extents of
the axes after it. The specification side of `Layout.plain`. -/
def Layout.rowStrides : List Nat → List Int
  | [] => []
  | _ :: es => (es.prod : Int) :: Layout.rowStrides es

/-- The row-major strides of axes with the extents `dims` that are followed by axes of `acc` entries. The
specification side of `Layout.rowGo` (`Layout.Lemmas.rowGo_spec`). -/
def Layout.rowStridesAcc : List Nat → Nat → List Int
  | [], _ => []
  | _ :: es, acc => ((es.prod * acc : Nat) : Int) :: Layout.rowStridesAcc es acc

/-- The layout has the row-major strides of the shape: with its offset it is contiguous. The specification side
of `Layout.plain` (`Layout.Lemmas.rowMajorStrides_of_rowGo`). -/
def Layout.rowMajorStrides {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : Bool :=
  Layout.strsZ l == Layout.rowStrides shape.toList

/-- The walk over the strides of a layout from the last axis: `c` is `0` when a stride was not the row-major one,
else one more than the number of entries of the axes walked. No list is built. -/
def Layout.rowGo : {p : HTuple.Profile} → HTuple Nat p → HTuple (HTuple Nat .leaf) p → Nat → Nat
  | .unit, .unit, .unit, c => c
  | .leaf, .leaf e, .leaf s, c => if c ≠ 0 ∧ s.toScalar = c - 1 then (c - 1) * e + 1 else 0
  | .prod _ _, .prod a b, .prod sa sb, c => Layout.rowGo a sa (Layout.rowGo b sb c)

/-- **The layout is the row-major one from position `0`**: the entry of an index is at its row-major position
(`Layout.Lemmas.pos_plain`). A walk over the strides (it starts after no axis: one entry), and the offset.

```
shape 2 x 3, flat storage of 6:   strides (3, 1), offset 0     plain
                                  strides (1, 2), offset 0     not plain (column-major)
                                  strides (3, 1), offset 6     not plain (the second matrix of a batch)
``` -/
def Layout.plain {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : Bool :=
  Layout.rowGo shape l.stride 2 != 0 && l.offset.toScalar == 0

/-- **The layout has the row-major strides of its shape** (from any offset): its entries are consecutive memory
in the order of the indices. A walk over the strides (`Layout.rowGo`); nothing is built. -/
@[inline] def Layout.isRowMajor {r : Rank} {shape : Shape r} {n : Nat} (l : Layout shape h(n)) : Bool :=
  Layout.rowGo shape l.stride 2 != 0

end NumLean.KernelLang
