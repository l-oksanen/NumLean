/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.FinHTuple.Map

/-!
# Layouts

`Tensor.Layout src dst` is a `FinHTupleMap` between shapes: the layout of a tensor of shape `src` in
storage of shape `dst`. The layouts that tensors and views use:

* `Layout.id shape`: the identity;
* `Layout.rowMajor shape`, `Layout.colMajor shape`: a shape into its flat storage `h(shape.numel)`;
* `Layout.contiguous1D off h`: a run of `len` entries at `off` in storage of length `n`;
* `Layout.swap s t`: `t.prod s` read at `s.prod t`, the transpose.

General layouts are built with the constructors of `FinHTupleMap` (`Index/FinHTuple/Map.lean`). The
theorems are in `Index/LayoutLemmas.lean`.
-/

@[expose] public section

namespace NumLean

namespace Tensor

/-- A layout maps the indices of `src` to those of `dst` without storing data: it says where the
entries of a logical tensor of shape `src` sit in a tensor of shape `dst`. An `abbrev` of
`FinHTupleMap src dst`, so its operations apply, and Lean may print the unfolded type. Examples:
- `Layout h(m, n) h(k)`: a strided matrix in flat storage of size `k`;
- `Layout h(n) h(m, n)`: a row view of an `m × n` matrix;
- `Layout h(m, n) h(n, m)`: a transpose. -/
abbrev Layout {p q : Rank} (src : Shape p) (dst : Shape q) := FinHTupleMap src dst

end Tensor

namespace Tensor

/-- The identity layout of a shape. -/
abbrev Layout.id {p : Rank} (shape : Shape p) :
    Layout shape shape :=
  FinHTupleMap.id shape

/-- The row-major layout of a shape in its flat storage. -/
abbrev Layout.rowMajor {p : Rank} (shape : Shape p) : Layout shape h(shape.numel) :=
  FinHTupleMap.rowMajorMap shape

/-- The column-major layout of a shape in its flat storage. -/
abbrev Layout.colMajor {p : Rank} (shape : Shape p) : Layout shape h(shape.numel) :=
  FinHTupleMap.colMajorMap shape

/-- `len` contiguous entries starting at `off`, in storage of length `n`. -/
abbrev Layout.contiguous1D {len n : Nat} (off : Nat) (h : off + len ≤ n) :
    Layout h(len) h(n) :=
  FinHTupleMap.contiguous1D off h

/-- The swap layout: the tuple `(t, s)` of `t.prod s` is read at `(s, t)` of `s.prod t`, so a view
through it is the transpose. -/
abbrev Layout.swap {p q : Rank} (s : Shape p) (t : Shape q) : Layout (s.prod t) (t.prod s) :=
  (FinHTupleMap.sndMap s t).prod (FinHTupleMap.fstMap s t)

end Tensor

end NumLean
