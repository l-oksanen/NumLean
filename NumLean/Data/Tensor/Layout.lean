module

public import NumLean.Data.Tensor.Index

@[expose] public section

namespace NumLean
namespace Tensor

/-- A layout describes a map from indices of `src` shaped tensor map into `dst` shaped tensor.

`Layout src dst` is used to describe views of tensor data: contiguous storage, strided slices,
broadcasts, transposes, reshaped access patterns, or mappings from a logical tensor into a flat
buffer. The source shape is the logical index space being traversed, and the destination shape is
where those logical indices land.

Conceptually, this is similar to a strided view descriptor in NumPy, PyTorch, BLAS, or MLIR: it
does not store tensor data, but explains how logical coordinates map to physical coordinates.
For example, a contiguous vector slice can be represented by a rank-1 layout `i ↦ off + i`, and
a matrix layout can map `(i, j)` to a flat buffer location.

The source and destination arguments are `Shape`s, so layout types read like maps between familiar
shape tuples. For example, `Layout h(m,n) h(storage)` maps matrix coordinates into flat storage,
while `Layout h(m,n) h(n,m)` maps matrix coordinates into transposed matrix coordinates.

Examples:
- `Layout h(n) h(m)` can describe a vector view of length `n` inside storage of length `m`.
- `Layout h(m,n) h(k)` can describe a matrix stored in a flat buffer, like a BLAS leading-dimension
  layout or row-major/column-major linearization.
- `Layout h(m,n) h(m)` can describe reducing an `m × n` matrix along columns to a length-`m`
  column vector.
- `Layout h(n) h(m,n)` can describe selecting a row or column view from a matrix.
- `Layout h(m,n) h(n,m)` can describe a transpose-like view.
- `Layout h(b,c,h,w) h(storage)` can describe how a rank-4 tensor is packed into one-dimensional
  storage.

**Note:** This is an abbreviation for `FinHTupleMap src dst`. Because it is an abbreviation, it
inherits all `FinHTupleMap` operations, such as `layout1.prod layout2`. Lean may display the
resulting type as `FinHTupleMap src (dst1.prod dst2)` instead of `Tensor.Layout src (dst1.prod dst2)`,
but the two are definitionally the same. -/
abbrev Layout {p q : Rank} (src : Shape p) (dst : Shape q) := FinHTupleMap src dst

abbrev Layout.id {p : Rank} (shape : Shape p) :
    Layout shape shape :=
  FinHTupleMap.id shape

theorem Layout.injective_id {p : Rank} (shape : Shape p) : (Layout.id shape).Injective :=
  FinHTupleMap.injective_id shape

@[simp]
theorem Layout.mem_rangeNat_id {n idx : Nat} (h : idx < n) : idx ∈ (Layout.id h(n)).rangeNat :=
  ⟨⟨h(idx), by simpa using h⟩, by simp⟩

@[simp]
theorem Layout.rangeNatInv_id {n idx : Nat} (h : idx ∈ (Layout.id h(n)).rangeNat) :
    (((Layout.id h(n)).rangeNatInv idx h).val : Nat) = idx := by
  simpa using (Layout.id h(n)).eval_rangeNatInv idx h

abbrev Layout.point (shape : Shape p) (x : Shape p) (h : x <ₑ shape := by get_elem_tactic) :
    Layout h(1) shape :=
  FinHTupleMap.point shape x

abbrev Layout.rowMajor {p : Rank} (shape : Shape p) : Layout shape h(shape.numel) :=
  FinHTupleMap.rowMajorMap shape

abbrev Layout.colMajor {p : Rank} (shape : Shape p) : Layout shape h(shape.numel) :=
  FinHTupleMap.colMajorMap shape

abbrev Layout.contiguous1D {len n : Nat} (off : Nat) (h : off + len ≤ n) :
    Layout h(len) h(n) :=
  FinHTupleMap.contiguous1D off h

@[simp]
theorem Layout.rowMajor_leaf_eq_id (n : Nat) : Layout.rowMajor h(n) = Layout.id h(n) := rfl

/-- Append the offset and then the strides of a layout to `acc`, in row-major axis order: the
descriptor of the native kernels (`HTuple.pushTo`, `HTuple.pushAllTo`). -/
@[inline] def Layout.pushTo {p q : Rank} {src : Shape p} {dst : Shape q} (l : Layout src dst)
    (acc : Array Nat) : Array Nat :=
  l.stride.pushAllTo (l.offset.pushTo acc)

/-- The offset of a layout as a `USize`, for the run-time strided kernels
(`NumLean/Data/ArrayType/StridedTensorAlgebra.lean`). -/
@[inline] def Layout.offsetUSize {p : Rank} {src : Shape p} {n : Nat} (map : Layout src h(n)) :
    USize :=
  map.offset.toScalar.toUSize

/-- A compact layout covers its one-dimensional destination exactly once.

This is the layout-level form of a dense tensor view: the tensor domain has the same number of
entries as the backing one-dimensional storage and the layout is a bijection onto that storage. -/
abbrev Layout.Compact {p : Rank} {shape : Shape p} {n : Nat}
    (map : Layout shape h(n)) : Prop :=
  map.Bijective

end Tensor
end NumLean
