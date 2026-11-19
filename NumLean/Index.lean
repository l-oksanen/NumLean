module

public import NumLean.Index.FinHTuple
public import NumLean.Index.FinHTupleLemmas
public import NumLean.Index.FinHTupleMap
public import NumLean.Index.FinHTupleMapLemmas
public import NumLean.Index.HTuple
public import NumLean.Index.HTupleAlgebra
public import NumLean.Index.HTupleAlgebraLemmas
public import NumLean.Index.HTupleLemmas
public import NumLean.Index.HTupleMap
public import NumLean.Index.HTupleNotation
public import NumLean.Index.HTupleOrder
public import NumLean.Index.HTupleOrderLemmas
public import NumLean.Index.HTupleRefines
public import NumLean.Index.HTupleRefinesLemmas
public import NumLean.Index.Idx
public import NumLean.Index.IdxInstances
public import NumLean.Index.IdxInstancesLemmas
public import NumLean.Index.IdxLemmas
public import NumLean.Index.IdxMachine
public import NumLean.Index.IdxMachineLemmas
public import NumLean.Index.IndexType
public import NumLean.Index.IndexTypeLemmas
public import NumLean.Index.Internal.Descriptor
public import NumLean.Index.Internal.LayoutInjective
public import NumLean.Index.Internal.LayoutRange
public import NumLean.Index.Internal.Pretty
public import NumLean.Index.Internal.RowMajor
public import NumLean.Index.Internal.Triangular
public import NumLean.Index.Layout
public import NumLean.Index.LayoutLemmas
public import NumLean.Index.Order
public import NumLean.Index.OrderLemmas
public import NumLean.Index.Range
public import NumLean.Index.RangeLemmas
public import NumLean.Index.Shape
public import NumLean.Index.ShapeLemmas
public import NumLean.Index.TensorIndexTypeInstances
public import NumLean.Index.TensorIndexTypeLemmas
public import NumLean.Index.Triangular
public import NumLean.Index.TriangularLemmas
public import NumLean.Index.UntypedIndex

/-!
# Index: index types, shapes and layouts

How tensor entries are addressed. The theorems about the index types are in the namespace `X.Lemmas`
(`HTuple.Lemmas.…`, `FinHTuple.Lemmas.…`, `FinHTupleMap.Lemmas.…`, `Idx.Lemmas.…`, `IdxOf.Lemmas.…`), so that
`x.` completion offers the functions only; the lemmas of the `Prop` predicates keep their names.

* `IndexType.lean`, `Order.lean`, `UntypedIndex.lean`: the class of finite index types, the order
  wrappers and the untyped indices.
* `HTuple.lean`, `HTupleNotation.lean`, `HTupleMap.lean`, `HTupleAlgebra.lean`, `HTupleOrder.lean`, `HTupleRefines.lean`:
  hierarchical tuples (`HTuple`), their notation, their affine maps, and the refinement of profiles.
  `FinHTuple.lean` has the bounded tuples.
* `Idx.lean`: integer indices `Idx lo hi` with bounds, and their equivalence with `Fin n`.
* `IdxMachine.lean`: machine-integer indices `Idx64 lo hi` and `Idx32 lo hi` (one structure `IdxOf`).
* `Range.lean`: ranges of hierarchical tuples.
* `Shape.lean`: tensor ranks, shapes and indices and the tensor index type classes.
* `FinHTupleMap.lean`: bounded affine maps between tuples and their constructors; `Layout.lean`: the
  layouts of tensors (`Tensor.Layout`, `id`, `rowMajor`, `colMajor`, `contiguous1D`, `swap`).

The instances are declared in public files: `IndexType` of `Empty`, `Unit`, `Fin n`, `Bool`, products
and sums in `IndexType.lean`, the raw integer indices in `UntypedIndex.lean`, the orders of products and
vectors in `Order.lean`, the tensor index classes in `TensorIndexTypeInstances.lean`, those of `Idx` in
`IdxInstances.lean`. The lemmas are in the `…Lemmas.lean` files. The descriptors, the row-major
bijections and the layout proofs are in `Internal/`.
-/

@[expose] public section
