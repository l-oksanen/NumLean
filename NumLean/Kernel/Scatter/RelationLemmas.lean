module

public import NumLean.Kernel.Scatter.Internal.Relation

/-!
# Relations that come with their transpose: what is true about them

The theorems about `Scatter/Relation.lean`, in the namespace `Rel.Lemmas` (and `Table.Lemmas`). They are proved in
`Scatter/Internal/Relation.lean`; the ones to use are

* `Transposed.sum_eq`, `Transposed.adjoint`: a sum over the pairs of a relation is the sum over the pairs of its
  transpose, and the adjoint identity of a gather over the reals;
* `shiftN_transposed`, `shift2_transposed`, `table_transposed`, `Table.Lemmas.transposed`: the grid shift (any
  number of axes) and a checked table are relations with their transpose;
* `shiftIdx_spec`, `shiftFlat_eq_enc2`: the kernel function of the grid shift computes the relation;
* `ptrBuf?_entry`, `itemsBuf?_entry`, `connBuf?_entry`, `tableOk_bufs`: the buffers of a table hold its entries;
* `Lemmas.accSum_eq_sum`: the accumulated sum of a loop is a `Finset` sum over a commutative monoid.
-/
