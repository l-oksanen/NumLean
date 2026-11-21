module

public import NumLean.Kernel.Scatter.Internal.Relation

/-!
# Relations that come with their transpose: what is true about them

The theorems about `Scatter/Relation.lean`. They are declared and proved in `Scatter/Internal/Relation.lean`; the
ones to use are, in the namespace `Rel.Lemmas`:

* `Transposed.sum_eq`, `Transposed.adjoint`: a sum over the pairs of a relation is the sum over the pairs of its
  transpose, and the adjoint identity of a gather over the reals;
* `shiftN_transposed`, `shift2_transposed`, `table_transposed`, `ofSlots_transposed`: the grid shift (any number
  of axes; two axes), a checked table and a relation given by slots that are inverse to each other are relations
  with their transpose (`shift1_transpose`, `shiftPt_transpose`: the shift read from the other side is the shift
  by the negated offset);
* `shiftFlat_eq_enc2`: the kernel side of the grid shift is the specification side;
* `TableOk.congr`: the check of a table depends on the entries it looks at only;
* `relabel_transposed`: a relation renamed along two equivalences (`Rel.relabel`, and with it `Rel.shift1D`,
  `shift2Flat`, `shiftNFlat`, `onIndex`) is a relation with its transpose when the relation is;
  `block_transposed`: the block relation is;

in the namespace `Table.Lemmas`:

* `transposed`: a table that passes the check is a relation with its transpose;
* `ptrBuf?_entry`, `itemsBuf?_entry`, `connBuf?_entry`, `tableOk_bufs`: the buffers of a table hold its entries,
  and pass the check when the table does;

and in the namespace `Lemmas`:

* `shiftIdx_spec`: the kernel function `shiftIdx` computes the relation of the grid shift;
* `accSum_eq_sum`: the accumulated sum of a loop is a `Finset` sum over a commutative monoid;
* `flatT_getElem_pair`, `flatT_fin`: the flat form of a tensor over `Fin m × Fin s` at a row-major position, and
  of a tensor over `Fin n`.
-/
