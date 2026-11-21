module

public import NumLean.Kernel.Lib.Internal.GerRows

/-!
# The rank-one update by rows and by columns: what it computes

The theorems about `gerRows` and `gerCols` (`Lib/GerRows.lean`), in the namespace `Update.Lemmas`. They are proved
in `Lib/Internal/GerRows.lean`; the ones to use:

* `gerRows_countAt`, `gerCols_countAt`: a work item has `J` slots (the entries of its row), `I` slots (the entries
  of its column);
* `gerRows_destAt`, `gerRows_valAt`, `gerCols_destAt`, `gerCols_valAt`: the slot of the row `i` and the column
  `j` stores `(alpha * x[xo + i xs]) * y[yo + j ys] + A[ao + i ar + j ac]`, fused, at `ao + i ar + j ac`, in every
  model (the work item is the row and the slot the column for `gerRows`, the other way for `gerCols`);
* `gerRows_independent`, `gerCols_independent`: the launch is independent when the layout of the matrix sends
  different pairs of a row and a column to different entries;
* `gerRows_inPlace`, `gerCols_inPlace`: the launch may store into the buffer `A` it reads
  (`StoreKernelP.InPlace`), so `StoreKernelP.runInPlace` can be called; no hypothesis on the strides.
-/
