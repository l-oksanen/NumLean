module

public import NumLean.Kernel.Ops.Internal.GemmD

/-!
# The batched matrix product through layouts as one launch: what it computes

The theorems about `gemmNewD` and `gemmD` (`Ops/GemmD.lean`), in the namespace `Ops.Lemmas`. They are proved in
`Ops/Internal/GemmD.lean`; the ones to use:

* `gemmNewD_eq`, `gemmD_eq`: **`gemmNewD` and `gemmD` are `gemmNew` and `gemmR`** in every model, for any tensor
  of zeros, any tile and either kind of loads (bit for bit on floats). So every theorem about `gemmNew` and `gemmR`
  (over `ℝ` they are NumLean's `tensorGemmNew` and `tensorGemm`) is one about these;
* `gemmNewD_eq_gemmNewR`: `gemmNewD` is `gemmNewR`;
* `getElem_gemmRunD`, `getElem_gemmLaunchD`: the entry `b (I J) + i J + j` of the launch of a tile is `alpha`
  times the fold over `k` of the matrices of the batch element `b`;
* `pos_plainD`, `read_operandD`: a plain layout sends the index at the row-major position `e` to the entry `e`, so
  an operand passed without a gather reads as its gathered tensor inside the shape.
-/
