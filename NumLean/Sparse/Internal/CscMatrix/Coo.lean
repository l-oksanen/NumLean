module

public import NumLean.Sparse.CooTensor
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Index.Internal.FlatPosition
public import NumLean.Sparse.Internal.CscMatrix.ToDense

/-!
# `CscMatrix`: the column-major positions of a CSC pattern

The row-major position of `(i, j)` in `I × J` is `toFin j + nJ * toFin i`, and in `J × I` it is
`toFin i + nI * toFin j`. The column-major position of a stored entry of a CSC pattern is the swap
(`swapPosition`) of its row-major position in the transposed reading (`getElem_columnMajor_eq_swap`), which
`CscMatrix.toCoo_eq_transpose` uses: the COO tensor of a CSC matrix is `CooTensor.transpose` of that of its
transpose.
-/

@[expose] public section

namespace NumLean

namespace CscMatrix.Internal

open NumLean.Internal (swapPosition swapPosition_lt swapPosition_eq_iff)

universe u v w

/-- The column-major position of the stored entry `k` of a CSC pattern is the swap of its row-major
position in the transposed reading: `outer k * 1 + indices[k] * nOuter` is `swapPosition nOuter nInner`
of `indices[k] + nInner * outer k`. -/
theorem _root_.NumLean.CompressedPattern.Lemmas.getElem_columnMajor_eq_swap {nOuter nInner : Nat}
    (p : CompressedPattern nOuter nInner) (k : Fin p.nnz) :
    (CompressedPattern.Internal.positionsCompiled p 1 nOuter (nInner * nOuter) (CompressedPattern.Lemmas.columnMajor_lt p))[k] =
      swapPosition nOuter nInner (p.indices[k] + nInner * (p.outer k).1) := by
  have hI : 0 < nInner := Nat.pos_of_ne_zero fun e => by have := p.bounded k; omega
  have e := (Nat.div_mod_unique (d := (p.outer k).1) hI).2 ⟨rfl, p.bounded k⟩
  rw [CompressedPattern.Internal.getElem_positionsCompiled]
  unfold swapPosition
  rw [e.1, e.2, Nat.mul_one, Nat.mul_comm]

end CscMatrix.Internal

end NumLean
