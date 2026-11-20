module

public import NumLean.Sparse.CooTensor
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Index.Internal.FlatPosition
public import NumLean.Sparse.Internal.CscMatrix.ToDense

/-!
# `CscMatrix`: a COO tensor with its positions swapped

The row-major position of `(i, j)` in `I × J` is `toFin j + nJ * toFin i`, and in `J × I` it is
`toFin i + nI * toFin j`. `transposeCoo x` is the COO tensor of `J × I` with the entries of `x` at the
swapped positions, `p / nJ + nI * (p % nJ)` for `p`, and the same values (shared, not copied). Its dense
tensor is the transpose of that of `x`, and exactly: the entries at a position are the same, in the same
order, so the fold is the same (`getElem_toDense_transposeCoo`). `CscMatrix.ofCoo` is one `compress` of
the swapped entries, which sorts them column-major.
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
    (p.positions 1 nOuter (nInner * nOuter) (CompressedPattern.Lemmas.columnMajor_lt p))[k] =
      swapPosition nOuter nInner (p.indices[k] + nInner * (p.outer k).1) := by
  have hI : 0 < nInner := Nat.pos_of_ne_zero fun e => by have := p.bounded k; omega
  have e := (Nat.div_mod_unique (d := (p.outer k).1) hI).2 ⟨rfl, p.bounded k⟩
  rw [CompressedPattern.Lemmas.getElem_positions]
  unfold swapPosition
  rw [e.1, e.2, Nat.mul_one, Nat.mul_comm]

section Transpose

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ]

/-- The swapped positions of the entries of `x` are below `nJ * nI`. -/
theorem swap_lt (x : CooTensor X (I × J)) (k : Fin x.nnz) :
    swapPosition nI nJ x.indices[k] < nJ * nI :=
  swapPosition_lt (x.bounded k)

/-- The entries of `x` over `J × I`: the same entries and values, the position `p = j + nJ * i` of an
entry moved to `i + nI * j`. One `IndexArray.map` (compiled); the values are shared. -/
def transposeCoo (x : CooTensor X (I × J)) : CooTensor X (J × I) :=
  ⟨x.nnz, x.indices.map (nJ * nI) (swapPosition nI nJ) (swap_lt x),
    fun k => by rw [IndexArray.Lemmas.getElem_map]; exact swap_lt x k, x.values⟩

@[simp] theorem nnz_transposeCoo (x : CooTensor X (I × J)) : (transposeCoo x).nnz = x.nnz := rfl

theorem getElem_indices_transposeCoo (x : CooTensor X (I × J)) (k : Fin x.nnz) :
    (transposeCoo x).indices[k.1]'k.2 = swapPosition nI nJ x.indices[k] :=
  IndexArray.Lemmas.getElem_map _ _ _ _ k

/-- The entries at the swapped positions are the same: the dense tensor of `transposeCoo x` at `(j, i)`
is that of `x` at `(i, j)`. Exact, for every `X`: the same fold, with an equivalent condition. -/
theorem getElem_toDense_transposeCoo [Zero X] [Add X] (x : CooTensor X (I × J)) (j : J) (i : I) :
    (CooTensor.toDense (transposeCoo x))[(j, i)] = (CooTensor.toDense x)[(i, j)] := by
  have key : ∀ k : Fin x.nnz, (transposeCoo x).indices[k] = (toFin (j, i)).1 ↔
      x.indices[k] = (toFin (i, j)).1 := fun k => by
    show (x.indices.map (nJ * nI) (swapPosition nI nJ) (swap_lt x))[k] = _ ↔ _
    rw [IndexArray.Lemmas.getElem_map]
    exact swapPosition_eq_iff (x.bounded k) (toFin i).2 (toFin j).2
  rw [CooTensor.getElem_toDense, CooTensor.getElem_toDense]
  exact congrArg (fun f => Fin.foldl x.nnz f 0)
    (funext fun acc => funext fun k => if_congr (key k) rfl rfl)

end Transpose

end CscMatrix.Internal

end NumLean
