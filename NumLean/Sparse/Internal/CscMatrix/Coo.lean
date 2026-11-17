module

public import NumLean.Sparse.CooTensor
public import NumLean.Storage.IndexArrayLemmas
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

universe u v w

/-- The position `p = j + nJ * i` of `I × J` as the position `i + nI * j` of `J × I`. -/
def swapPosition (nI nJ p : Nat) : Nat := p / nJ + nI * (p % nJ)

theorem swapPosition_lt {nI nJ p : Nat} (h : p < nI * nJ) : swapPosition nI nJ p < nJ * nI := by
  have hJ : 0 < nJ := Nat.pos_of_ne_zero fun e => by simp [e] at h
  have h1 : p / nJ < nI := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)
  have h2 : p % nJ < nJ := Nat.mod_lt _ hJ
  unfold swapPosition
  calc p / nJ + nI * (p % nJ) < nI + nI * (p % nJ) := by omega
    _ = nI * (p % nJ + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ nI * nJ := Nat.mul_le_mul_left _ h2
    _ = nJ * nI := Nat.mul_comm _ _

/-- Splitting `x + n * y` by `n` when `x < n`. -/
theorem add_mul_div_mod {x y n : Nat} (hn : 0 < n) (hx : x < n) :
    (x + n * y) / n = y ∧ (x + n * y) % n = x :=
  ⟨by rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.zero_add],
    by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]⟩

/-- The swapped position of `p` is `a + nI * b` (`a < nI`, `b < nJ`) exactly when `p` is `b + nJ * a`. -/
theorem swapPosition_eq_iff {nI nJ p a b : Nat} (hp : p < nI * nJ) (ha : a < nI) (hb : b < nJ) :
    swapPosition nI nJ p = a + nI * b ↔ p = b + nJ * a := by
  have hJ : 0 < nJ := by omega
  have hI : 0 < nI := by omega
  have h1 : p / nJ < nI := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp)
  constructor
  · intro h
    have e1 := add_mul_div_mod (y := p % nJ) hI h1
    have e2 := add_mul_div_mod (y := b) hI ha
    unfold swapPosition at h
    rw [h] at e1
    have hmod : p % nJ = b := e1.1.symm.trans e2.1
    have hdiv : p / nJ = a := e1.2.symm.trans e2.2
    rw [← hmod, ← hdiv]
    exact (Nat.mod_add_div p nJ).symm
  · rintro rfl
    have e := add_mul_div_mod (y := a) hJ hb
    unfold swapPosition
    rw [e.1, e.2]

/-- The column-major position of the stored entry `k` of a CSC pattern is the swap of its row-major
position in the transposed reading: `outer k * 1 + indices[k] * nOuter` is `swapPosition nOuter nInner`
of `indices[k] + nInner * outer k`. -/
theorem _root_.NumLean.CompressedPattern.getElem_columnMajor_eq_swap {nOuter nInner : Nat}
    (p : CompressedPattern nOuter nInner) (k : Fin p.nnz) :
    (p.positions 1 nOuter (nInner * nOuter) p.columnMajor_lt)[k] =
      swapPosition nOuter nInner (p.indices[k] + nInner * (p.outer k).1) := by
  have hI : 0 < nInner := Nat.pos_of_ne_zero fun e => by have := p.bounded k; omega
  have e := add_mul_div_mod (y := (p.outer k).1) hI (p.bounded k)
  rw [CompressedPattern.getElem_positions]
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
    fun k => by rw [IndexArray.getElem_map]; exact swap_lt x k, x.values⟩

@[simp] theorem nnz_transposeCoo (x : CooTensor X (I × J)) : (transposeCoo x).nnz = x.nnz := rfl

theorem getElem_indices_transposeCoo (x : CooTensor X (I × J)) (k : Fin x.nnz) :
    (transposeCoo x).indices[k.1]'k.2 = swapPosition nI nJ x.indices[k] :=
  IndexArray.getElem_map _ _ _ _ k

/-- The entries at the swapped positions are the same: the dense tensor of `transposeCoo x` at `(j, i)`
is that of `x` at `(i, j)`. Exact, for every `X`: the same fold, with an equivalent condition. -/
theorem getElem_toDense_transposeCoo [Zero X] [Add X] (x : CooTensor X (I × J)) (j : J) (i : I) :
    (CooTensor.toDense (transposeCoo x))[(j, i)] = (CooTensor.toDense x)[(i, j)] := by
  have key : ∀ k : Fin x.nnz, (transposeCoo x).indices[k] = (toFin (j, i)).1 ↔
      x.indices[k] = (toFin (i, j)).1 := fun k => by
    show (x.indices.map (nJ * nI) (swapPosition nI nJ) (swap_lt x))[k] = _ ↔ _
    rw [IndexArray.getElem_map]
    exact swapPosition_eq_iff (x.bounded k) (toFin i).2 (toFin j).2
  rw [CooTensor.getElem_toDense, CooTensor.getElem_toDense]
  exact congrArg (fun f => Fin.foldl x.nnz f 0)
    (funext fun acc => funext fun k => if_congr (key k) rfl rfl)

end Transpose

end CscMatrix.Internal

end NumLean
