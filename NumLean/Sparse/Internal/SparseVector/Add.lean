module

public import NumLean.Sparse.Internal.SparseVector.Union
public import NumLean.Tensor.Algebra.Module
public import NumLean.Tensor.Internal.Compressed.Entry

/-!
# `SparseVector.add`: the values of the merge

The facts behind `SparseVector.add` (`NumLean/Sparse/SparseVector.lean`), on the components: the
indices of the two vectors, their values, and the sorted union of the indices
(`Internal/SparseVector/Union.lean`). At a union position the merged value is the sum of the two
entries found, one of them `0` when the position is on one side only.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

universe u v

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Add X] [Zero X] {n p q : Nat}

/-- The merged entry from the two searches: sum if found on both sides, the one entry if on one side,
`0` (which cannot occur at a union position) if on neither. -/
def mergeEntry (xv : Tensor X (Fin p) (Ks := Ks) (K := K) (nX := nX) (nI := p))
    (yv : Tensor X (Fin q) (Ks := Ks) (K := K) (nX := nX) (nI := q)) (rx : Option (Fin p))
    (ry : Option (Fin q)) : X :=
  match rx, ry with
  | some k, some l => xv[k] + yv[l]
  | some k, none => xv[k]
  | none, some l => yv[l]
  | none, none => 0

/-- The values of the merge, indexed by the union positions. -/
def mergeValues (a : IndexArray p) (b : IndexArray q)
    (xv : Tensor X (Fin p) (Ks := Ks) (K := K) (nX := nX) (nI := p))
    (yv : Tensor X (Fin q) (Ks := Ks) (K := K) (nX := nX) (nI := q)) :
    Tensor X (Fin (unionList a b).length) :=
  Tensor.ofFn fun u =>
    mergeEntry xv yv (a.findSorted 0 p (unionList a b)[u]) (b.findSorted 0 q (unionList a b)[u])

/-- `mergeEntry` is the sum of the entries found, given `v + 0 = v` and `0 + v = v`. -/
theorem mergeEntry_eq (xv : Tensor X (Fin p) (Ks := Ks) (K := K) (nX := nX) (nI := p))
    (yv : Tensor X (Fin q) (Ks := Ks) (K := K) (nX := nX) (nI := q)) (rx : Option (Fin p))
    (ry : Option (Fin q)) (h1 : ∀ w : X, w + 0 = w) (h2 : ∀ w : X, 0 + w = w) (h0 : (0 : X) + 0 = 0) :
    mergeEntry xv yv rx ry = Tensor.Internal.entry xv rx + Tensor.Internal.entry yv ry := by
  rcases rx with _ | k <;> rcases ry with _ | l
  · exact h0.symm
  · exact (h2 _).symm
  · exact (h1 _).symm
  · rfl

/-- At a position `v` of the union, the entry of the merged values is the sum of the entries of the
two vectors. -/
theorem entry_mergeValues (n : Nat) (a : IndexArray p) (b : IndexArray q) (ha : a.Bounded n)
    (hb : b.Bounded n)
    (xv : Tensor X (Fin p) (Ks := Ks) (K := K) (nX := nX) (nI := p))
    (yv : Tensor X (Fin q) (Ks := Ks) (K := K) (nX := nX) (nI := q)) (v : Nat)
    (hv : (∃ k : Fin p, a[k] = v) ∨ ∃ k : Fin q, b[k] = v) (h1 : ∀ w : X, w + 0 = w)
    (h2 : ∀ w : X, 0 + w = w) (h0 : (0 : X) + 0 = 0) :
    Tensor.Internal.entry (mergeValues a b xv yv) ((unionIndices n a b ha hb).findSorted 0 (unionList a b).length v) =
      Tensor.Internal.entry xv (a.findSorted 0 p v) + Tensor.Internal.entry yv (b.findSorted 0 q v) := by
  obtain ⟨u, hu⟩ := (exists_unionIndices_iff n a b ha hb v).2 hv
  have e := IndexArray.findSorted_getElem (sorted_unionIndices n a b ha hb) u (Nat.zero_le _) u.2
  rw [hu] at e
  have hl : (unionList a b)[u] = v := (getElem_unionIndices n a b ha hb u).symm.trans hu
  have hm : Tensor.Internal.entry (mergeValues a b xv yv) (some u) =
      mergeEntry xv yv (a.findSorted 0 p v) (b.findSorted 0 q v) := by
    show (mergeValues a b xv yv)[u] = _
    unfold mergeValues
    rw [Tensor.getElem_ofFn]
    simp only [hl]
  rw [e, hm, mergeEntry_eq xv yv _ _ h1 h2 h0]

/-- A tensor `a` equals `b + c` if it does so at the positions with `P`, and all three are `0` at the
others. -/
theorem eq_add_of_cases {I : Type v} {nI : Nat} [IndexType I nI] [HasDefaultFlatRepr K Ks] [RingOps K]
    [Star K] [TensorRingOps Ks K] [LawfulRingOps K] [LawfulTensorRingOps Ks K]
    [HasFlatRepr.LawfulAdd X Ks] (a b c : Tensor X I) (P : I → Prop)
    (hin : ∀ i, P i → a[i] = b[i] + c[i])
    (hout : ∀ i, ¬ P i → a[i] = 0 ∧ b[i] = 0 ∧ c[i] = 0) (h0 : (0 : X) + 0 = 0) :
    a = b + c :=
  Tensor.ext fun i => by
    rw [Tensor.getElem_add]
    by_cases hi : P i
    · exact hin i hi
    · obtain ⟨h1, h2, h3⟩ := hout i hi
      rw [h1, h2, h3, h0]

end SparseVector.Internal

end NumLean
