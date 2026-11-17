module

public import NumLean.Sparse.CooTensor
public import NumLean.Sparse.Internal.CooTensor.Compress
public import NumLean.Sparse.Internal.BlockMatrixProduct.Expand

/-!
# The dense tensor of the scalar entries of a block matrix

`CooTensor.toDense (expandedCoo A)` at `((i, a), (j, b))` is the component `(a, b)` of the block
`(toDense A)[(i, j)]`, for a left unit `0`. The entries of `expandedCoo A` are at distinct positions:
`blockPosition` is injective in the block position and the component (it is `finProdFinEquiv` twice,
`blockPosition_inj`), and the linear positions of the blocks are distinct (`sorted_toLinear`). So the
fold of `CooTensor.toDense` has one entry at a stored block, `0 + A.values[k][a, b]`
(`CooTensor.Internal.condFold_of_unique`), and none elsewhere.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace Internal

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [HasDefaultFlatRepr R Ks] {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ] {m n : Nat}

/-- `blockPosition` is `finProdFinEquiv` of `finProdFinEquiv (p / nJ, a)` and
`finProdFinEquiv (p % nJ, b)`. -/
theorem blockPosition_eq_finProdFinEquiv {nJ m n p a b : Nat} (hi : p / nJ < nI) (hj : p % nJ < nJ)
    (ha : a < m) (hb : b < n) :
    blockPosition nJ m n p a b =
      (finProdFinEquiv (finProdFinEquiv ((⟨p / nJ, hi⟩ : Fin nI), (⟨a, ha⟩ : Fin m)),
        finProdFinEquiv ((⟨p % nJ, hj⟩ : Fin nJ), (⟨b, hb⟩ : Fin n)))).1 :=
  rfl

/-- `blockPosition` is injective in the block position `p < nI * nJ` and the component `(a, b)`. -/
theorem blockPosition_inj {nI nJ m n p p' a a' b b' : Nat} (hp : p < nI * nJ) (hp' : p' < nI * nJ)
    (ha : a < m) (ha' : a' < m) (hb : b < n) (hb' : b' < n)
    (h : blockPosition nJ m n p a b = blockPosition nJ m n p' a' b') : p = p' ∧ a = a' ∧ b = b' := by
  have hJ : 0 < nJ := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have hi : ∀ {q}, q < nI * nJ → q / nJ < nI := fun hq =>
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hq)
  rw [blockPosition_eq_finProdFinEquiv (hi hp) (Nat.mod_lt _ hJ) ha hb,
    blockPosition_eq_finProdFinEquiv (hi hp') (Nat.mod_lt _ hJ) ha' hb'] at h
  have e := finProdFinEquiv.injective (Fin.ext h)
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at e
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := e
  refine ⟨?_, e2, e4⟩
  rw [← Nat.mod_add_div p nJ, ← Nat.mod_add_div p' nJ, e1, e3]

variable (A : CsrMatrix (SmallTensor R h(m, n)) I J)

/-- An entry of `expandedCoo A` at the position of the component `(a, b)` of the block position `p` is
the entry `k * (m * n) + a * n + b`, for a block `k` stored at `p`. The block numbers are those of
`A.pattern.toLinear`, whose `nnz` is `A.nnz` by `rfl`: indexing its positions with a `Fin A.nnz` would
go through the `Nat` instance of `getElem`. -/
theorem exists_of_getElem_indices_expandedCoo (e : Fin (expandedCoo A).nnz) (p : Fin (nI * nJ))
    (a : Fin m) (b : Fin n) (h : (expandedCoo A).indices[e] = blockPosition nJ m n p a b) :
    ∃ k : Fin A.pattern.toLinear.nnz,
      A.pattern.toLinear.indices[k] = p.1 ∧ e.1 = k.1 * (m * n) + a.1 * n + b.1 := by
  let e' : Fin (A.nnz * (m * n)) := e
  let k : Fin A.pattern.toLinear.nnz := ⟨e'.divNat.1, e'.divNat.2⟩
  have he : (expandedCoo A).indices[e] =
      blockPosition nJ m n A.pattern.toLinear.indices[k] e'.modNat.divNat.1 e'.modNat.modNat.1 :=
    IndexArray.getElem_ofFn _ _ _ _
  obtain ⟨h1, h2, h3⟩ := blockPosition_inj (A.pattern.toLinear.bounded k) p.2
    e'.modNat.divNat.2 a.2 e'.modNat.modNat.2 b.2 (he.symm.trans h)
  refine ⟨k, h1, ?_⟩
  have d1 := Nat.div_add_mod e.1 (m * n)
  have d2 := Nat.div_add_mod (e.1 % (m * n)) n
  simp only [k, e', Fin.divNat, Fin.modNat] at h2 h3 ⊢
  rw [h2, h3] at d2
  rw [Nat.mul_comm (e.1 / (m * n)) (m * n), Nat.mul_comm a.1 n, Nat.add_assoc, d2, d1]

/-- The linear position of `((i, a), (j, b))` is the `blockPosition` of the component `(a, b)` of the
block position `toFin (i, j)`. -/
theorem toFin_eq_blockPosition (i : I) (a : Fin m) (j : J) (b : Fin n) :
    (toFin ((i, a), (j, b))).1 = blockPosition nJ m n (toFin (i, j)).1 a b := by
  have hJ : 0 < nJ := Nat.pos_of_ne_zero fun h => by have := (toFin j).2; omega
  have e1 : ((toFin j).1 + nJ * (toFin i).1) % nJ = (toFin j).1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (toFin j).2]
  have e2 : ((toFin j).1 + nJ * (toFin i).1) / nJ = (toFin i).1 := by
    rw [Nat.add_mul_div_left _ _ hJ, Nat.div_eq_of_lt (toFin j).2, Nat.zero_add]
  change (b.1 + n * (toFin j).1) + nJ * n * (a.1 + m * (toFin i).1) = _
  simp only [blockPosition, IndexType.toFin_prod, finProdFinEquiv_apply_val, e1, e2]

variable [AddZeroClass R]

/-- At a stored block `k` of the position `toFin (i, j)`, the component `(a, b)` of the dense
expansion is `0 + A.values[k][a, b]`, so `A.values[k][a, b]`. -/
theorem getElem_toDense_expandedCoo_of_stored (i : I) (a : Fin m) (j : J) (b : Fin n)
    (k : Fin A.pattern.toLinear.nnz) (hk : A.pattern.toLinear.indices[k] = (toFin (i, j)).1) :
    (CooTensor.toDense (expandedCoo A))[((i, a), (j, b))] =
      A.values[(⟨k.1, k.2⟩ : Fin A.nnz)][a, b] := by
  let e₀ : Fin (expandedCoo A).nnz := ⟨k * (m * n) + a * n + b, SmallTensor.blockIndex_lt k.2 a.2 b.2⟩
  have hidx : ∀ e : Fin (expandedCoo A).nnz,
      (expandedCoo A).indices[e] = (toFin ((i, a), (j, b))).1 ↔ e = e₀ := by
    intro e
    rw [toFin_eq_blockPosition]
    constructor
    · intro h
      obtain ⟨k', h1, h2⟩ := exists_of_getElem_indices_expandedCoo A e (toFin (i, j)) a b h
      have : k' = k := IndexArray.Sorted.injective A.pattern.toLinear.sorted (h1.trans hk.symm)
      exact Fin.ext (h2.trans (by rw [this]))
    · rintro rfl
      exact (getElem_indices_expandedCoo A k a b k.2 a.2 b.2).trans
        (congrArg (blockPosition nJ m n · a b) hk)
  rw [CooTensor.getElem_toDense]
  refine (CooTensor.Internal.condFold_of_unique _ _ _ e₀ hidx 0).trans ?_
  rw [zero_add]
  exact getElem_values_expandedCoo A k a b k.2 a.2 b.2

/-- At a position `toFin (i, j)` with no stored block, the dense expansion is `0`. -/
theorem getElem_toDense_expandedCoo_of_forall_ne (i : I) (a : Fin m) (j : J) (b : Fin n)
    (h : ∀ k : Fin A.pattern.toLinear.nnz, A.pattern.toLinear.indices[k] ≠ (toFin (i, j)).1) :
    (CooTensor.toDense (expandedCoo A))[((i, a), (j, b))] = 0 := by
  refine CooTensor.getElem_toDense_of_forall_ne _ _ fun e he => ?_
  rw [toFin_eq_blockPosition] at he
  obtain ⟨k, hk, -⟩ := exists_of_getElem_indices_expandedCoo A e (toFin (i, j)) a b he
  exact h k hk

/-- The dense expansion at `((i, a), (j, b))` is the component `(a, b)` of the dense block at
`(i, j)`, for a left unit `0`. -/
theorem getElem_toDense_expandedCoo (i : I) (a : Fin m) (j : J) (b : Fin n) :
    (CooTensor.toDense (expandedCoo A))[((i, a), (j, b))] = (CsrMatrix.toDense A)[(i, j)][a, b] := by
  rw [← CsrMatrix.toDense_toSparseVector]
  by_cases hs : ∃ k : Fin A.pattern.toLinear.nnz, A.pattern.toLinear.indices[k] = (toFin (i, j)).1
  · obtain ⟨k, hk⟩ := hs
    rw [getElem_toDense_expandedCoo_of_stored A i a j b k hk,
      ← CooTensor.Internal.fromFin_eq_of_val (i, j) _ (A.pattern.toLinear.bounded k) hk]
    exact congrArg (·[a, b]) (SparseVector.getElem_toDense_index A.toSparseVector k).symm
  · have hne : ∀ k : Fin A.pattern.toLinear.nnz, A.pattern.toLinear.indices[k] ≠ (toFin (i, j)).1 :=
      fun k hk => hs ⟨k, hk⟩
    rw [getElem_toDense_expandedCoo_of_forall_ne A i a j b hne,
      SparseVector.getElem_toDense_of_forall_ne A.toSparseVector (i, j) hne]
    exact (SmallTensorOps.get_const (s := h(m, n)) 0 (ix2 a b)).symm

end Internal
end NumLean
