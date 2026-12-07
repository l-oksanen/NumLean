/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.LinAlg
public import NumLean.Index.Internal.FlatPosition
public import NumLean.SmallTensor.Convert
public import NumLean.SmallTensor.ConvertLemmas
public import NumLean.SmallTensor.OperationsLemmas
public import NumLean.Sparse.CooTensor
public import NumLean.Sparse.Internal.CooTensor.CompressFormula
public import NumLean.Sparse.SparseMatrixLemmas

/-!
# The scalar entries of a block matrix and their dense tensor

The scalars of the blocks of `A : CsrMatrix (SmallTensor R h(m, n)) I J` as a `CooTensor` over
`(I × Fin m) × (J × Fin n)` (`SparseMatrix.scalarEntries`, `Sparse/LinAlg.lean`): their positions and values, and the
dense tensor they give (`getElem_toDense_expandBlocks`, the component `(a, b)` of the block `(toDense A)[(i, j)]`).
-/

@[expose] public section

namespace NumLean

/-! ## The scalar entries

Laws of `SparseMatrix.scalarEntries` (`Sparse/LinAlg.lean`), the scalars of the blocks of
`A : CsrMatrix (SmallTensor R h(m, n)) I J` as a `CooTensor` over `(I × Fin m) × (J × Fin n)`: the entry
`e = k * (m * n) + a * n + b` is component `(a, b)` of the block `k`, so the values are the flat storage of
`A.values` (the block sparse row layout, see `SmallTensor.Lemmas.getElem_getElem_eq_getElem_flat` in
`SmallTensor/ConvertLemmas.lean`), without a copy, and the positions are computed from the linear positions of
the blocks: `nnz_scalarEntries`, `getElem_indices_scalarEntries`, `getElem_values_scalarEntries`.
-/

section Entries

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

namespace SparseMatrix.Internal

open NumLean.Internal

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [HasDefaultFlatRepr R Ks] {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ] {m n : Nat}

variable (A : CsrMatrix (SmallTensor R h(m, n)) I J)

/-- `A.nnz * (m * n)` entries. -/
@[simp] theorem nnz_scalarEntries : A.scalarEntries.nnz = A.nnz * (m * n) := rfl

/-- The position of the entry `k * (m * n) + a * n + b`: that of `((i, a), (j, b))` for the block `k`
at the linear position `p = A.pattern.toLinear.indices.table[k]`. -/
theorem getElem_indices_scalarEntries (k a b : Nat) (hk : k < A.nnz) (ha : a < m) (hb : b < n) :
    A.scalarEntries.indices.table[(⟨k * (m * n) + a * n + b, SmallTensor.Lemmas.blockIndex_lt hk ha hb⟩ :
        Fin A.scalarEntries.nnz)] =
      blockPosition nJ m n (A.pattern.toLinear.indices.table[(⟨k, hk⟩ : Fin A.nnz)]) a b := by
  have hr : a * n + b < m * n := Nat.mul_add_lt_mul_of_lt_of_lt_right ha hb
  have hmn : 0 < m * n := Nat.pos_of_ne_zero fun h => by omega
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; omega
  have e1 : (k * (m * n) + a * n + b) / (m * n) = k := by
    rw [Nat.add_assoc, Nat.mul_comm k, Nat.mul_add_div hmn, Nat.div_eq_of_lt hr, Nat.add_zero]
  have e2 : (k * (m * n) + a * n + b) % (m * n) = a * n + b := by
    rw [Nat.add_assoc, Nat.mul_comm k, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have e3 : (a * n + b) / n = a := by
    rw [Nat.mul_comm a n, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero]
  have e4 : (a * n + b) % n = b := by
    rw [Nat.mul_comm a n, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  refine (IndexArray.Lemmas.getElem_ofFn _ _ _ _).trans ?_
  simp only [Fin.divNat, Fin.modNat, e1, e2, e3, e4]
  rfl

/-- The value of the entry `k * (m * n) + a * n + b` is the component `(a, b)` of the block `k`. -/
theorem getElem_values_scalarEntries (k a b : Nat) (hk : k < A.nnz) (ha : a < m) (hb : b < n) :
    A.scalarEntries.values[(⟨k * (m * n) + a * n + b, SmallTensor.Lemmas.blockIndex_lt hk ha hb⟩ :
        Fin A.scalarEntries.nnz)] = A.values[(⟨k, hk⟩ : Fin A.nnz)][a, b] :=
  (SmallTensor.Lemmas.getElem_getElem_eq_getElem_flat A.values ⟨k, hk⟩ a b ha hb).symm

end SparseMatrix.Internal

end Entries

/-! ## The dense tensor of the scalar entries of a block matrix

`CooTensor.toDense A.scalarEntries` at `((i, a), (j, b))` is the component `(a, b)` of the block
`(toDense A)[(i, j)]`, for a left unit `0`. The entries of `A.scalarEntries` are at distinct positions:
`blockPosition` is injective in the block position and the component (it is `finProdFinEquiv` twice,
`blockPosition_inj`), and the linear positions of the blocks are distinct (`CompressedPattern.Lemmas.sorted_linear`). So the
fold of `CooTensor.toDense` has one entry at a stored block, `0 + A.values[k][a, b]`
(`CooTensor.Internal.condFold_of_unique`), and none elsewhere.
-/

section Dense

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

namespace SparseMatrix.Internal

open NumLean.Internal

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [HasDefaultFlatRepr R Ks] {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ] {m n : Nat}

variable (A : CsrMatrix (SmallTensor R h(m, n)) I J)

/-- An entry of `A.scalarEntries` at the position of the component `(a, b)` of the block position `p` is
the entry `k * (m * n) + a * n + b`, for a block `k` stored at `p`. The block numbers are those of
`A.pattern.toLinear`, whose `nnz` is `A.nnz` by `rfl`: indexing its positions with a `Fin A.nnz` would
go through the `Nat` instance of `getElem`. -/
theorem exists_of_getElem_indices_scalarEntries (e : Fin A.scalarEntries.nnz) (p : Fin (nI * nJ))
    (a : Fin m) (b : Fin n) (h : A.scalarEntries.indices.table[e] = blockPosition nJ m n p a b) :
    ∃ k : Fin A.pattern.toLinear.nnz,
      A.pattern.toLinear.indices.table[k] = p.1 ∧ e.1 = k.1 * (m * n) + a.1 * n + b.1 := by
  let e' : Fin (A.nnz * (m * n)) := e
  let k : Fin A.pattern.toLinear.nnz := ⟨e'.divNat.1, e'.divNat.2⟩
  have he : A.scalarEntries.indices.table[e] =
      blockPosition nJ m n A.pattern.toLinear.indices.table[k] e'.modNat.divNat.1 e'.modNat.modNat.1 :=
    IndexArray.Lemmas.getElem_ofFn _ _ _ _
  obtain ⟨h1, h2, h3⟩ := blockPosition_inj (A.pattern.toLinear.indices.bounded k) p.2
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
theorem getElem_toDense_scalarEntries_of_stored (i : I) (a : Fin m) (j : J) (b : Fin n)
    (k : Fin A.pattern.toLinear.nnz) (hk : A.pattern.toLinear.indices.table[k] = (toFin (i, j)).1) :
    (CooTensor.toDense A.scalarEntries)[((i, a), (j, b))] =
      A.values[(⟨k.1, k.2⟩ : Fin A.nnz)][a, b] := by
  let e₀ : Fin A.scalarEntries.nnz := ⟨k * (m * n) + a * n + b, SmallTensor.Lemmas.blockIndex_lt k.2 a.2 b.2⟩
  have hidx : ∀ e : Fin A.scalarEntries.nnz,
      A.scalarEntries.indices.table[e] = (toFin ((i, a), (j, b))).1 ↔ e = e₀ := by
    intro e
    rw [toFin_eq_blockPosition]
    constructor
    · intro h
      obtain ⟨k', h1, h2⟩ := exists_of_getElem_indices_scalarEntries A e (toFin (i, j)) a b h
      have : k' = k := IndexArray.Lemmas.Sorted.injective A.pattern.toLinear.sorted (h1.trans hk.symm)
      exact Fin.ext (h2.trans (by rw [this]))
    · rintro rfl
      exact (getElem_indices_scalarEntries A k a b k.2 a.2 b.2).trans
        (congrArg (blockPosition nJ m n · a b) hk)
  rw [CooTensor.Lemmas.getElem_toDense]
  refine (CooTensor.Internal.condFold_of_unique _ _ _ e₀ hidx 0).trans ?_
  rw [zero_add]
  exact getElem_values_scalarEntries A k a b k.2 a.2 b.2

/-- At a position `toFin (i, j)` with no stored block, the dense expansion is `0`. -/
theorem getElem_toDense_scalarEntries_of_forall_ne (i : I) (a : Fin m) (j : J) (b : Fin n)
    (h : ∀ k : Fin A.pattern.toLinear.nnz, A.pattern.toLinear.indices.table[k] ≠ (toFin (i, j)).1) :
    (CooTensor.toDense A.scalarEntries)[((i, a), (j, b))] = 0 := by
  refine CooTensor.Lemmas.getElem_toDense_of_forall_ne _ _ fun e he => ?_
  rw [toFin_eq_blockPosition] at he
  obtain ⟨k, hk, -⟩ := exists_of_getElem_indices_scalarEntries A e (toFin (i, j)) a b he
  exact h k hk

/-- The dense expansion at `((i, a), (j, b))` is the component `(a, b)` of the dense block at
`(i, j)`, for a left unit `0`. -/
theorem getElem_toDense_scalarEntries (i : I) (a : Fin m) (j : J) (b : Fin n) :
    (CooTensor.toDense A.scalarEntries)[((i, a), (j, b))] = (SparseMatrix.toDense A)[(i, j)][a, b] := by
  rw [← SparseMatrix.Lemmas.toDense_toSparseVector]
  by_cases hs : ∃ k : Fin A.pattern.toLinear.nnz, A.pattern.toLinear.indices.table[k] = (toFin (i, j)).1
  · obtain ⟨k, hk⟩ := hs
    rw [getElem_toDense_scalarEntries_of_stored A i a j b k hk,
      ← IndexType.fromFin_eq_of_val (i, j) _ (A.pattern.toLinear.indices.bounded k) hk]
    exact congrArg (·[a, b]) (SparseVector.Lemmas.getElem_toDense_index A.toSparseVector k).symm
  · have hne : ∀ k : Fin A.pattern.toLinear.nnz, A.pattern.toLinear.indices.table[k] ≠ (toFin (i, j)).1 :=
      fun k hk => hs ⟨k, hk⟩
    rw [getElem_toDense_scalarEntries_of_forall_ne A i a j b hne,
      SparseVector.Lemmas.getElem_toDense_of_forall_ne A.toSparseVector (i, j) hne]
    exact (SmallTensorOps.get_const (s := h(m, n)) 0 (ix2 a b)).symm

end SparseMatrix.Internal

end Dense

end NumLean
