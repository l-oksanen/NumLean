module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.Internal.BlockMatrixProduct.Layout

/-!
# The scalar entries of a block matrix

`expandedCoo A` lists the scalars of the blocks of `A : CsrMatrix (SmallTensor R h(m, n)) I J` as a
`CooTensor` over `(I × Fin m) × (J × Fin n)`: the entry `e = k * (m * n) + a * n + b` is component `(a, b)`
of the block `k`, so the values are the flat storage of `A.values` (the block sparse row layout, see
`Layout.lean`), without a copy, and the positions are computed from the linear positions of the
blocks.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace Internal

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [HasDefaultFlatRepr R Ks] {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ] {m n : Nat}

/-- The row-major position of `((i, a), (j, b))` in `(I × Fin m) × (J × Fin n)`, the block `(i, j)` having
the linear position `p = toFin j + nJ * toFin i`: the product instance of `IndexType` twice,
`(b + n * (p % nJ)) + (nJ * n) * (a + m * (p / nJ))`. -/
abbrev blockPosition (nJ m n p a b : Nat) : Nat :=
  (b + n * (p % nJ)) + (nJ * n) * (a + m * (p / nJ))

/-- The position of a scalar of a block is below the scalar count: the bound of `finProdFinEquiv` twice. -/
theorem blockPosition_lt {nI nJ m n p a b : Nat} (hp : p < nI * nJ) (ha : a < m) (hb : b < n) :
    blockPosition nJ m n p a b < nI * m * (nJ * n) := by
  have hJ : 0 < nJ := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  let i : Fin nI := ⟨p / nJ, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp)⟩
  let j : Fin nJ := ⟨p % nJ, Nat.mod_lt _ hJ⟩
  exact (finProdFinEquiv (finProdFinEquiv (i, (⟨a, ha⟩ : Fin m)),
    finProdFinEquiv (j, (⟨b, hb⟩ : Fin n)))).2

/-- The scalars of the blocks of `A` as a `CooTensor` over `(I × Fin m) × (J × Fin n)`: `A.nnz * (m * n)`
entries, the entry `k * (m * n) + a * n + b` being the component `(a, b)` of the block `k`, at the
row-major position `blockPosition nJ m n p a b` of `((i, a), (j, b))`, where `p` is the linear position
of the block (`CompressedPattern.toLinear`, computed once). The values are the flat view of `A.values`,
without a copy. -/
def expandedCoo (A : CsrMatrix (SmallTensor R h(m, n)) I J) : CooTensor R ((I × Fin m) × (J × Fin n)) :=
  let p := A.pattern.toLinear.indices
  have hp := A.pattern.toLinear.bounded
  ⟨A.nnz * (m * n),
    IndexArray.ofFn (nI * m * (nJ * n))
      (fun e => blockPosition nJ m n p[e.divNat] e.modNat.divNat.1 e.modNat.modNat.1)
      (fun e => blockPosition_lt (hp _) e.modNat.divNat.2 e.modNat.modNat.2),
    IndexArray.bounded_ofFn _ _ _, (Tensor.flat A.values : Tensor R (Fin (A.nnz * (m * n))))⟩

variable (A : CsrMatrix (SmallTensor R h(m, n)) I J)

/-- `A.nnz * (m * n)` entries. -/
@[simp] theorem nnz_expandedCoo : (expandedCoo A).nnz = A.nnz * (m * n) := rfl

/-- The position of the entry `k * (m * n) + a * n + b`: that of `((i, a), (j, b))` for the block `k`
at the linear position `p = A.pattern.toLinear.indices[k]`. -/
theorem getElem_indices_expandedCoo (k a b : Nat) (hk : k < A.nnz) (ha : a < m) (hb : b < n) :
    (expandedCoo A).indices[(⟨k * (m * n) + a * n + b, SmallTensor.blockIndex_lt hk ha hb⟩ :
        Fin (expandedCoo A).nnz)] =
      blockPosition nJ m n (A.pattern.toLinear.indices[(⟨k, hk⟩ : Fin A.nnz)]) a b := by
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
  refine (IndexArray.getElem_ofFn _ _ _ _).trans ?_
  simp only [Fin.divNat, Fin.modNat, e1, e2, e3, e4]
  rfl

/-- The value of the entry `k * (m * n) + a * n + b` is the component `(a, b)` of the block `k`. -/
theorem getElem_values_expandedCoo (k a b : Nat) (hk : k < A.nnz) (ha : a < m) (hb : b < n) :
    (expandedCoo A).values[(⟨k * (m * n) + a * n + b, SmallTensor.blockIndex_lt hk ha hb⟩ :
        Fin (expandedCoo A).nnz)] = A.values[(⟨k, hk⟩ : Fin A.nnz)][a, b] :=
  (SmallTensor.getElem_getElem_eq_getElem_flat A.values ⟨k, hk⟩ a b ha hb).symm

end Internal
end NumLean
