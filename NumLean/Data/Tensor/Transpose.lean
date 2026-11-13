module

public import NumLean.Data.Tensor.View

@[expose] public section

/-!
# The transpose of a matrix tensor

`Tensor.transpose A` of `A : Tensor R (I × J)` is the tensor over `J × I` with entry `(j, i)` equal to
`A[i, j]` (`getElem_transpose`). It is a copy: one `View.extract` of the swap view of `A`, which at
run time is the `USize`-stride gather `ArrayType.layoutGatherImpl` by rows of the layout, not an
index computation per entry. A no-copy transpose would be a `View`, which has no entry access, so it
could not carry `getElem_transpose`.

Products with a transposed operand need no copy: `Tensor.conjTransposeMatMul` and
`Tensor.matMulConjTranspose` read the transposed operand through its layout (`star` is the identity
at a real scalar), and the `View` products take the swap view directly.

The laws hold on every storage, floats included: the logical body of `View.extract` only moves
entries.
-/

namespace NumLean.Tensor

variable {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I : Type*} {nI : ℕ} [IndexType I nI] {J : Type*} {nJ : ℕ} [IndexType J nJ]

/-- The layout of the transpose: the tuple `(j, i)` of `h(n, m)` is read at `(i, j)` of `h(m, n)`.
-/
abbrev swapLayout (m n : ℕ) : Layout h(n, m) h(m, n) :=
  (FinHTupleMap.sndMap h(n) h(m)).prod (FinHTupleMap.fstMap h(n) h(m))

/-- The transpose of a matrix: entry `(j, i)` is `A[i, j]` (`getElem_transpose`).

It is a copy by one gather: `View.extract` of the swap view of `A` (reindexed to
`Fin nI × Fin nJ`, which does not touch the storage), a `USize`-stride gather by rows of the
layout. Products with a transposed operand need no copy: use `Tensor.conjTransposeMatMul` or
`Tensor.matMulConjTranspose`, or the swap view with the `View` products. -/
def transpose (A : Tensor R (I × J)) : Tensor R (J × I) :=
  ((A.reindex (J := Fin nI × Fin nJ) rfl).mkView (swapLayout nI nJ)
    (J := Fin nJ × Fin nI)).extract.reindex rfl

section Lemmas

/-- The row-major flat layout of the swap view, extended by the one component of a scalar, at the
tuple `((a, b), c)`. -/
private theorem eval_swapLayout_pair (m n a b c : ℕ) :
    ((((swapLayout m n).pair (Layout.id h(1))).linearizeRowMajor
        (.prod (.prod (.leaf a) (.leaf b)) (.leaf c))) : HTuple ℕ .leaf) = h((a + n * b) + c) := by
  simp only [FinHTupleMap.linearizeRowMajor, FinHTupleMap.eval_comp, FinHTupleMap.eval_prod,
    FinHTupleMap.eval_pair, FinHTupleMap.eval_snd, FinHTupleMap.eval_fst, FinHTupleMap.id_eval,
    FinHTupleMap.eval_rowMajorMap]
  simp [HTuple.rowMajorIndex]
  omega

/-- The tuple of `h((n, m), 1)` at the flat position `b + m * a` is `((a, b), 0)`. -/
private theorem val_fromFin_swap (m n : ℕ) (k : Fin (h((n, m), 1) : HTuple ℕ _).numel)
    (a : Fin n) (b : Fin m) (hk : k.val = b + m * a) :
    (fromFin k : FinHTuple h((n, m), 1)).val = .prod (.prod (.leaf a.1) (.leaf b.1)) (.leaf 0) := by
  let t : FinHTuple h((n, m), 1) :=
    ⟨.prod (.prod (.leaf a.1) (.leaf b.1)) (.leaf 0), ⟨⟨a.2, b.2⟩, Nat.one_pos⟩⟩
  have hkt : k = toFin t := by
    ext
    change k.val = HTuple.rowMajorIndex _ _
    simp [t, HTuple.rowMajorIndex, hk]
  rw [hkt, IndexType.fromFin_toFin]

/-- Entry `(a, b)` of the extracted swap view of `B` is `B[b, a]`. -/
private theorem getElem_extract_swap {m n : ℕ} (B : Tensor R (Fin m × Fin n)) (a : Fin n)
    (b : Fin m) : (B.mkView (swapLayout m n) (J := Fin n × Fin m)).extract[a, b] = B[b, a] := by
  rw [getElem_eq_getElem_flat, getElem_eq_getElem_flat]
  simp only [View.extract, flat_ofFlat]
  rw [getElem_nat_eq_getElem_toVector, getElem_toVector, getElem_ofFn,
    getElem_nat_eq_getElem_toVector, getElem_toVector, ← getElem_eq_get]
  simp only [Tensor.mkView]
  rw [getElem_fin_eq_getElem_nat, getElem_fin_eq_getElem_nat]
  apply getElem_nat_congr
  simp only [View.flatLayout, FinHTupleMap.eval_cast]
  rw [val_fromFin_swap m n _ a b rfl, eval_swapLayout_pair]
  simp [IndexType.toFin_prod]
  rfl

/-- Entry `(j, i)` of the transpose is entry `(i, j)` of the matrix. -/
@[simp]
theorem getElem_transpose (A : Tensor R (I × J)) (i : I) (j : J) : A.transpose[j, i] = A[i, j] := by
  have hji : (fromFin (Fin.cast rfl (toFin (j, i))) : Fin nJ × Fin nI) = (toFin j, toFin i) := by
    simp [IndexType.toFin_prod, IndexType.fromFin_prod]
    exact ⟨rfl, rfl⟩
  have hij : (fromFin (Fin.cast rfl (toFin (toFin i, toFin j))) : I × J) = (i, j) := by
    simp [IndexType.toFin_prod, IndexType.fromFin_prod]
    exact ⟨IndexType.fromFin_toFin i, IndexType.fromFin_toFin j⟩
  rw [transpose, getElem_reindex, hji, getElem_extract_swap, getElem_reindex, hij]

@[simp]
theorem transpose_transpose (A : Tensor R (I × J)) : A.transpose.transpose = A := by
  ext ⟨i, j⟩
  rw [getElem_transpose, getElem_transpose]

end Lemmas

end NumLean.Tensor
