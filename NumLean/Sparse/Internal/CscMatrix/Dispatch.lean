module

public import NumLean.Sparse.Internal.Compressed.Linear
public import NumLean.Sparse.CompressedLemmas
public import NumLean.Sparse.Internal.CsrMatrix.Linear
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Sparse.Internal.SparseVector.KernelsSpec

/-!
# `CscMatrix`: the row-major positions of the stored entries

The facts behind `CscMatrix.toDenseImpl` (`NumLean/Sparse/CscMatrix.lean`). The stored position `k` of the
column `c` (`pointers.segmentOf k`) with the row `indices.table[k]` is at the row-major position `c + nJ * indices[k]` of
`I × J` (`toFin (i, j) = toFin j + nJ * toFin i` of `IndexType`): it is `positions 1 nJ`, and it is below
`nI * nJ`. The positions of different entries are different (`eq_of_columnMajor_eq`), but they are not sorted.

`CscMatrix.Internal.toDense` is the template of `Storage/Internal/IndexArray/WithStorage.lean` on the array of these
positions: one `withStorage` on the storage of `positions 1 nJ (nI * nJ)`, whose function is one call of
`toDenseArray`. That runs the scatter kernel of `SparseVector.toDense` (`Internal/SparseVector/Kernels.lean`) at
the target `I × J`, and falls back to the formula `toDenseFormula` where the kernel gives `none`. The bound of
the positions comes from `columnMajor_lt` through the link of the store (`getElem_positions`), and the
distinctness that `getElem_scatterKernel` needs from `eq_of_columnMajor_eq`; no proof by assumption is used.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern

variable {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)

/-- The position of the entry `(row indices.table[k], column pointers.segmentOf k)` of a CSC matrix with `nInner` rows and
`nOuter` columns in the row-major order of the dense matrix, `pointers.segmentOf k * 1 + indices.table[k] * nOuter`, is
below `nInner * nOuter`. -/
theorem Lemmas.columnMajor_lt (k : Fin p.nnz) :
    (p.pointers.segmentOf k).1 * 1 + p.indices.table[k] * nOuter < nInner * nOuter := by
  have hi := p.indices.bounded k
  have ho := (p.pointers.segmentOf k).2
  calc (p.pointers.segmentOf k).1 * 1 + p.indices.table[k] * nOuter < p.indices.table[k] * nOuter + nOuter := by omega
    _ = (p.indices.table[k] + 1) * nOuter := (Nat.succ_mul _ _).symm
    _ ≤ nInner * nOuter := Nat.mul_le_mul_right _ hi

/-- Two stored entries at the same position `pointers.segmentOf k * 1 + indices.table[k] * nOuter` of the dense matrix are the
same entry: they have the same column and the same row, so they are in one column, where the indices are
strictly increasing. -/
theorem Lemmas.eq_of_columnMajor_eq {k k' : Fin p.nnz}
    (h : (p.pointers.segmentOf k).1 * 1 + p.indices.table[k] * nOuter = (p.pointers.segmentOf k').1 * 1 + p.indices.table[k'] * nOuter) :
    k = k' := by
  have hn : 0 < nOuter := Nat.pos_of_ne_zero fun e => by have := (p.pointers.segmentOf k).2; omega
  have key : ∀ k : Fin p.nnz, ((p.pointers.segmentOf k).1 * 1 + p.indices.table[k] * nOuter) / nOuter = p.indices.table[k] ∧
      ((p.pointers.segmentOf k).1 * 1 + p.indices.table[k] * nOuter) % nOuter = (p.pointers.segmentOf k).1 * 1 :=
    fun k => (Nat.div_mod_unique hn).2 ⟨by rw [Nat.mul_comm nOuter], by simp⟩
  have e1 := key k
  have e2 := key k'
  rw [h] at e1
  obtain ⟨ho, hi⟩ : (p.pointers.segmentOf k).1 * 1 = (p.pointers.segmentOf k').1 * 1 ∧ p.indices.table[k] = p.indices.table[k'] :=
    ⟨e1.2.symm.trans e2.2, e1.1.symm.trans e2.1⟩
  have ho' : p.pointers.segmentOf k = p.pointers.segmentOf k' := Fin.ext (by simpa using ho)
  have h1 := (CompressedPattern.Lemmas.find_eq_some_iff p (p.pointers.segmentOf k) p.indices.table[k] k).2
    ⟨Tensor.Lemmas.Offsets.start_segmentOf_le p.pointers k, Tensor.Lemmas.Offsets.lt_finish_segmentOf p.pointers k, rfl⟩
  have h2 := (CompressedPattern.Lemmas.find_eq_some_iff p (p.pointers.segmentOf k) p.indices.table[k] k').2
    ⟨ho' ▸ Tensor.Lemmas.Offsets.start_segmentOf_le p.pointers k', ho' ▸ Tensor.Lemmas.Offsets.lt_finish_segmentOf p.pointers k', hi.symm⟩
  exact Option.some.inj (h1.symm.trans h2)

end CompressedPattern

namespace CscMatrix.Internal

open IndexInteger IndexArray.Internal

universe u v w

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ] [Zero X]

/-- The meaning of `CscMatrix.toDense`, the entries by search: the entry at `(i, j)` is the stored value found by the search in the
column `j`, `0` if there is none. The cold branch of the size rule and the fallback of the kernel. -/
@[noinline] def toDenseFormula (L : CompressedLayout X nJ nI) : Tensor X (I × J) :=
  Tensor.ofFn fun ij => L.get (toFin ij.2) (toFin ij.1)

variable {ι : Type} [IndexInteger ι]

omit [Zero X] in
/-- Reading the store of the positions at `k` gives the row-major position of the stored entry `k`. -/
theorem toNat_uget_eq (L : CompressedLayout X nJ nI) (s : Store ι) (hs : size s = L.pattern.nnz)
    (hlx : Quot.mk _ (wrap s hs) = CompressedPattern.Internal.linearCompiled L.pattern 1 nJ (nI * nJ) (CompressedPattern.Lemmas.columnMajor_lt L.pattern))
    (k : USize) (hk : k.toNat < size s) :
    IndexInteger.toNat (IndexInteger.uget s k hk) =
      (L.pattern.pointers.segmentOf ⟨k.toNat, lt_of_lt_of_eq hk hs⟩).1 * 1 +
        L.pattern.indices.table[(⟨k.toNat, lt_of_lt_of_eq hk hs⟩ : Fin L.pattern.nnz)] * nJ := by
  rw [toNat_uget_eq_entry hlx k hk]
  exact CompressedPattern.Internal.getElem_linearCompiled L.pattern 1 nJ _ (CompressedPattern.Lemmas.columnMajor_lt L.pattern) _

/-- The scatter kernel on the store `s` of the positions, as a tensor; the formula where the kernel gives
`none`. -/
@[specialize] def toDenseArray (L : CompressedLayout X nJ nI) (s : Store ι) (hs : size s = L.pattern.nnz)
    (hlx : Quot.mk _ (wrap s hs) = CompressedPattern.Internal.linearCompiled L.pattern 1 nJ (nI * nJ) (CompressedPattern.Lemmas.columnMajor_lt L.pattern)) :
    Tensor X (I × J) :=
  match SparseVector.Internal.scatterKernel (I := I × J) s hs L.values (toNat_uget_lt_of_entry_lt hlx
    (CompressedPattern.Internal.bounded_linearCompiled L.pattern 1 nJ _ (CompressedPattern.Lemmas.columnMajor_lt L.pattern))) with
  | some d => d
  | none => toDenseFormula L

/-- On the store of the positions, `toDenseArray` is the formula. -/
theorem toDenseArray_eq (L : CompressedLayout X nJ nI) (s : Store ι) (hs : size s = L.pattern.nnz)
    (hlx : Quot.mk _ (wrap s hs) = CompressedPattern.Internal.linearCompiled L.pattern 1 nJ (nI * nJ) (CompressedPattern.Lemmas.columnMajor_lt L.pattern)) :
    toDenseArray (I := I) (J := J) L s hs hlx = toDenseFormula L := by
  unfold toDenseArray
  split
  · rename_i d hd
    have hn := (SparseVector.Internal.fit_of_scatterKernel_eq_some s hs L.values _ hd).2.2.2.2
    apply Tensor.Lemmas.ext
    rintro ⟨i, j⟩
    rw [toDenseFormula, Tensor.Lemmas.getElem_ofFn]
    cases hf : L.pattern.find (toFin j) (toFin i).1 with
    | none =>
      rw [CompressedLayout.get, hf]
      refine SparseVector.Internal.getElem_scatterKernel_eq_zero s hs L.values _ hd (i, j) fun k hk hki => ?_
      rw [toNat_uget_eq L s hs hlx k hk, IndexType.val_toFin_pair, Nat.mul_one, Nat.add_comm ((toFin i).1 * nJ)] at hki
      have hJ : 0 < nJ := Nat.pos_of_ne_zero fun e => by have := (toFin j).2; omega
      have key : ∀ c b : Nat, c < nJ → (c + b * nJ) / nJ = b ∧ (c + b * nJ) % nJ = c :=
        fun c b hc => (Nat.div_mod_unique hJ).2 ⟨by rw [Nat.mul_comm nJ], hc⟩
      let kk : Fin L.pattern.nnz := ⟨k.toNat, lt_of_lt_of_eq hk hs⟩
      have e1 := key (L.pattern.pointers.segmentOf kk).1 L.pattern.indices.table[kk] (L.pattern.pointers.segmentOf kk).2
      have e2 := key (toFin j).1 (toFin i).1 (toFin j).2
      rw [hki] at e1
      obtain ⟨hi, ho⟩ : L.pattern.indices.table[kk] = (toFin i).1 ∧ (L.pattern.pointers.segmentOf kk).1 = (toFin j).1 :=
        ⟨e1.1.symm.trans e2.1, e1.2.symm.trans e2.2⟩
      have ho' : L.pattern.pointers.segmentOf ⟨k.toNat, lt_of_lt_of_eq hk hs⟩ = toFin j := Fin.ext (by simpa using ho)
      exact (CompressedPattern.Lemmas.find_eq_none_iff L.pattern _ _).1 hf ⟨k.toNat, lt_of_lt_of_eq hk hs⟩
        (ho' ▸ Tensor.Lemmas.Offsets.start_segmentOf_le L.pattern.pointers _) (ho' ▸ Tensor.Lemmas.Offsets.lt_finish_segmentOf L.pattern.pointers _) hi
    | some k =>
      rw [CompressedLayout.Lemmas.get_of_find_eq_some L _ _ k hf]
      obtain ⟨h1, h2, h3⟩ := (CompressedPattern.Lemmas.find_eq_some_iff L.pattern _ _ k).1 hf
      have ho : L.pattern.pointers.segmentOf k = toFin j := (Tensor.Lemmas.Offsets.segmentOf_eq_iff L.pattern.pointers k _).2 ⟨h1, h2⟩
      have hlt : k.1.toUSize.toNat < size s := toNat_toUSize_lt_size s _ k.1 hs.ge hn k.2
      have ek : (⟨k.1.toUSize.toNat, lt_of_lt_of_eq hlt hs⟩ : Fin L.pattern.nnz) = k :=
        Fin.ext (USize.toNat_toUSize_of_lt k.1 (Nat.lt_trans k.isLt hn))
      have hu : IndexInteger.toNat (IndexInteger.uget s k.1.toUSize hlt) = (toFin (i, j)).1 := by
        rw [toNat_uget_eq L s hs hlx, IndexType.val_toFin_pair, ek, ho, h3]
        omega
      rw [SparseVector.Internal.getElem_scatterKernel s hs L.values _ hd
        (fun k k' hk hk' h => ?_) (i, j) k.1.toUSize hlt hu]
      · exact congrArg (fun j : Fin L.pattern.nnz => L.values[j]) ek
      · rw [toNat_uget_eq L s hs hlx k hk, toNat_uget_eq L s hs hlx k' hk'] at h
        exact USize.toNat_inj.1 (Fin.mk.inj (CompressedPattern.Lemmas.eq_of_columnMajor_eq L.pattern h))
  · rfl

/-- The dense matrix of a layout: the size rule and one match on the storage of the row-major positions of
the stored entries, whose branch runs `toDenseArray`. The function passed to `withStorage` is one call.
`CscMatrix.toDenseImpl` is this definition. -/
@[inline] def toDense (L : CompressedLayout X nJ nI) : Tensor X (I × J) :=
  withStorage (CompressedPattern.Internal.linearCompiled L.pattern 1 nJ (nI * nJ) (CompressedPattern.Lemmas.columnMajor_lt L.pattern))
    (fun _ => toDenseFormula L) (fun s hs _ hlx => toDenseArray L s hs hlx)
    (fun s hs _ hlx => toDenseArray_eq L s hs hlx)

end CscMatrix.Internal

end NumLean
