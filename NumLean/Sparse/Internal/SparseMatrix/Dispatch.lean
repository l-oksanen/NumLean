/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Internal.Compressed.Linear
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Sparse.Internal.SparseVector.KernelsSpec

/-!
# `SparseMatrix.Internal.toDense`: the dense matrix of a compressed layout, by rows or by columns

The facts behind `SparseMatrix.toDenseImpl` (`NumLean/Sparse/SparseMatrix.lean`), stated on the layout, so that this
file does not import `SparseMatrix`. The stored entry `k` of a layout `L` is at the dense position
`pointers.segmentOf k * so + indices.table[k] * si` of `I × J` (`toFin (i, j) = toFin i * nJ + toFin j` of
`IndexType`): with the strides `(so, si) = (nJ, 1)` when the segments are the rows and `(1, nJ)` when they are the
columns. The positions are `CompressedPattern.Internal.linearCompiled L.pattern so si (nI * nJ)`, one pass over the
segments; they are distinct, and sorted only by rows.

* `rowsPosition_lt`, `colsPosition_lt`: the positions of the two strides are below `nI * nJ`;
  `rowsPosition_eq_iff`, `colsPosition_eq_iff`: the position of `k` is that of `(i, j)` exactly when `k` is in the
  segment of `(i, j)` with its inner index. `eq_of_position_eq`: the positions of different entries are different.
* `toDense L so si hb outerOf innerOf hpos` is the template of `Storage/Internal/IndexArray/WithStorage.lean` on the
  array of the positions: one `withStorage` on its storage, whose function is one call of `toDenseArray`. That runs
  the scatter kernel of `SparseVector.toDense` (`Internal/SparseVector/Kernels.lean`) at the target `I × J`, and falls
  back to the formula `toDenseFormula` (the search `L.get (outerOf ij) (innerOf ij)` at every entry) where the kernel
  gives `none`; the formula is also the cold branch. `outerOf` and `innerOf` place an entry `(i, j)` in the layout, and
  `hpos` says that they agree with the strides. The bound of the positions that the kernel needs comes from `hb`
  through the link of the store (`toNat_uget_eq`), and the distinctness that `getElem_scatterKernel` needs from
  `eq_of_position_eq`; no proof by assumption is used. `toDense_eq` says that it is the formula.
-/

@[expose] public section

namespace NumLean

namespace SparseMatrix.Internal

open IndexInteger IndexArray.Internal

universe u v w

/-! ### The positions of the stored entries -/

section Positions

variable {nI nJ : Nat}

/-- Two pairs of a remainder below `n` and a quotient are equal when their numbers `a + b * n` are. -/
private theorem add_mul_eq_add_mul_iff {n a b c d : Nat} (ha : a < n) (hc : c < n) :
    a + b * n = c + d * n ↔ a = c ∧ b = d := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have hn : 0 < n := by omega
  have h1 := congrArg (· / n) h
  have h2 := congrArg (· % n) h
  simp only [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hc, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at h1 h2
  exact ⟨h2, h1⟩

/-- By rows (`nI` segments, inner indices below `nJ`, strides `(nJ, 1)`) the position of a stored entry is below
`nI * nJ`. -/
theorem rowsPosition_lt (p : CompressedPattern nI nJ) (k : Fin p.nnz) :
    (p.pointers.segmentOf k).1 * nJ + p.indices.table[k] * 1 < nI * nJ :=
  CompressedPattern.Internal.linear_lt_mul_one p k

/-- By columns (`nJ` segments, inner indices below `nI`, strides `(1, nJ)`) the position of a stored entry is below
`nI * nJ`. -/
theorem colsPosition_lt (p : CompressedPattern nJ nI) (k : Fin p.nnz) :
    (p.pointers.segmentOf k).1 * 1 + p.indices.table[k] * nJ < nI * nJ := by
  have hi := p.indices.bounded k
  have ho := (p.pointers.segmentOf k).2
  calc (p.pointers.segmentOf k).1 * 1 + p.indices.table[k] * nJ < p.indices.table[k] * nJ + nJ := by omega
    _ = (p.indices.table[k] + 1) * nJ := (Nat.succ_mul _ _).symm
    _ ≤ nI * nJ := Nat.mul_le_mul_right _ hi

/-- By rows the position of the stored entry `k` is the row-major position `i * nJ + j` exactly when `k` is in the
row `i` at the column `j`. -/
theorem rowsPosition_eq_iff (p : CompressedPattern nI nJ) (k : Fin p.nnz) (i : Fin nI) (j : Fin nJ) :
    (p.pointers.segmentOf k).1 * nJ + p.indices.table[k] * 1 = i.1 * nJ + j.1 ↔
      p.pointers.segmentOf k = i ∧ p.indices.table[k] = j.1 := by
  rw [Nat.mul_one, Nat.add_comm _ p.indices.table[k], Nat.add_comm _ j.1,
    add_mul_eq_add_mul_iff (p.indices.bounded k) j.2, Fin.ext_iff]
  exact And.comm

/-- By columns the position of the stored entry `k` is the row-major position `i * nJ + j` exactly when `k` is in
the column `j` at the row `i`. -/
theorem colsPosition_eq_iff (p : CompressedPattern nJ nI) (k : Fin p.nnz) (i : Fin nI) (j : Fin nJ) :
    (p.pointers.segmentOf k).1 * 1 + p.indices.table[k] * nJ = i.1 * nJ + j.1 ↔
      p.pointers.segmentOf k = j ∧ p.indices.table[k] = i.1 := by
  rw [Nat.mul_one, Nat.add_comm (i.1 * nJ), add_mul_eq_add_mul_iff (p.pointers.segmentOf k).2 j.2, Fin.ext_iff]

end Positions

section Dispatch

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ] {nOuter nInner : Nat}

/-- Two stored entries at the same position are the same entry, when the position of an entry is that of `ij`
exactly when the entry is in the segment `outerOf ij` at the inner index `innerOf ij` (`hpos`): they are then in one
segment at one inner index, where the indices are strictly increasing. -/
theorem eq_of_position_eq (p : CompressedPattern nOuter nInner) (so si : Nat)
    (hb : ∀ k : Fin p.nnz, (p.pointers.segmentOf k).1 * so + p.indices.table[k] * si < nI * nJ)
    (outerOf : I × J → Fin nOuter) (innerOf : I × J → Fin nInner)
    (hpos : ∀ (ij : I × J) (k : Fin p.nnz), (p.pointers.segmentOf k).1 * so + p.indices.table[k] * si = (toFin ij).1 ↔
      p.pointers.segmentOf k = outerOf ij ∧ p.indices.table[k] = (innerOf ij).1)
    {k k' : Fin p.nnz}
    (h : (p.pointers.segmentOf k).1 * so + p.indices.table[k] * si =
      (p.pointers.segmentOf k').1 * so + p.indices.table[k'] * si) :
    k = k' := by
  let ij : I × J := fromFin ⟨_, hb k⟩
  have hij : (toFin ij).1 = (p.pointers.segmentOf k).1 * so + p.indices.table[k] * si := by
    simp only [ij, IndexType.toFin_fromFin]
  obtain ⟨ho, hi⟩ := (hpos ij k).1 hij.symm
  obtain ⟨ho', hi'⟩ := (hpos ij k').1 (h.symm.trans hij.symm)
  have h1 := (CompressedPattern.Lemmas.find_eq_some_iff p (outerOf ij) (innerOf ij).1 k).2
    ⟨ho ▸ Tensor.Lemmas.Offsets.start_segmentOf_le p.pointers k,
      ho ▸ Tensor.Lemmas.Offsets.lt_finish_segmentOf p.pointers k, hi⟩
  have h2 := (CompressedPattern.Lemmas.find_eq_some_iff p (outerOf ij) (innerOf ij).1 k').2
    ⟨ho' ▸ Tensor.Lemmas.Offsets.start_segmentOf_le p.pointers k',
      ho' ▸ Tensor.Lemmas.Offsets.lt_finish_segmentOf p.pointers k', hi'⟩
  exact Option.some.inj (h1.symm.trans h2)

variable [Zero X]

/-- The meaning of `toDense`, the entries by search: the entry at `ij` is the stored value found by the search in the
segment `outerOf ij` at the inner index `innerOf ij`, `0` if there is none. The cold branch of the size rule and the
fallback of the kernel. It is specialised for the caller's `outerOf` and `innerOf`, so that the cold branch builds no
closure. -/
@[noinline, specialize] def toDenseFormula (L : CompressedLayout X nOuter nInner) (outerOf : I × J → Fin nOuter)
    (innerOf : I × J → Fin nInner) : Tensor X (I × J) :=
  Tensor.ofFn fun ij => L.get (outerOf ij) (innerOf ij)

variable {ι : Type} [IndexInteger ι]

omit [Zero X] in
/-- Reading the store of the positions at `k` gives the position of the stored entry `k`. -/
theorem toNat_uget_eq (L : CompressedLayout X nOuter nInner) (so si : Nat)
    (hb : ∀ k : Fin L.pattern.nnz, (L.pattern.pointers.segmentOf k).1 * so + L.pattern.indices.table[k] * si < nI * nJ)
    (s : Store ι) (hs : size s = L.pattern.nnz)
    (hlx : Quot.mk _ (wrap s hs) = CompressedPattern.Internal.linearCompiled L.pattern so si (nI * nJ) hb)
    (k : USize) (hk : k.toNat < size s) :
    IndexInteger.toNat (IndexInteger.uget s k hk) =
      (L.pattern.pointers.segmentOf ⟨k.toNat, lt_of_lt_of_eq hk hs⟩).1 * so +
        L.pattern.indices.table[(⟨k.toNat, lt_of_lt_of_eq hk hs⟩ : Fin L.pattern.nnz)] * si := by
  rw [toNat_uget_eq_entry hlx k hk]
  exact CompressedPattern.Internal.getElem_linearCompiled L.pattern so si _ hb _

/-- The scatter kernel on the store `s` of the positions, as a tensor; the formula where the kernel gives `none`. -/
@[specialize] def toDenseArray (L : CompressedLayout X nOuter nInner) (so si : Nat)
    (hb : ∀ k : Fin L.pattern.nnz, (L.pattern.pointers.segmentOf k).1 * so + L.pattern.indices.table[k] * si < nI * nJ)
    (outerOf : I × J → Fin nOuter) (innerOf : I × J → Fin nInner)
    (s : Store ι) (hs : size s = L.pattern.nnz)
    (hlx : Quot.mk _ (wrap s hs) = CompressedPattern.Internal.linearCompiled L.pattern so si (nI * nJ) hb) :
    Tensor X (I × J) :=
  match SparseVector.Internal.scatterKernel (I := I × J) s hs L.values (toNat_uget_lt_of_entry_lt hlx
    (CompressedPattern.Internal.bounded_linearCompiled L.pattern so si _ hb)) with
  | some d => d
  | none => toDenseFormula L outerOf innerOf

/-- On the store of the positions, `toDenseArray` is the formula, when `outerOf` and `innerOf` agree with the
strides (`hpos`). -/
theorem toDenseArray_eq (L : CompressedLayout X nOuter nInner) (so si : Nat)
    (hb : ∀ k : Fin L.pattern.nnz, (L.pattern.pointers.segmentOf k).1 * so + L.pattern.indices.table[k] * si < nI * nJ)
    (outerOf : I × J → Fin nOuter) (innerOf : I × J → Fin nInner)
    (hpos : ∀ (ij : I × J) (k : Fin L.pattern.nnz),
      (L.pattern.pointers.segmentOf k).1 * so + L.pattern.indices.table[k] * si = (toFin ij).1 ↔
        L.pattern.pointers.segmentOf k = outerOf ij ∧ L.pattern.indices.table[k] = (innerOf ij).1)
    (s : Store ι) (hs : size s = L.pattern.nnz)
    (hlx : Quot.mk _ (wrap s hs) = CompressedPattern.Internal.linearCompiled L.pattern so si (nI * nJ) hb) :
    toDenseArray L so si hb outerOf innerOf s hs hlx = toDenseFormula L outerOf innerOf := by
  unfold toDenseArray
  split
  · rename_i d hd
    have hn := (SparseVector.Internal.fit_of_scatterKernel_eq_some s hs L.values _ hd).2.2.2.2
    apply Tensor.Lemmas.ext
    intro ij
    rw [toDenseFormula, Tensor.Lemmas.getElem_ofFn]
    cases hf : L.pattern.find (outerOf ij) (innerOf ij).1 with
    | none =>
      rw [CompressedLayout.get, hf]
      refine SparseVector.Internal.getElem_scatterKernel_eq_zero s hs L.values _ hd ij fun k hk hki => ?_
      rw [toNat_uget_eq L so si hb s hs hlx k hk] at hki
      obtain ⟨ho, hi⟩ := (hpos ij _).1 hki
      exact (CompressedPattern.Lemmas.find_eq_none_iff L.pattern _ _).1 hf ⟨k.toNat, lt_of_lt_of_eq hk hs⟩
        (ho ▸ Tensor.Lemmas.Offsets.start_segmentOf_le L.pattern.pointers _)
        (ho ▸ Tensor.Lemmas.Offsets.lt_finish_segmentOf L.pattern.pointers _) hi
    | some k =>
      rw [CompressedLayout.Lemmas.get_of_find_eq_some L _ _ k hf]
      obtain ⟨h1, h2, h3⟩ := (CompressedPattern.Lemmas.find_eq_some_iff L.pattern _ _ k).1 hf
      have ho : L.pattern.pointers.segmentOf k = outerOf ij :=
        (Tensor.Lemmas.Offsets.segmentOf_eq_iff L.pattern.pointers k _).2 ⟨h1, h2⟩
      have hlt : k.1.toUSize.toNat < size s := toNat_toUSize_lt_size s _ k.1 hs.ge hn k.2
      have ek : (⟨k.1.toUSize.toNat, lt_of_lt_of_eq hlt hs⟩ : Fin L.pattern.nnz) = k :=
        Fin.ext (USize.toNat_toUSize_of_lt k.1 (Nat.lt_trans k.isLt hn))
      have hu : IndexInteger.toNat (IndexInteger.uget s k.1.toUSize hlt) = (toFin ij).1 := by
        rw [toNat_uget_eq L so si hb s hs hlx, ek]
        exact (hpos ij k).2 ⟨ho, h3⟩
      rw [SparseVector.Internal.getElem_scatterKernel s hs L.values _ hd
        (fun k k' hk hk' h => ?_) ij k.1.toUSize hlt hu]
      · exact congrArg (fun j : Fin L.pattern.nnz => L.values[j]) ek
      · rw [toNat_uget_eq L so si hb s hs hlx k hk, toNat_uget_eq L so si hb s hs hlx k' hk'] at h
        exact USize.toNat_inj.1 (Fin.mk.inj (eq_of_position_eq L.pattern so si hb outerOf innerOf hpos h))
  · rfl

/-- The dense matrix of a layout whose stored entry `k` is at the position `segmentOf k * so + indices[k] * si` of
`I × J`: the size rule and one match on the storage of the positions, whose branch runs `toDenseArray`. The function
passed to `withStorage` is one call. `SparseMatrix.toDenseImpl` is this definition, at the strides of its
orientation. -/
@[inline] def toDense (L : CompressedLayout X nOuter nInner) (so si : Nat)
    (hb : ∀ k : Fin L.pattern.nnz, (L.pattern.pointers.segmentOf k).1 * so + L.pattern.indices.table[k] * si < nI * nJ)
    (outerOf : I × J → Fin nOuter) (innerOf : I × J → Fin nInner)
    (hpos : ∀ (ij : I × J) (k : Fin L.pattern.nnz),
      (L.pattern.pointers.segmentOf k).1 * so + L.pattern.indices.table[k] * si = (toFin ij).1 ↔
        L.pattern.pointers.segmentOf k = outerOf ij ∧ L.pattern.indices.table[k] = (innerOf ij).1) :
    Tensor X (I × J) :=
  withStorage (CompressedPattern.Internal.linearCompiled L.pattern so si (nI * nJ) hb)
    (fun _ => toDenseFormula L outerOf innerOf) (fun s hs _ hlx => toDenseArray L so si hb outerOf innerOf s hs hlx)
    (fun s hs _ hlx => toDenseArray_eq L so si hb outerOf innerOf hpos s hs hlx)

/-- `toDense` is its formula. -/
theorem toDense_eq (L : CompressedLayout X nOuter nInner) (so si : Nat)
    (hb : ∀ k : Fin L.pattern.nnz, (L.pattern.pointers.segmentOf k).1 * so + L.pattern.indices.table[k] * si < nI * nJ)
    (outerOf : I × J → Fin nOuter) (innerOf : I × J → Fin nInner)
    (hpos : ∀ (ij : I × J) (k : Fin L.pattern.nnz),
      (L.pattern.pointers.segmentOf k).1 * so + L.pattern.indices.table[k] * si = (toFin ij).1 ↔
        L.pattern.pointers.segmentOf k = outerOf ij ∧ L.pattern.indices.table[k] = (innerOf ij).1) :
    toDense L so si hb outerOf innerOf hpos = toDenseFormula L outerOf innerOf :=
  withStorage_eq _ _ _ _

end Dispatch

end SparseMatrix.Internal

end NumLean
