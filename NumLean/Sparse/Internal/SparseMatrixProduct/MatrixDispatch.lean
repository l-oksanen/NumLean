module

public import NumLean.Sparse.Internal.SparseMatrixProduct.RowDispatch
public import NumLean.Sparse.Internal.SparseMatrixProduct.MatrixKernelsSpec

/-!
# `rowMatrix` and `scatterMatrix`: the dispatch of the kernels of the products with a dense matrix

`rowMatrix L B` is the flat row-major matrix whose entry `(o, l)`, at `o * nL + l`, adds `v * B[j, l]` over
the stored entries of the segment `o` of `L`, in stored order, from `0`; `scatterMatrix L B` is the one whose
entry `(n, l)` adds `v * B[o, l]` over the stored entries with inner index `n`, in increasing stored position,
from `0`. Their meanings are the cold formulas `rowMatrixFormula` (the `foldSegment` of
`getElem_rowMatrixKernel`) and `scatterMatrixFormula` (the `foldInner` of `getElem_scatterMatrixKernel`),
built from `ArrayType.ofFn` over the flat position `q` with `Fin.divNat` and `Fin.modNat`. The code is the
two-input form of the template of `Storage/Internal/IndexArray/Dispatch.lean`, as `segmentProduct`
(`RowDispatch.lean`): the outer `withStorage` on the pointers applies one call (`rowMatrixInner`), whose
`withStorage` on the indices applies one call (`rowMatrixArray`), which runs the kernel and falls back to the
formula where it gives `none`; the `some` case is the specification (`MatrixKernelsSpec.lean`). The same for
`scatterMatrix`.

`CsrMatrix.Internal.matMul` and `CscMatrix.Internal.matMul` read `B` as a `Tensor R (Fin (nJ * nL))` and
the result as a `Tensor R (I × L)` (`Tensor.reindex`, no copy). The position of `(i, l)` in the flat
matrix is `toFin i * nL + toFin l` (`IndexType.toFin_prod`, `finProdFinEquiv_apply_val`).
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Zero R] [Add R] [Mul R]
  {nOuter nInner nL : Nat}

/-- Every position of a flat matrix of `a` rows and `w` columns is `o * w + l`. -/
theorem exists_mul_add_of_fin {a w : Nat} (q : Fin (a * w)) :
    ∃ (o : Fin a) (l : Fin w), q = ⟨o.1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ :=
  ⟨q.divNat, q.modNat, Fin.ext (by
    show q.1 = q.divNat.1 * w + q.modNat.1
    rw [Fin.coe_divNat, Fin.coe_modNat]
    exact (Nat.div_add_mod' q.1 w).symm)⟩

/-- The meaning of `rowMatrix`: the entry at the flat position `q` is the fold over the segment `q / nL` of
`acc + v * B[j * nL + q % nL]`. Built from `ArrayType.ofFn` directly. The cold branch of the size rules and
the fallback of the kernel. -/
@[noinline] def rowMatrixFormula (L : CompressedLayout R nOuter nInner)
    (B : Tensor R (Fin (nInner * nL))) : Tensor R (Fin (nOuter * nL)) :=
  ⟨ArrayType.ofFn (nOuter * nL) fun q =>
      L.foldSegment q.divNat 0 fun acc j v =>
        acc + v * B[(⟨j.1 * nL + q.modNat.1, Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 q.modNat.2⟩ :
          Fin (nInner * nL))],
    by rw [ArrayType.size_ofFn, Nat.mul_one]⟩

/-- Entry `(o, l)` of `rowMatrixFormula`. -/
theorem getElem_rowMatrixFormula (L : CompressedLayout R nOuter nInner)
    (B : Tensor R (Fin (nInner * nL))) (o : Fin nOuter) (l : Fin nL) :
    (rowMatrixFormula L B)[(⟨o.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ :
        Fin (nOuter * nL))] =
      L.foldSegment o 0 fun acc j v =>
        acc + v * B[(⟨j.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 l.2⟩ :
          Fin (nInner * nL))] := by
  have hl := l.2
  have hpos : 0 < nL := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
  rw [Tensor.Lemmas.getElem_eq_get_data _ _ (by
    rw [(rowMatrixFormula L B).size_data, Nat.mul_one]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2)]
  simp only [rowMatrixFormula, ArrayType.get_ofFn]
  have hd : (⟨o.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ :
      Fin (nOuter * nL)).divNat = o :=
    Fin.ext (by
      rw [Fin.coe_divNat]
      show (o.1 * nL + l.1) / nL = o.1
      rw [Nat.mul_comm o.1, Nat.mul_add_div hpos, Nat.div_eq_of_lt hl, Nat.add_zero])
  have hm : (⟨o.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ :
      Fin (nOuter * nL)).modNat.1 = l.1 := by
    rw [Fin.coe_modNat]
    exact Nat.mul_add_mod_of_lt hl
  rw [hd]
  congr 1
  funext acc j v
  congr 2
  exact congrArg (fun z => B[z]) (Fin.ext (by simp only [hm]))

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The row kernel on the stores `sp` of the pointers and `sx` of the indices of `L` (linked by `hlx`); the
formula where the kernel gives `none`. -/
@[specialize] def rowMatrixArray (L : CompressedLayout R nOuter nInner)
    (B : Tensor R (Fin (nInner * nL))) (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ)
    (hx : size sx = L.pattern.nnz) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) :
    Tensor R (Fin (nOuter * nL)) :=
  match rowMatrixKernel sp hp sx hx (toNat_uget_lt_of_entry_lt hlx L.pattern.bounded) L.values B with
  | some y => y
  | none => rowMatrixFormula L B

/-- On the stores of `L`, `rowMatrixArray` is the formula. -/
theorem rowMatrixArray_eq (L : CompressedLayout R nOuter nInner) (B : Tensor R (Fin (nInner * nL)))
    (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) :
    rowMatrixArray L B sp hp sx hx hlx = rowMatrixFormula L B := by
  unfold rowMatrixArray
  split
  · rename_i y hy
    refine Tensor.Lemmas.ext fun q => ?_
    obtain ⟨o, l, rfl⟩ := exists_mul_add_of_fin q
    rw [getElem_rowMatrixKernel L sp hp sx hx hlp hlx _ B hy o l, getElem_rowMatrixFormula]
  · rfl

/-- The dispatch on the storage of the indices, on the store `sp` of the pointers (linked by `hlp`): one
`withStorage`, whose function is one call of `rowMatrixArray`. -/
@[specialize] def rowMatrixInner (L : CompressedLayout R nOuter nInner)
    (B : Tensor R (Fin (nInner * nL))) (sp : Store ι) (hp : size sp = nOuter + 1)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) : Tensor R (Fin (nOuter * nL)) :=
  withStorage L.pattern.indices (fun _ => rowMatrixFormula L B)
    (fun sx hx _ hlx => rowMatrixArray L B sp hp sx hx hlx)
    (fun sx hx _ hlx => rowMatrixArray_eq L B sp hp sx hx hlp hlx)

theorem rowMatrixInner_eq (L : CompressedLayout R nOuter nInner) (B : Tensor R (Fin (nInner * nL)))
    (sp : Store ι) (hp : size sp = nOuter + 1) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) :
    rowMatrixInner L B sp hp hlp = rowMatrixFormula L B :=
  withStorage_eq _ _ _ _

/-- The flat matrix whose entry `(o, l)` adds `v * B[j, l]` over the stored entries of the segment `o` of `L`,
in stored order, from `0`: one match on the storage of the pointers, whose branch runs the dispatch on the
indices. The function passed to `withStorage` is one call. -/
@[inline] def rowMatrix (L : CompressedLayout R nOuter nInner) (B : Tensor R (Fin (nInner * nL))) :
    Tensor R (Fin (nOuter * nL)) :=
  withStorage L.pattern.pointers (fun _ => rowMatrixFormula L B)
    (fun sp hp _ hlp => rowMatrixInner L B sp hp hlp)
    (fun sp hp _ hlp => rowMatrixInner_eq L B sp hp hlp)

/-- `rowMatrix` is its formula. -/
theorem rowMatrix_eq (L : CompressedLayout R nOuter nInner) (B : Tensor R (Fin (nInner * nL))) :
    rowMatrix L B = rowMatrixFormula L B :=
  withStorage_eq _ _ _ _

/-- Entry `(o, l)` of `rowMatrix`: the fold over the segment `o`. -/
theorem getElem_rowMatrix (L : CompressedLayout R nOuter nInner) (B : Tensor R (Fin (nInner * nL)))
    (o : Fin nOuter) (l : Fin nL) :
    (rowMatrix L B)[(⟨o.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ :
        Fin (nOuter * nL))] =
      L.foldSegment o 0 fun acc j v =>
        acc + v * B[(⟨j.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 l.2⟩ :
          Fin (nInner * nL))] := by
  rw [rowMatrix_eq, getElem_rowMatrixFormula]

/-- The meaning of `scatterMatrix`: the entry at the flat position `q` is the fold over the stored entries with
inner index `q / nL` of `acc + v * B[o * nL + q % nL]`. Built from `ArrayType.ofFn` directly. -/
@[noinline] def scatterMatrixFormula (L : CompressedLayout R nOuter nInner)
    (B : Tensor R (Fin (nOuter * nL))) : Tensor R (Fin (nInner * nL)) :=
  ⟨ArrayType.ofFn (nInner * nL) fun q =>
      L.foldInner q.divNat 0 fun acc o v =>
        acc + v * B[(⟨o.1 * nL + q.modNat.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 q.modNat.2⟩ :
          Fin (nOuter * nL))],
    by rw [ArrayType.size_ofFn, Nat.mul_one]⟩

/-- Entry `(n, l)` of `scatterMatrixFormula`. -/
theorem getElem_scatterMatrixFormula (L : CompressedLayout R nOuter nInner)
    (B : Tensor R (Fin (nOuter * nL))) (n : Fin nInner) (l : Fin nL) :
    (scatterMatrixFormula L B)[(⟨n.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right n.2 l.2⟩ :
        Fin (nInner * nL))] =
      L.foldInner n 0 fun acc o v =>
        acc + v * B[(⟨o.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ :
          Fin (nOuter * nL))] := by
  have hl := l.2
  have hpos : 0 < nL := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
  rw [Tensor.Lemmas.getElem_eq_get_data _ _ (by
    rw [(scatterMatrixFormula L B).size_data, Nat.mul_one]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right n.2 l.2)]
  simp only [scatterMatrixFormula, ArrayType.get_ofFn]
  have hd : (⟨n.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right n.2 l.2⟩ :
      Fin (nInner * nL)).divNat = n :=
    Fin.ext (by
      rw [Fin.coe_divNat]
      show (n.1 * nL + l.1) / nL = n.1
      rw [Nat.mul_comm n.1, Nat.mul_add_div hpos, Nat.div_eq_of_lt hl, Nat.add_zero])
  have hm : (⟨n.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right n.2 l.2⟩ :
      Fin (nInner * nL)).modNat.1 = l.1 := by
    rw [Fin.coe_modNat]
    exact Nat.mul_add_mod_of_lt hl
  rw [hd]
  congr 1
  funext acc o v
  congr 2
  exact congrArg (fun z => B[z]) (Fin.ext (by simp only [hm]))

/-- The scatter kernel on the stores `sp` of the pointers and `sx` of the indices of `L` (linked by `hlx`);
the formula where the kernel gives `none`. -/
@[specialize] def scatterMatrixArray (L : CompressedLayout R nOuter nInner)
    (B : Tensor R (Fin (nOuter * nL))) (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ)
    (hx : size sx = L.pattern.nnz) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) :
    Tensor R (Fin (nInner * nL)) :=
  match scatterMatrixKernel sp hp sx hx (toNat_uget_lt_of_entry_lt hlx L.pattern.bounded) L.values B with
  | some y => y
  | none => scatterMatrixFormula L B

/-- On the stores of `L`, `scatterMatrixArray` is the formula. -/
theorem scatterMatrixArray_eq (L : CompressedLayout R nOuter nInner) (B : Tensor R (Fin (nOuter * nL)))
    (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) :
    scatterMatrixArray L B sp hp sx hx hlx = scatterMatrixFormula L B := by
  unfold scatterMatrixArray
  split
  · rename_i y hy
    refine Tensor.Lemmas.ext fun q => ?_
    obtain ⟨n, l, rfl⟩ := exists_mul_add_of_fin q
    rw [getElem_scatterMatrixKernel L sp hp sx hx hlp hlx _ B hy n l, getElem_scatterMatrixFormula]
  · rfl

/-- The dispatch on the storage of the indices, on the store `sp` of the pointers (linked by `hlp`): one
`withStorage`, whose function is one call of `scatterMatrixArray`. -/
@[specialize] def scatterMatrixInner (L : CompressedLayout R nOuter nInner)
    (B : Tensor R (Fin (nOuter * nL))) (sp : Store ι) (hp : size sp = nOuter + 1)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) : Tensor R (Fin (nInner * nL)) :=
  withStorage L.pattern.indices (fun _ => scatterMatrixFormula L B)
    (fun sx hx _ hlx => scatterMatrixArray L B sp hp sx hx hlx)
    (fun sx hx _ hlx => scatterMatrixArray_eq L B sp hp sx hx hlp hlx)

theorem scatterMatrixInner_eq (L : CompressedLayout R nOuter nInner)
    (B : Tensor R (Fin (nOuter * nL))) (sp : Store ι) (hp : size sp = nOuter + 1)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) :
    scatterMatrixInner L B sp hp hlp = scatterMatrixFormula L B :=
  withStorage_eq _ _ _ _

/-- The flat matrix whose entry `(n, l)` adds `v * B[o, l]` over the stored entries with inner index `n`, in
increasing stored position, from `0`: one match on the storage of the pointers, whose branch runs the
dispatch on the indices. The function passed to `withStorage` is one call. -/
@[inline] def scatterMatrix (L : CompressedLayout R nOuter nInner) (B : Tensor R (Fin (nOuter * nL))) :
    Tensor R (Fin (nInner * nL)) :=
  withStorage L.pattern.pointers (fun _ => scatterMatrixFormula L B)
    (fun sp hp _ hlp => scatterMatrixInner L B sp hp hlp)
    (fun sp hp _ hlp => scatterMatrixInner_eq L B sp hp hlp)

/-- `scatterMatrix` is its formula. -/
theorem scatterMatrix_eq (L : CompressedLayout R nOuter nInner) (B : Tensor R (Fin (nOuter * nL))) :
    scatterMatrix L B = scatterMatrixFormula L B :=
  withStorage_eq _ _ _ _

/-- Entry `(n, l)` of `scatterMatrix`: the fold over the stored entries with inner index `n`. -/
theorem getElem_scatterMatrix (L : CompressedLayout R nOuter nInner) (B : Tensor R (Fin (nOuter * nL)))
    (n : Fin nInner) (l : Fin nL) :
    (scatterMatrix L B)[(⟨n.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right n.2 l.2⟩ :
        Fin (nInner * nL))] =
      L.foldInner n 0 fun acc o v =>
        acc + v * B[(⟨o.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ :
          Fin (nOuter * nL))] := by
  rw [scatterMatrix_eq, getElem_scatterMatrixFormula]

end CompressedLayout.Internal

universe v w

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {J : Type w} {L : Type}
  {nI nJ nL : Nat} [IndexType I nI] [IndexType J nJ] [IndexType L nL] [Zero R] [Add R] [Mul R]

namespace CsrMatrix.Internal

/-- `A *ᵥ B`: the row kernel on the layout, `B` read as a `Tensor R (Fin (nJ * nL))` and the result as a
`Tensor R (I × L)` (no copy). -/
@[inline] def matMul (A : CsrMatrix R I J) (B : Tensor R (J × L)) : Tensor R (I × L) :=
  (CompressedLayout.Internal.rowMatrix A.layout (B.reindex (J := Fin (nJ * nL)) rfl)).reindex rfl

/-- Entry `(i, l)` of `A *ᵥ B`: the fold over the row `i`. -/
theorem getElem_matMul (A : CsrMatrix R I J) (B : Tensor R (J × L)) (i : I) (l : L) :
    (matMul A B)[(i, l)] =
      A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : J), l] := by
  rw [matMul, Tensor.Lemmas.getElem_reindex_of_fin, IndexType.toFin_pair i l]
  have h := CompressedLayout.Internal.getElem_rowMatrix A.layout
    (B.reindex (J := Fin (nJ * nL)) rfl) (toFin i) (toFin l)
  rw [h]
  congr 1
  funext acc j v
  rw [Tensor.Lemmas.getElem_reindex_to_fin]
  have e : (⟨j.1 * nL + (toFin l).1, Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 (toFin l).2⟩ :
      Fin (nJ * nL)) = toFin ((fromFin j : J), l) := by
    rw [IndexType.toFin_pair]
    simp only [IndexType.toFin_fromFin]
  rw [e, IndexType.fromFin_toFin]

end CsrMatrix.Internal

namespace CscMatrix.Internal

/-- `A *ᵥ B`: the scatter kernel on the layout (a segment is a column, the row `j` of `B` its scales), `B`
read as a `Tensor R (Fin (nJ * nL))` and the result as a `Tensor R (I × L)` (no copy). -/
@[inline] def matMul (A : CscMatrix R I J) (B : Tensor R (J × L)) : Tensor R (I × L) :=
  (CompressedLayout.Internal.scatterMatrix A.layout (B.reindex (J := Fin (nJ * nL)) rfl)).reindex rfl

/-- Entry `(i, l)` of `A *ᵥ B`: the fold over the entries of the row `i`. -/
theorem getElem_matMul (A : CscMatrix R I J) (B : Tensor R (J × L)) (i : I) (l : L) :
    (matMul A B)[(i, l)] =
      A.layout.foldInner (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : J), l] := by
  rw [matMul, Tensor.Lemmas.getElem_reindex_of_fin, IndexType.toFin_pair i l]
  have h := CompressedLayout.Internal.getElem_scatterMatrix A.layout
    (B.reindex (J := Fin (nJ * nL)) rfl) (toFin i) (toFin l)
  rw [h]
  congr 1
  funext acc j v
  rw [Tensor.Lemmas.getElem_reindex_to_fin]
  have e : (⟨j.1 * nL + (toFin l).1, Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 (toFin l).2⟩ :
      Fin (nJ * nL)) = toFin ((fromFin j : J), l) := by
    rw [IndexType.toFin_pair]
    simp only [IndexType.toFin_fromFin]
  rw [e, IndexType.fromFin_toFin]

end CscMatrix.Internal

end NumLean
