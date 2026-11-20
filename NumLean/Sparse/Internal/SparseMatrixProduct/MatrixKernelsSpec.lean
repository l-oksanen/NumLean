module

public import NumLean.Sparse.Internal.SparseMatrixProduct.MatrixKernels
public import NumLean.Sparse.Internal.SparseMatrixProduct.KernelsSpec

/-!
# What the kernels of the products with a dense matrix compute

`get_addScaledBlock` is the component law of the block operation of the products with a dense matrix:
component `dst + c` (`c < w`) of the result is `out[dst + c] + a * vals[src + c]`, and every other
component is unchanged. It is an instance of `ArrayType.Internal.get_blockLoop`, as `ArrayType.Internal.get_addBlock`
is, with the sum the other way round.

On the stores of the pointers and of the indices of a layout `L` (linked by `hlp` and `hlx`), the entry
`(o, l)` of a result of `rowMatrixKernel`, at the flat position `o * nL + l`, is
`L.foldSegment o 0 fun acc j v => acc + v * B[j * nL + l]` (`getElem_rowMatrixKernel`), and the entry `(n, l)`
of a result of `scatterMatrixKernel`, at `n * nL + l`, is `L.foldInner n 0 fun acc o v => acc + v * B[o * nL + l]`
(`getElem_scatterMatrixKernel`): the additions in stored order (in increasing stored position for the
scatter kernel), from `0`, the stored value on the left. The statements are exact for every `R` with `Zero`,
`Add` and `Mul` and no laws.

Both kernels are the segment walk (`Tensor/Internal/Compressed/SegmentLoop.lean`), so the proofs are its row
form `obs_segmentWalk_eq_foldSegment` and its scatter form `obs_segmentWalk_eq_foldInner`, observing the entry
`(o, l)` (`(n, l)`) for a fixed `l`, with one step lemma each from `get_addScaledBlock`: the step at a stored
position adds its product to the block of its segment (of its stored index), and the block of another row
does not hold the entry (`ArrayType.Internal.mem_block_iff`). The `USize` block offsets are exact by
`USize.toNat_mul_block`; that a result `some y` has passed the size test is `Option.dite_none_right_eq_some`.
No distinctness of the stored indices is used.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Add R] [Mul R]
  {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {nOuter nInner : Nat}

omit [HasDefaultFlatRepr R Rs] in
/-- **The component law of `addScaledBlock`.** Component `dst + c` (`c < w`) of the result is
`out[dst + c] + a * vals[src + c]`; every other component is that of `out`. -/
theorem get_addScaledBlock (a : R) (vals : Rs) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (out : Rs)
    (hout : ArrayType.size out = m) (i : Nat) (hi : i < m) :
    ArrayType.get (addScaledBlock a vals src dst w m hsrc hv hdst hm out hout).1 i
        (by rw [(addScaledBlock a vals src dst w m hsrc hv hdst hm out hout).2]; exact hi) =
      if h : dst.toNat ≤ i ∧ i < dst.toNat + w.toNat then
        ArrayType.get out i (by omega) +
          a * ArrayType.get vals (src.toNat + (i - dst.toNat)) (by omega)
      else ArrayType.get out i (by omega) :=
  ArrayType.Internal.get_blockLoop (fun v o => o + a * v) vals src dst w m hsrc hv hdst hm
    (fun j s => addScaledBlock.loop a vals src dst w m hsrc hv hdst hm j s.1 s.2)
    (fun j s => by rw [addScaledBlock.loop]) out hout i hi

variable [Zero R]

/-- **The row kernel with a dense matrix computes the fold.** On the stores `sp` of the pointers and `sx` of the
indices of `L` (linked by `hlp` and `hlx`), the entry `(o, l)` of a result of `rowMatrixKernel` with the values
of `L`, at the flat position `o * nL + l`, is `L.foldSegment o 0 fun acc j v => acc + v * B[j * nL + l]`: the
additions of the fold, in stored order from `0`, the stored value on the left. `hb` is any proof. -/
theorem getElem_rowMatrixKernel {nL : Nat} (L : CompressedLayout R nOuter nInner) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (B : Tensor R (Fin (nInner * nL))) {y : Tensor R (Fin (nOuter * nL))}
    (hy : rowMatrixKernel sp hp sx hx hb L.values B = some y) (o : Fin nOuter) (l : Fin nL) :
    y[(⟨o.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ : Fin (nOuter * nL))] =
      L.foldSegment o 0 fun acc j v =>
        acc + v * B[(⟨j.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 l.2⟩ : Fin (nInner * nL))] := by
  unfold rowMatrixKernel at hy
  obtain ⟨hfit, hy⟩ := Option.dite_none_right_eq_some.mp hy
  obtain rfl := Option.some.inj hy
  have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : L.pattern.nnz.toUSize.toNat = L.pattern.nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
  have hnL : nL.toUSize.toNat = nL := USize.toNat_toUSize_of_lt _ hfit.2.2.2.1
  have hvals : ArrayType.size L.values.data = L.pattern.nnz := by rw [L.values.size_data, Nat.mul_one]
  have hbs : ArrayType.size B.data = nInner * nL.toUSize.toNat := by rw [B.size_data, Nat.mul_one, hnL]
  have hm : nOuter * nL.toUSize.toNat < USize.size := by rw [hnL]; exact hfit.2.2.2.2.1
  have hnj : nInner * nL.toUSize.toNat < USize.size := by rw [hnL]; exact hfit.2.2.2.2.2
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2.1)]; exact hb k hk
  let σ := { z : Rs // ArrayType.size z = nOuter * nL }
  let load : (o : USize) → o.toNat < nOuter → { d : USize // d.toNat + nL.toUSize.toNat ≤ nOuter * nL } :=
    fun o ho => ⟨o * nL.toUSize, by
      have := (USize.toNat_mul_block o nL.toUSize nOuter ho hm).2
      rw [hnL] at this ⊢; exact this⟩
  let step := rowMatrixStep (nnz := L.pattern.nnz) L.values.data B.data nL.toUSize nInner (nOuter * nL) hvals
    hbs hnj hfit.2.2.2.2.1
  let obs : Fin nOuter → σ → R := fun q s =>
    ArrayType.get s.1 (q.1 * nL + l.1) (by rw [s.2]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right q.2 l.2)
  let s0 : σ := ⟨ArrayType.replicate (nOuter * nL) 0, ArrayType.size_replicate _ _⟩
  -- one step adds its product to the block of its segment
  have hstep : ∀ (o' : Fin nOuter) (k : Fin L.pattern.nnz) (s : σ) (q : Fin nOuter),
      obs q (step k.1.toUSize (L.innerIndex k).1.toUSize
        (USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ L.pattern.nnz.toUSize.toNat_lt_size))
        (USize.toNat_toUSize_lt_of_lt (L.innerIndex k).2 hfit.2.2.1)
        (load o'.1.toUSize (USize.toNat_toUSize_lt_of_lt o'.2 (hno ▸ nOuter.toUSize.toNat_lt_size))) s) =
        if o' = q then
          obs q s + L.values[k] *
            B[(⟨(L.innerIndex k).1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right (L.innerIndex k).2 l.2⟩ :
              Fin (nInner * nL))]
        else obs q s := by
    intro o' k s q
    have ho' : o'.1.toUSize.toNat = o'.1 := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hj : (L.innerIndex k).1.toUSize.toNat = (L.innerIndex k).1 :=
      USize.toNat_toUSize_of_lt _ (Nat.lt_trans (L.innerIndex k).2 hfit.2.2.1)
    have hdst : (o'.1.toUSize * nL.toUSize).toNat = o'.1 * nL := by
      rw [(USize.toNat_mul_block o'.1.toUSize nL.toUSize nOuter (by rw [ho']; exact o'.2) hm).1, ho', hnL]
    have hsrc : ((L.innerIndex k).1.toUSize * nL.toUSize).toNat = (L.innerIndex k).1 * nL := by
      rw [(USize.toNat_mul_block _ nL.toUSize nInner (by rw [hj]; exact (L.innerIndex k).2) hnj).1, hj, hnL]
    have hvk : ArrayType.uget L.values.data k.1.toUSize
          (by rw [hvals]; exact USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ L.pattern.nnz.toUSize.toNat_lt_size)) =
        L.values[k] := by
      rw [ArrayType.uget_eq, Tensor.Lemmas.getElem_eq_get_data L.values k (by rw [L.values.size_data, Nat.mul_one]; exact k.2)]
      exact ArrayType.get_congr _ (USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hfit.2.1)) _ _
    simp only [obs, step, load, rowMatrixStep]
    rw [get_addScaledBlock (hi := Nat.mul_add_lt_mul_of_lt_of_lt_right q.2 l.2), hvk]
    by_cases h : o' = q
    · subst h
      rw [dite_eq_left (by rw [hdst, hnL]; omega), ite_eq_left rfl]
      congr 2
      have hB : (L.innerIndex k).1 * nL + l.1 < ArrayType.size B.data := by
        rw [B.size_data, Nat.mul_one]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right (L.innerIndex k).2 l.2
      rw [Tensor.Lemmas.getElem_eq_get_data B _ hB]
      exact ArrayType.get_congr _ (by rw [hsrc, hdst]; dsimp only; omega) _ _
    · rw [dite_eq_right (fun hh => h (Fin.ext ((ArrayType.Internal.mem_block_iff nL q.1 o'.1 l.1 l.2).1
        (by rw [hdst, hnL] at hh; exact hh)))), ite_eq_right h]
  have key := obs_segmentWalk_eq_foldSegment L sp hp sx hx hlp hlx hb' load step (no := nOuter.toUSize)
    (nx := L.pattern.nnz.toUSize) hno hnx hfit.2.2.1 obs
    (fun acc j v =>
      acc + v * B[(⟨j.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 l.2⟩ : Fin (nInner * nL))])
    hstep s0 o
  have h0 : obs o s0 = 0 := ArrayType.get_replicate _ _ _ _
  rw [h0] at key
  rw [Tensor.Lemmas.getElem_eq_get_data _ _ (by
    show o.1 * nL + l.1 < ArrayType.size (segmentWalkStart sp sx hx hb' load step nOuter.toUSize
      L.pattern.nnz.toUSize _ _ _ s0).1
    rw [(segmentWalkStart sp sx hx hb' load step nOuter.toUSize L.pattern.nnz.toUSize _ _ _ s0).2]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2)]
  exact key

/-- **The scatter kernel with a dense matrix adds in the order of `foldInner`.** On the stores `sp` of
the pointers and `sx` of the indices of `L` (linked by `hlp` and `hlx`), the entry `(n, l)` of a result
of `scatterMatrixKernel` with the values of `L`, at the flat position `n * nL + l`, is
`L.foldInner n 0 fun acc o v => acc + v * B[o * nL + l]`: the additions to the entry happen in
increasing stored position, from `0`, the stored value on the left. `hb` is any proof. -/
theorem getElem_scatterMatrixKernel {nL : Nat} (L : CompressedLayout R nOuter nInner) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (B : Tensor R (Fin (nOuter * nL))) {y : Tensor R (Fin (nInner * nL))}
    (hy : scatterMatrixKernel sp hp sx hx hb L.values B = some y) (n : Fin nInner) (l : Fin nL) :
    y[(⟨n.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right n.2 l.2⟩ : Fin (nInner * nL))] =
      L.foldInner n 0 fun acc o v =>
        acc + v * B[(⟨o.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ : Fin (nOuter * nL))] := by
  unfold scatterMatrixKernel at hy
  obtain ⟨hfit, hy⟩ := Option.dite_none_right_eq_some.mp hy
  obtain rfl := Option.some.inj hy
  have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : L.pattern.nnz.toUSize.toNat = L.pattern.nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
  have hnL : nL.toUSize.toNat = nL := USize.toNat_toUSize_of_lt _ hfit.2.2.2.1
  have hvals : ArrayType.size L.values.data = L.pattern.nnz := by rw [L.values.size_data, Nat.mul_one]
  have hbs : ArrayType.size B.data = nOuter * nL.toUSize.toNat := by rw [B.size_data, Nat.mul_one, hnL]
  have hnoL : nOuter * nL.toUSize.toNat < USize.size := by rw [hnL]; exact hfit.2.2.2.2.1
  have hnM : nInner * nL.toUSize.toNat = nInner * nL := by rw [hnL]
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2.1)]; exact hb k hk
  let σ := { z : Rs // ArrayType.size z = nInner * nL }
  let load : (o : USize) → o.toNat < nOuter →
      { d : USize // d.toNat + nL.toUSize.toNat ≤ ArrayType.size B.data } :=
    fun o ho => ⟨o * nL.toUSize, by rw [hbs]; exact (USize.toNat_mul_block o nL.toUSize nOuter ho hnoL).2⟩
  let step := scatterMatrixStep (nnz := L.pattern.nnz) L.values.data B.data nL.toUSize nInner (nInner * nL)
    hvals (by rw [hbs]; exact hnoL) hnM hfit.2.2.2.2.2
  let obs : Fin nInner → σ → R := fun q s =>
    ArrayType.get s.1 (q.1 * nL + l.1) (by rw [s.2]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right q.2 l.2)
  let s0 : σ := ⟨ArrayType.replicate (nInner * nL) 0, ArrayType.size_replicate _ _⟩
  -- one step adds its product to the block of its stored index
  have hstep : ∀ (o' : Fin nOuter) (k : Fin L.pattern.nnz) (s : σ) (q : Fin nInner),
      obs q (step k.1.toUSize (L.innerIndex k).1.toUSize
        (USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ L.pattern.nnz.toUSize.toNat_lt_size))
        (USize.toNat_toUSize_lt_of_lt (L.innerIndex k).2 hfit.2.2.1)
        (load o'.1.toUSize (USize.toNat_toUSize_lt_of_lt o'.2 (hno ▸ nOuter.toUSize.toNat_lt_size))) s) =
        if L.innerIndex k = q then
          obs q s + L.values[k] *
            B[(⟨o'.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o'.2 l.2⟩ : Fin (nOuter * nL))]
        else obs q s := by
    intro o' k s q
    have ho' : o'.1.toUSize.toNat = o'.1 := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hj : (L.innerIndex k).1.toUSize.toNat = (L.innerIndex k).1 :=
      USize.toNat_toUSize_of_lt _ (Nat.lt_trans (L.innerIndex k).2 hfit.2.2.1)
    have hsrc : (o'.1.toUSize * nL.toUSize).toNat = o'.1 * nL := by
      rw [(USize.toNat_mul_block o'.1.toUSize nL.toUSize nOuter (by rw [ho']; exact o'.2) hnoL).1, ho', hnL]
    have hdst : ((L.innerIndex k).1.toUSize * nL.toUSize).toNat = (L.innerIndex k).1 * nL := by
      rw [(USize.toNat_mul_block _ nL.toUSize nInner (by rw [hj]; exact (L.innerIndex k).2)
        (hnM ▸ hfit.2.2.2.2.2)).1, hj, hnL]
    have hvk : ArrayType.uget L.values.data k.1.toUSize
          (by rw [hvals]; exact USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ L.pattern.nnz.toUSize.toNat_lt_size)) =
        L.values[k] := by
      rw [ArrayType.uget_eq, Tensor.Lemmas.getElem_eq_get_data L.values k (by rw [L.values.size_data, Nat.mul_one]; exact k.2)]
      exact ArrayType.get_congr _ (USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hfit.2.1)) _ _
    simp only [obs, step, load, scatterMatrixStep]
    rw [get_addScaledBlock (hi := Nat.mul_add_lt_mul_of_lt_of_lt_right q.2 l.2), hvk]
    by_cases h : L.innerIndex k = q
    · subst h
      rw [dite_eq_left (by rw [hdst, hnL]; omega), ite_eq_left rfl]
      congr 2
      have hB : o'.1 * nL + l.1 < ArrayType.size B.data := by
        rw [B.size_data, Nat.mul_one]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right o'.2 l.2
      rw [Tensor.Lemmas.getElem_eq_get_data B _ hB]
      exact ArrayType.get_congr _ (by rw [hsrc, hdst]; dsimp only; omega) _ _
    · rw [dite_eq_right (fun hh => h (Fin.ext ((ArrayType.Internal.mem_block_iff nL q.1 (L.innerIndex k).1 l.1 l.2).1
        (by rw [hdst, hnL] at hh; exact hh)))), ite_eq_right h]
  have key := obs_segmentWalk_eq_foldInner L sp hp sx hx hlp hlx hb' load step (no := nOuter.toUSize)
    (nx := L.pattern.nnz.toUSize) hno hnx hfit.2.2.1 obs
    (fun acc o v =>
      acc + v * B[(⟨o.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ : Fin (nOuter * nL))])
    hstep s0 n
  have h0 : obs n s0 = 0 := ArrayType.get_replicate _ _ _ _
  rw [h0] at key
  rw [Tensor.Lemmas.getElem_eq_get_data _ _ (by
    show n.1 * nL + l.1 < ArrayType.size (segmentWalkStart sp sx hx hb' load step nOuter.toUSize
      L.pattern.nnz.toUSize _ _ _ s0).1
    rw [(segmentWalkStart sp sx hx hb' load step nOuter.toUSize L.pattern.nnz.toUSize _ _ _ s0).2]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right n.2 l.2)]
  exact key

end CompressedLayout.Internal

end NumLean
