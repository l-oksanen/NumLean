module

public import NumLean.Sparse.Internal.CooTensor.Kernels
public import NumLean.Sparse.Internal.CooTensor.ToDense
public import NumLean.Sparse.Internal.SparseVector.ScatterSpec
public import NumLean.Storage.Internal.IndexArray.Dispatch

/-!
# `CooTensor.Internal.toDense`: the law of the scatter-add kernel and its dispatch

`scatterAddKernel` (`Internal/CooTensor/Kernels.lean`) adds the stored values into `Tensor.replicate 0`, one
whole `X` at a time (`HasFlatRepr.get` and `set` at the offset `indices[k] * nX`), through a table that may repeat
a position. Its law is the sequential one, with no distinctness and no law of `X`: the entry `i` of the result
is the fold, in table order, of `acc + vals[k]` over the entries `k` at the position `i`, from `0`
(`getElem_scatterAddKernel`). It is the scatter lemma of `Internal/SparseVector/ScatterSpec.lean`
(`scatter_obs_eq_foldl`) applied once, at the level of whole `X`s: the state is the output array, the
observation of a position `p` is the `X` at the offset `p * nX`, and the step `set` changes the observation of
the position it writes and, on disjoint blocks, no other.

`toDense` is then the template of `Storage/Internal/IndexArray/Dispatch.lean`: `toDenseFormula` (the fold of
`condFold`) is the meaning and the cold branch, `toDenseArray` runs the kernel on the store of the indices and
falls back to the formula where the kernel gives `none`, and `toDense` is one `withStorage` whose function is one
call of `toDenseArray`. The bound of the positions that the kernel needs is the `Bounded` hypothesis, through the
link of the store to the indices; no proof by assumption is used.
-/

@[expose] public section

namespace NumLean

namespace CooTensor.Internal

open IndexInteger IndexArray.Internal SparseVector.Internal

universe u v

section Kernel

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {ι : Type} [IndexInteger ι] {nnz : Nat}
  {X : Type*} {I : Type*} {nX nI : Nat} [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [Zero X] [Add X]

/-- A result of `scatterAddKernel` has passed the size test: no size or product wraps. -/
theorem fit_of_scatterAddKernel_eq_some (s : Store ι) (hs : size s = nnz) (vals : Tensor X (Fin nnz))
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) {d : Tensor X I}
    (hd : scatterAddKernel s hs vals hb = some d) : Fits nX nI nnz := by
  unfold scatterAddKernel at hd
  split at hd
  · assumption
  · cases hd

/-- **The law of `scatterAddKernel`.** The entry `i` of a result is the sum, in table order and from `0` with the
accumulator on the left, of the stored values whose position is `i`: the sequential law, for every `X`. -/
theorem getElem_scatterAddKernel (s : Store ι) (hs : size s = nnz) (vals : Tensor X (Fin nnz))
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) {d : Tensor X I}
    (hd : scatterAddKernel s hs vals hb = some d) (i : I) :
    d[i] = Fin.foldl nnz (fun acc k =>
        if toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s nnz k.1 hs.ge
            (fit_of_scatterAddKernel_eq_some s hs vals hb hd).2.2.2.2 k.2)) = (toFin i).1 then
          acc + vals[k] else acc) 0 := by
  have hfit := fit_of_scatterAddKernel_eq_some s hs vals hb hd
  have hn := hfit.2.2.2.2
  unfold scatterAddKernel at hd
  simp only [hfit, ↓reduceDIte] at hd
  · obtain rfl := Option.some.inj hd
    let step : (k : USize) → k.toNat < nnz → { o : Ks // ArrayType.size o = nI * nX } →
        { o : Ks // ArrayType.size o = nI * nX } := fun k hk st =>
      have hks : k.toNat < size s := hs ▸ hk
      have h1 : k.toNat * nX + nX ≤ ArrayType.size vals.data := by
        rw [vals.size_data]; exact Nat.mul_add_le_mul_of_lt _ hk
      have h2 : toNat (uget s k hks) * nX + nX ≤ ArrayType.size st.1 := by
        rw [st.2]; exact Nat.mul_add_le_mul_of_lt _ (hb k hks)
      ⟨HasFlatRepr.set st.1 (toNat (uget s k hks) * nX)
          (HasFlatRepr.get (X := X) st.1 (toNat (uget s k hks) * nX) h2 + HasFlatRepr.get (X := X) vals.data (k.toNat * nX) h1) h2,
        by rw [HasFlatRepr.size_set]; exact st.2⟩
    let obs : Fin nI → { o : Ks // ArrayType.size o = nI * nX } → X := fun q st =>
      HasFlatRepr.get (X := X) st.1 (q.1 * nX) (by rw [st.2]; exact Nat.mul_add_le_mul_of_lt _ q.2)
    let idx : Fin nnz → Fin nI := fun k =>
      ⟨toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s nnz k.1 hs.ge hn k.2)), hb _ _⟩
    have key := scatter_obs_eq_foldl (σ := { o : Ks // ArrayType.size o = nI * nX }) (α := X) hn
      (fun k st => scatterAddLoop (X := X) s vals.data hs vals.size_data hb hn k st.1 st.2)
      step obs idx (fun k acc => acc + vals[k])
      (by
        intro k st
        rw [scatterAddLoop.eq_1]
        by_cases hk : k.toNat < nnz
        · have hk' : k < nnz.toUSize := by
            rw [USize.lt_iff_toNat_lt, USize.toNat_toUSize_of_lt nnz hn]; exact hk
          simp only [hk, hk', ↓reduceDIte]
          rfl
        · have hk' : ¬ k < nnz.toUSize := by
            rw [USize.lt_iff_toNat_lt, USize.toNat_toUSize_of_lt nnz hn]; exact hk
          simp only [hk, hk', ↓reduceDIte])
      (by
        intro k hk st q
        obtain ⟨qv, hqv⟩ := q
        have hks : k.toNat < size s := hs ▸ hk
        have hidx : (idx ⟨k.toNat, hk⟩).1 = toNat (uget s k hks) :=
          congrArg toNat (uget_congr s (USize.ofNat_toNat (x := k)) _ hks)
        have hv : vals[(⟨k.toNat, hk⟩ : Fin nnz)] =
            HasFlatRepr.get (X := X) vals.data (k.toNat * nX)
              (by rw [vals.size_data]; exact Nat.mul_add_le_mul_of_lt _ hk) := rfl
        simp only [obs, step]
        by_cases hq : toNat (uget s k hks) = qv
        · subst hq
          rw [ite_eq_left (Fin.ext hidx), hv, HasFlatRepr.get_set_eq]
        · rw [ite_eq_right (fun h => hq (hidx.symm.trans (congrArg Fin.val h)))]
          have hd := Nat.mul_add_le_or_mul_add_le_of_ne nX hq
          rw [HasFlatRepr.get_set_ne _ _ _ _ _ hd.symm _])
      ⟨(Tensor.replicate (X := X) (I := I) (0 : X)).data,
        (Tensor.replicate (X := X) (I := I) (0 : X)).size_data⟩ (toFin i)
    have h0 : obs (toFin i) ⟨(Tensor.replicate (X := X) (I := I) (0 : X)).data,
        (Tensor.replicate (X := X) (I := I) (0 : X)).size_data⟩ = 0 :=
      HasFlatRepr.get_replicate_eq nI 0 _ (toFin i).2
    refine (rfl : _ = obs (toFin i) ⟨_, _⟩).trans (key.trans ?_)
    rw [h0]
    congr 1
    funext acc k
    simp only [idx, Fin.ext_iff]

end Kernel

section Dispatch

variable {Ks : Type} {K : Type} [ArrayType Ks K] {nnz : Nat}
  {X : Type u} {I : Type v} {nX nI : Nat} [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [Zero X] [Add X]

/-- The meaning of `CooTensor.toDense`: at `i` the entries `k` with `indices[k] = (toFin i).1` are added in stored
order, from `0`, with the accumulator on the left. The cold branch of the size rule and the fallback of the
kernel. -/
@[noinline] def toDenseFormula (indices : IndexArray nnz) (values : Tensor X (Fin nnz)) : Tensor X I :=
  Tensor.ofFn fun i => condFold indices values (toFin i).1 0

variable {ι : Type} [IndexInteger ι]

/-- The scatter-add kernel on the store `s` of `indices`, as a tensor; the formula where the kernel gives
`none`. -/
@[specialize] def toDenseArray (indices : IndexArray nnz) (hb : indices.Bounded nI)
    (values : Tensor X (Fin nnz)) (s : Store ι) (hs : size s = nnz)
    (hlx : Quot.mk _ (wrap s hs) = indices) : Tensor X I :=
  match scatterAddKernel (I := I) s hs values (toNat_uget_lt_of_entry_lt hlx hb) with
  | some d => d
  | none => toDenseFormula indices values

/-- On the store of `indices`, `toDenseArray` is the formula. -/
theorem toDenseArray_eq (indices : IndexArray nnz) (hb : indices.Bounded nI)
    (values : Tensor X (Fin nnz)) (s : Store ι) (hs : size s = nnz)
    (hlx : Quot.mk _ (wrap s hs) = indices) :
    toDenseArray (I := I) indices hb values s hs hlx = toDenseFormula indices values := by
  unfold toDenseArray
  split
  · rename_i d hd
    have hn := (fit_of_scatterAddKernel_eq_some s hs values _ hd).2.2.2.2
    apply Tensor.ext
    intro i
    rw [getElem_scatterAddKernel s hs values _ hd i, toDenseFormula, Tensor.getElem_ofFn, condFold]
    congr 1
    funext acc k
    rw [(entry_eq_toNat_uget hlx hn k).symm]
    rfl
  · rfl

/-- The dense tensor of the entries `values` at the positions `indices`, added in stored order: the size rule and
one match on the storage of `indices`, whose branch runs `toDenseArray`. The function passed to `withStorage` is
one call. `CooTensor.toDense` is this definition. -/
@[inline] def toDense (indices : IndexArray nnz) (hb : indices.Bounded nI) (values : Tensor X (Fin nnz)) :
    Tensor X I :=
  withStorage indices (fun _ => toDenseFormula indices values)
    (fun s hs _ hlx => toDenseArray indices hb values s hs hlx)
    (fun s hs _ hlx => toDenseArray_eq indices hb values s hs hlx)

/-- `toDense` is its formula. -/
theorem toDense_eq (indices : IndexArray nnz) (hb : indices.Bounded nI) (values : Tensor X (Fin nnz)) :
    toDense (I := I) indices hb values = toDenseFormula indices values :=
  withStorage_eq _ _ _ _

/-- The entry at `i` is the fold of the entries at that position, in stored order. -/
theorem getElem_toDense (indices : IndexArray nnz) (hb : indices.Bounded nI) (values : Tensor X (Fin nnz))
    (i : I) :
    (toDense (I := I) indices hb values)[i] = condFold indices values (toFin i).1 0 := by
  rw [toDense_eq, toDenseFormula]
  exact Tensor.getElem_ofFn _ _

end Dispatch

end CooTensor.Internal

end NumLean
