module

public import NumLean.Sparse.Internal.CooTensor.Kernels
public import NumLean.Sparse.Internal.CooTensor.ToDense
public import NumLean.Sparse.Internal.SparseVector.ScatterSpec
public import NumLean.Storage.Internal.IndexArray.WithStorage

/-!
# `CooTensor.Internal.toDense`: the law of the scatter-add kernel and its dispatch

`scatterAddKernel` (`Internal/CooTensor/Kernels.lean`) adds the stored values into `Tensor.replicate 0`, one
whole `X` at a time (`HasFlatRepr.uget` and `uset` at the offset `indices[k] * nX`, in `ArrayType.Internal.blocksLoop`), through a table that may repeat
a position. Its law is the sequential one, with no distinctness and no law of `X`: the entry `i` of the result
is the fold, in table order, of `acc + vals[k]` over the entries `k` at the position `i`, from `0`
(`getElem_scatterAddKernel`). It is the scatter lemma of `Internal/SparseVector/ScatterSpec.lean`
(`scatter_obs_eq_foldl`) applied once to the unfolding of `blocksLoop`, at the level of whole `X`s: the state is the output array, the
observation of a position `p` is the `X` at the offset `p * nX`, and the step `set` changes the observation of
the position it writes and, on disjoint blocks, no other.

`toDense` is then the template of `Storage/Internal/IndexArray/WithStorage.lean`: `toDenseFormula` (the fold of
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

omit [HasDefaultFlatRepr X Ks] [Zero X] in
/-- **The law of `addElem`.** Read as an `X` at the block `q * nX`, the result is `out[q] + vals[src]` if the
destination offset is that block (`dst = p * nX`, `p = q`) and `out[q]` otherwise: `X`'s own `+`, the
accumulator on the left. -/
theorem get_addElem (vals : Ks) (src dst w : USize) (hw : w.toNat = nX) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (out : Ks) (hout : ArrayType.size out = m)
    (p q : Nat) (hp : dst.toNat = p * nX) (hq : q * nX + nX ≤ m) :
    HasFlatRepr.get (X := X) (addElem (X := X) vals src dst w hw m hsrc hv hdst hm out hout).1 (q * nX)
        (by rw [(addElem (X := X) vals src dst w hw m hsrc hv hdst hm out hout).2]; exact hq) =
      if p = q then
        HasFlatRepr.get (X := X) out (q * nX) (by rw [hout]; exact hq) +
          HasFlatRepr.get (X := X) vals src.toNat (hw ▸ hsrc)
      else HasFlatRepr.get (X := X) out (q * nX) (by rw [hout]; exact hq) := by
  have h2 : dst.toNat + nX ≤ ArrayType.size out := by rw [hout]; exact hw ▸ hdst
  have hcongr : ∀ (a b : Ks) (hab : a = b) (o : Nat) (h1 : o + nX ≤ ArrayType.size a)
      (h2 : o + nX ≤ ArrayType.size b), HasFlatRepr.get (X := X) a o h1 = HasFlatRepr.get (X := X) b o h2 := by
    intro a b hab o h1 h2; exact HasFlatRepr.get_congr a b hab o o rfl h1 h2
  have hoff : ∀ (a : Ks) (o o' : Nat) (hoo : o = o') (h1 : o + nX ≤ ArrayType.size a)
      (h2 : o' + nX ≤ ArrayType.size a), HasFlatRepr.get (X := X) a o h1 = HasFlatRepr.get (X := X) a o' h2 := by
    intro a o o' hoo h1 h2; exact HasFlatRepr.get_congr a a rfl o o' hoo h1 h2
  have hset : (addElem (X := X) vals src dst w hw m hsrc hv hdst hm out hout).1 =
      HasFlatRepr.set out dst.toNat
        (HasFlatRepr.get (X := X) out dst.toNat h2 + HasFlatRepr.get (X := X) vals src.toNat (hw ▸ hsrc)) h2 := by
    simp only [addElem, HasFlatRepr.uset_eq, HasFlatRepr.uget_eq]
  rw [hcongr _ _ hset _ _ (HasFlatRepr.le_size_set_of_le _ _ _ _ h2 (by rw [hout]; exact hq))]
  by_cases hpq : p = q
  · subst hpq
    simp only [ite_true]
    rw [hoff _ _ dst.toNat (by omega) _ (HasFlatRepr.le_size_set _ _ _ h2), HasFlatRepr.get_set_eq]
    congr 1
    exact hoff _ _ _ (by omega) _ _
  · simp only [hpq, ite_false]
    rw [HasFlatRepr.get_set_ne _ _ _ _ h2 (by
      rcases Nat.mul_add_le_or_mul_add_le_of_ne nX hpq with h | h
      · right; omega
      · left; omega)]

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
    have hww : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hfit.1
    have hmul1 : ∀ k : USize, k.toNat < nnz → (k * nX.toUSize).toNat = k.toNat * nX := by
      intro k hk
      have : k.toNat * nX < USize.size := by
        have := Nat.mul_le_mul_right nX (Nat.le_of_lt hk); have := hfit.2.2.2.1; omega
      rw [USize.toNat_mul_of_lt _ _ (by rw [hww]; exact this), hww]
    have hmul2 : ∀ (k : USize) (hks : k.toNat < size s),
        (IndexInteger.toUSize (uget s k hks) * nX.toUSize).toNat = toNat (uget s k hks) * nX := by
      intro k hks
      have := Nat.mul_add_le_mul_of_lt nX (hb k hks)
      have := hfit.2.2.1
      rw [IndexInteger.toUSize_eq]
      exact USize.toNat_toUSize_mul_toUSize _ _ (by omega)
    let σ := { o : Ks // ArrayType.size o = nI * nX }
    let step : (k : USize) → k.toNat < nnz → σ → σ := fun k hk st =>
      addElem (X := X) vals.data (k * nX.toUSize)
        (IndexInteger.toUSize (uget s k (hs ▸ hk)) * nX.toUSize) nX.toUSize hww (nI * nX)
        (by rw [hmul1 k hk, hww, vals.size_data]; exact Nat.mul_add_le_mul_of_lt _ hk)
        (by rw [vals.size_data]; have := hfit.2.2.2.1; omega)
        (by rw [hmul2 k (hs ▸ hk), hww]; exact Nat.mul_add_le_mul_of_lt _ (hb k (hs ▸ hk)))
        hfit.2.2.1 st.1 st.2
    let obs : Fin nI → σ → X := fun q st =>
      HasFlatRepr.get (X := X) st.1 (q.1 * nX) (by rw [st.2]; exact Nat.mul_add_le_mul_of_lt _ q.2)
    let idx : Fin nnz → Fin nI := fun k =>
      ⟨toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s nnz k.1 hs.ge hn k.2)), hb _ _⟩
    have key := scatter_obs_eq_foldl (σ := σ) (α := X) hn
      (fun k st => ArrayType.Internal.blocksLoop s vals.data nX nnz (nI * nX) hs vals.size_data
        (fun k hk => by have := hb k hk; exact Nat.mul_add_le_mul_of_lt _ this) hfit.1 hfit.2.2.1
        hfit.2.2.2.1 hfit.2.2.2.2 (addElem (X := X)) k st.1 st.2)
      step obs idx (fun k acc => acc + vals[k])
      (by
        intro k st
        rw [ArrayType.Internal.blocksLoop]
        by_cases hk : k.toNat < nnz
        · have hk' : k < nnz.toUSize := by
            rw [USize.lt_iff_toNat_lt, USize.toNat_toUSize_of_lt nnz hn]; exact hk
          simp only [hk, hk', ↓reduceDIte]
          rfl
        · have hk' : ¬ k < nnz.toUSize := by
            rw [USize.lt_iff_toNat_lt, USize.toNat_toUSize_of_lt nnz hn]; exact hk
          simp only [hk, hk', ↓reduceDIte]
          rfl)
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
        rw [get_addElem _ _ _ _ _ _ _ _ _ _ _ _ (toNat (uget s k hks)) qv (hmul2 k hks)
          (Nat.mul_add_le_mul_of_lt _ hqv)]
        by_cases hq : toNat (uget s k hks) = qv
        · subst hq
          rw [ite_eq_left (Fin.ext hidx), ite_eq_left rfl, hv]
          congr 2
          exact hmul1 k hk
        · rw [ite_eq_right (fun h => hq (hidx.symm.trans (congrArg Fin.val h))), ite_eq_right hq])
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
    apply Tensor.Lemmas.ext
    intro i
    rw [getElem_scatterAddKernel s hs values _ hd i, toDenseFormula, Tensor.Lemmas.getElem_ofFn, condFold]
    congr 1
    funext acc k
    rw [(entry_eq_toNat_uget hlx hn k).symm]
    rfl
  · rfl

/-- The dense tensor of the entries `values` at the positions `indices`, added in stored order: the size rule and
one match on the storage of `indices`, whose branch runs `toDenseArray`. The function passed to `withStorage` is
one call. `CooTensor.toDenseImpl`, the run-time body of `CooTensor.toDense`, is this definition. -/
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
  exact Tensor.Lemmas.getElem_ofFn _ _

end Dispatch

end CooTensor.Internal

end NumLean
