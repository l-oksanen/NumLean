/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.ScatterAdd.Kernels
public import NumLean.Tensor.BasicLemmas
public import NumLean.Loop.Internal.RcoNative

/-!
# What `Tensor.Internal.scatterAddKernel` computes

The law of the scatter-add kernel is the sequential one, with no distinctness and no law of `X`: entry `i` of a
result is the fold, in table order, of `acc + src[k]` over the entries `k` at the position `i`, started at `dst[i]`
(`getElem_scatterAddKernel`). It is the scatter lemma `scatter_obs_eq_foldl` (`Loop/Internal/RcoNative.lean`) applied
once to the unfolding of `blocksLoop`, at the level of whole `X`s: each step changes the one entry `s[k]`
(`ArrayType.Internal.get_addElem`). `CooTensor.Internal.getElem_scatterAddKernel` is this law at `dst = replicate 0`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open IndexInteger

universe u u' v'

variable {X : Type u} {Ks : Type u'} {K : Type v'} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Add X] {ι : Type} [IndexInteger ι] {m n : Nat}

/-- A result of `scatterAddKernel` has passed the size test: no size or product wraps. -/
theorem fit_of_scatterAddKernel_eq_some (s : Store ι) (hs : size s = m) (dst : Tensor X (Fin n))
    (src : Tensor X (Fin m)) (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < n)
    {d : Tensor X (Fin n)} (hd : scatterAddKernel s hs dst src hb = some d) :
    ArrayType.ScatterFit m nX (n * nX) := by
  unfold scatterAddKernel at hd
  split at hd
  · assumption
  · cases hd

/-- **The law of `scatterAddKernel`.** Entry `i` of a result is `dst[i]` with the entries `src[k]` whose position
`s[k]` is `i` added, in table order, with the accumulator on the left: the sequential law, for every `X`. -/
theorem getElem_scatterAddKernel (s : Store ι) (hs : size s = m) (dst : Tensor X (Fin n))
    (src : Tensor X (Fin m)) (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < n)
    {d : Tensor X (Fin n)} (hd : scatterAddKernel s hs dst src hb = some d) (i : Fin n) :
    d[i] = Fin.foldl m (fun acc k =>
        if toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s m k.1 hs.ge
            (fit_of_scatterAddKernel_eq_some s hs dst src hb hd).2.2.2 k.2)) = i.1 then
          acc + src[k] else acc) dst[i] := by
  have hfit := fit_of_scatterAddKernel_eq_some s hs dst src hb hd
  have hn := hfit.2.2.2
  unfold scatterAddKernel at hd
  simp only [hfit, ↓reduceDIte] at hd
  · obtain rfl := Option.some.inj hd
    have hww : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hfit.1
    have hmul1 : ∀ k : USize, k.toNat < m → (k * nX.toUSize).toNat = k.toNat * nX := by
      intro k hk
      have : k.toNat * nX < USize.size := by
        have := Nat.mul_le_mul_right nX (Nat.le_of_lt hk); have := hfit.2.2.1; omega
      rw [USize.toNat_mul_of_lt _ _ (by rw [hww]; exact this), hww]
    have hmul2 : ∀ (k : USize) (hks : k.toNat < size s),
        (IndexInteger.toUSize (uget s k hks) * nX.toUSize).toNat = toNat (uget s k hks) * nX := by
      intro k hks
      have := Nat.mul_add_le_mul_of_lt nX (hb k hks)
      have := hfit.2.1
      rw [IndexInteger.toUSize_eq]
      exact USize.toNat_toUSize_mul_toUSize _ _ (by omega)
    let σ := { o : Ks // ArrayType.size o = n * nX }
    let step : (k : USize) → k.toNat < m → σ → σ := fun k hk st =>
      ArrayType.Internal.addElem (X := X) src.data (k * nX.toUSize)
        (IndexInteger.toUSize (uget s k (hs ▸ hk)) * nX.toUSize) nX.toUSize hww (n * nX)
        (by rw [hmul1 k hk, hww, src.size_data]; exact Nat.mul_add_le_mul_of_lt _ hk)
        (by rw [src.size_data]; have := hfit.2.2.1; omega)
        (by rw [hmul2 k (hs ▸ hk), hww]; exact Nat.mul_add_le_mul_of_lt _ (hb k (hs ▸ hk)))
        hfit.2.1 st.1 st.2
    let obs : Fin n → σ → X := fun q st =>
      HasFlatRepr.get (X := X) st.1 (q.1 * nX) (by rw [st.2]; exact Nat.mul_add_le_mul_of_lt _ q.2)
    let idx : Fin m → Fin n := fun k =>
      ⟨toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s m k.1 hs.ge hn k.2)), hb _ _⟩
    have key := scatter_obs_eq_foldl (σ := σ) (α := X) hn
      (fun k st => ArrayType.Internal.blocksLoop s src.data nX m (n * nX) hs src.size_data
        (fun k hk => by have := hb k hk; exact Nat.mul_add_le_mul_of_lt _ this) hfit.1 hfit.2.1
        hfit.2.2.1 hfit.2.2.2 (ArrayType.Internal.addElem (X := X)) k st.1 st.2)
      step obs idx (fun k acc => acc + src[k])
      (by
        intro k st
        rw [ArrayType.Internal.blocksLoop]
        by_cases hk : k.toNat < m
        · have hk' : k < m.toUSize := by
            rw [USize.lt_iff_toNat_lt, USize.toNat_toUSize_of_lt m hn]; exact hk
          simp only [hk, hk', ↓reduceDIte]
          rfl
        · have hk' : ¬ k < m.toUSize := by
            rw [USize.lt_iff_toNat_lt, USize.toNat_toUSize_of_lt m hn]; exact hk
          simp only [hk, hk', ↓reduceDIte]
          rfl)
      (by
        intro k hk st q
        obtain ⟨qv, hqv⟩ := q
        have hks : k.toNat < size s := hs ▸ hk
        have hidx : (idx ⟨k.toNat, hk⟩).1 = toNat (uget s k hks) :=
          congrArg toNat (uget_congr s (USize.ofNat_toNat (x := k)) _ hks)
        have hv : src[(⟨k.toNat, hk⟩ : Fin m)] =
            HasFlatRepr.get (X := X) src.data (k.toNat * nX)
              (by rw [src.size_data]; exact Nat.mul_add_le_mul_of_lt _ hk) := rfl
        simp only [obs, step]
        rw [ArrayType.Internal.get_addElem _ _ _ _ _ _ _ _ _ _ _ _ (toNat (uget s k hks)) qv (hmul2 k hks)
          (Nat.mul_add_le_mul_of_lt _ hqv)]
        by_cases hq : toNat (uget s k hks) = qv
        · subst hq
          rw [ite_eq_left (Fin.ext hidx), ite_eq_left rfl, hv]
          congr 2
          exact hmul1 k hk
        · rw [ite_eq_right (fun h => hq (hidx.symm.trans (congrArg Fin.val h))), ite_eq_right hq])
      ⟨dst.data, dst.size_data⟩ i
    refine (rfl : _ = obs i ⟨_, _⟩).trans (key.trans ?_)
    congr 1
    funext acc k
    simp only [idx, Fin.ext_iff]


end Tensor.Internal

end NumLean
