module

public import NumLean.Mathlib.Data.UInt
public import NumLean.Sparse.Internal.IndexArray.IndexIntegerLemmas
public import NumLean.Sparse.Internal.SparseVector.Kernels
public import NumLean.Sparse.Internal.Compressed.SegmentLoop

/-!
# The scatter kernels: the component laws of the block operations and the scatter loop

A scatter kernel walks the entries `k < n` of an index table with a `USize` counter and changes the slot
`idx k` of its state at each entry (a block copy, an addition). The scatter lemma, which says that such a
loop is a conditional fold of the updates, is `scatter_obs_eq_foldl` of `NumLean/Loop/Internal/RcoNative.lean`
(with the folds of the writes `foldl_write_of_eq`, `foldl_update_of_eq` and their `forall_ne` forms): it is
the specification of every scatter kernel, so it lives with the loops. The component-level scatter of
blocks (`SparseVector.toDense`), the scatter-add of `SparseVector.axpy` and the scatter-add of
`CooTensor.toDense` are its instances.

The instances, on the store, the flat data and `Nat` positions:

* `get_copyBlock`, `get_axpyBlock`: the component laws of the block operations. Component `dst + c`
  (`c < w`) becomes `vals[src + c]`, resp. `a * vals[src + c] + out[dst + c]`; the others are unchanged.
  Both are instances of `get_blockLoop`, the law of any loop over a block that writes
  `f vals[src + j] out[dst + j]` at `dst + j`, which the products with a dense matrix share.
* `get_scatterLoop`: the scatter lemma for `scatterLoop` with a block operation that has such a law.
  Component `p * nX + c` of the result is the fold of the updates over the entries `k` with
  `indices[k] = p`. The offsets `k * nX` and `indices[k] * nX` are exact by the size test.
* `getElem_scatterKernel`, `getElem_scatterKernel_eq_zero`: the read of `scatterKernel`, which
  `SparseVector.toDense` and `CscMatrix.toDense` share. With pairwise distinct positions, the entry
  at a stored position is the stored value; the entry at any other position is `0`.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

section Blocks

open IndexArray.Internal

universe u v

variable {Ks : Type u} {K : Type v} [ArrayType Ks K]

/-- **The law of a block-update loop.** A loop over the components `j < w` of a block, given by its
unfolding equation `hloop`, whose step writes `f vals[src + j] out[dst + j]` at `dst + j`, run from `0`:
component `dst + c` (`c < w`) of the result is `f vals[src + c] out[dst + c]`, and every other component
is that of `out`. It is the range loop (`rangeLoop_eq_foldl`) of steps that change one slot each
(`obs_foldl_eq_foldl`), and each slot `dst + c` is hit once. `copyBlock`, `axpyBlock` and the block
operation of the products with a dense matrix (`addScaledBlock`) are instances. -/
theorem get_blockLoop (f : K → K → K) (vals : Ks) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size)
    (loop : USize → { o : Ks // ArrayType.size o = m } → { o : Ks // ArrayType.size o = m })
    (hloop : ∀ (j : USize) (s : { o : Ks // ArrayType.size o = m }), loop j s =
      if hj : j < w then
        loop (j + 1) ⟨ArrayType.uset s.1 (dst + j)
            (f (ArrayType.uget vals (src + j) (USize.toNat_add_lt_of_lt src w j hsrc hv hj))
              (ArrayType.uget s.1 (dst + j) (by rw [s.2]; exact USize.toNat_add_lt_of_lt dst w j hdst hm hj)))
            (by rw [s.2]; exact USize.toNat_add_lt_of_lt dst w j hdst hm hj),
          by rw [ArrayType.size_uset]; exact s.2⟩
      else s)
    (out : Ks) (hout : ArrayType.size out = m) (i : Nat) (hi : i < m) :
    ArrayType.get (loop 0 ⟨out, hout⟩).1 i (by rw [(loop 0 ⟨out, hout⟩).2]; exact hi) =
      if h : dst.toNat ≤ i ∧ i < dst.toNat + w.toNat then
        f (ArrayType.get vals (src.toNat + (i - dst.toNat)) (by omega)) (ArrayType.get out i (by omega))
      else ArrayType.get out i (by omega) := by
  let σ := { o : Ks // ArrayType.size o = m }
  let step : (j : USize) → j < w → σ → σ := fun j hj s =>
    ⟨ArrayType.uset s.1 (dst + j)
        (f (ArrayType.uget vals (src + j) (USize.toNat_add_lt_of_lt src w j hsrc hv hj))
          (ArrayType.uget s.1 (dst + j) (by rw [s.2]; exact USize.toNat_add_lt_of_lt dst w j hdst hm hj)))
        (by rw [s.2]; exact USize.toNat_add_lt_of_lt dst w j hdst hm hj),
      by rw [ArrayType.size_uset]; exact s.2⟩
  let obs : σ → K := fun s => ArrayType.get s.1 i (by rw [s.2]; exact hi)
  have hn : w.toNat - (0 : USize).toNat = w.toNat := by simp
  have hstep : ∀ (t : Fin w.toNat) (s : σ),
      obs (step ((0 : USize).toNat + t.1).toUSize (toUSize_add_lt 0 w hn t.2) s) =
        if dst.toNat + t.1 = i then
          f (ArrayType.get vals (src.toNat + t.1) (by have := t.2; omega)) (obs s)
        else obs s := by
    intro t s
    have hJ : ((0 : USize).toNat + t.1).toUSize.toNat = t.1 := by
      have := w.toNat_lt_size
      simp only [USize.toNat_zero, Nat.zero_add]
      exact USize.toNat_toUSize_of_lt _ (by have := t.2; omega)
    have e1 : (src + ((0 : USize).toNat + t.1).toUSize).toNat = src.toNat + t.1 := by
      rw [USize.toNat_add_of_lt_size (by rw [hJ]; have := t.2; omega), hJ]
    have e2 : (dst + ((0 : USize).toNat + t.1).toUSize).toNat = dst.toNat + t.1 := by
      rw [USize.toNat_add_of_lt_size (by rw [hJ]; have := t.2; omega), hJ]
    simp only [obs, step, ArrayType.uset_eq, ArrayType.uget_eq]
    rw [ArrayType.get_set]
    by_cases hc : dst.toNat + t.1 = i
    · rw [ite_eq_left (by omega), ite_eq_left hc]
      congr 1
      · exact ArrayType.get_congr _ e1 _ _
      · exact ArrayType.get_congr _ (by omega) _ _
    · rw [ite_eq_right (by omega), ite_eq_right hc]
  change obs (loop 0 ⟨out, hout⟩) = _
  rw [rangeLoop_eq_foldl w loop step hloop 0 hn ⟨out, hout⟩,
    obs_foldl_eq_foldl _ obs (fun t : Fin w.toNat => dst.toNat + t.1)
      (fun t acc => f (ArrayType.get vals (src.toNat + t.1) (by have := t.2; omega)) acc) i hstep]
  split
  · rename_i h
    rw [foldl_update_of_eq _ _ i _ ⟨i - dst.toNat, by omega⟩
      (fun a b e => Fin.ext (Nat.add_left_cancel e)) (by simp only; omega)]
  · rename_i h
    rw [foldl_update_of_forall_ne _ _ i _ (fun k hk => h ⟨by omega, by have := k.2; omega⟩)]

/-- **The component law of `copyBlock`.** Component `dst + c` (`c < w`) of the result is component
`src + c` of `vals`; every other component is that of `out`. -/
theorem get_copyBlock (vals : Ks) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (out : Ks)
    (hout : ArrayType.size out = m) (i : Nat) (hi : i < m) :
    ArrayType.get (copyBlock vals src dst w m hsrc hv hdst hm out hout).1 i
        (by rw [(copyBlock vals src dst w m hsrc hv hdst hm out hout).2]; exact hi) =
      if h : dst.toNat ≤ i ∧ i < dst.toNat + w.toNat then
        ArrayType.get vals (src.toNat + (i - dst.toNat)) (by omega)
      else ArrayType.get out i (by omega) :=
  get_blockLoop (fun v _ => v) vals src dst w m hsrc hv hdst hm
    (fun j s => copyBlock.loop vals src dst w m hsrc hv hdst hm j s.1 s.2)
    (fun j s => by rw [copyBlock.loop]) out hout i hi

/-- **The component law of `axpyBlock`.** Component `dst + c` (`c < w`) of the result is
`a * vals[src + c] + out[dst + c]`; every other component is that of `out`. -/
theorem get_axpyBlock [Mul K] [Add K] (a : K) (vals : Ks) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (out : Ks)
    (hout : ArrayType.size out = m) (i : Nat) (hi : i < m) :
    ArrayType.get (axpyBlock a vals src dst w m hsrc hv hdst hm out hout).1 i
        (by rw [(axpyBlock a vals src dst w m hsrc hv hdst hm out hout).2]; exact hi) =
      if h : dst.toNat ≤ i ∧ i < dst.toNat + w.toNat then
        a * ArrayType.get vals (src.toNat + (i - dst.toNat)) (by omega) +
          ArrayType.get out i (by omega)
      else ArrayType.get out i (by omega) :=
  get_blockLoop (fun v o => a * v + o) vals src dst w m hsrc hv hdst hm
    (fun j s => axpyBlock.loop a vals src dst w m hsrc hv hdst hm j s.1 s.2)
    (fun j s => by rw [axpyBlock.loop]) out hout i hi

end Blocks

section Loop

open IndexInteger IndexArray.Internal

universe u v

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {ι : Type} [IndexInteger ι]

/-- The source offset `k * nX` of the entry `k` is exact. -/
private theorem toNat_src (nX nnz : Nat) (hnX : nX < USize.size) (hN : nnz * nX < USize.size)
    (k : USize) (hk : k.toNat < nnz) : (k * nX.toUSize).toNat = k.toNat * nX := by
  have hw : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hnX
  have : k.toNat * nX < USize.size := by
    have := Nat.mul_le_mul_right nX (Nat.le_of_lt hk); omega
  rw [USize.toNat_mul_of_lt _ _ (by rw [hw]; exact this), hw]

/-- The destination offset `indices[k] * nX` of the entry `k` is exact. -/
private theorem toNat_dst (nX nI : Nat) (hnX : nX < USize.size) (hnI : nI < USize.size)
    (hI : nI * nX < USize.size) (x : ι) (hx : toNat x < nI) :
    (toUSize x * nX.toUSize).toNat = toNat x * nX := by
  have hw : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hnX
  have e1 : (toUSize x).toNat = toNat x := toNat_toUSize _ (by omega)
  have : toNat x * nX < USize.size := by
    have := Nat.mul_le_mul_right nX (Nat.le_of_lt hx); omega
  rw [USize.toNat_mul_of_lt _ _ (by rw [e1, hw]; exact this), e1, hw]

/-- The component `p * nX + c` lies in the block of the position `q` exactly when `q = p`. -/
theorem mem_block_iff (nX p q c : Nat) (hc : c < nX) :
    (q * nX ≤ p * nX + c ∧ p * nX + c < q * nX + nX) ↔ q = p := by
  constructor
  · intro h
    by_contra hne
    rcases Nat.mul_add_le_or_mul_add_le_of_ne nX hne with h' | h' <;> omega
  · rintro rfl; omega

/-- **The law of `scatterLoop`.** If the block operation `blk` changes, at the entry `k`, the
component `dst + c` (`c < nX`) by `g k c` and leaves every other component alone (`hblk`), then
component `p * nX + c` of the result is the fold of the updates `g k c` over the entries `k` with
`indices[k] = p`, in order, started at the component of `out`. -/
theorem get_scatterLoop (s : Store ι) (vals : Ks) (nX nI nnz : Nat) (hs : size s = nnz)
    (hvals : ArrayType.size vals = nnz * nX)
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI)
    (hnX : nX < USize.size) (hnI : nI < USize.size) (hI : nI * nX < USize.size)
    (hN : nnz * nX < USize.size) (hn : nnz < USize.size) (blk : BlockOp Ks)
    (g : Fin nnz → Fin nX → K → K)
    (hblk : ∀ (k : Fin nnz) (src dst : USize), src.toNat = k.1 * nX →
      ∀ (hsrc : src.toNat + nX.toUSize.toNat ≤ ArrayType.size vals)
        (hv : ArrayType.size vals < USize.size) (hdst : dst.toNat + nX.toUSize.toNat ≤ nI * nX)
        (out : Ks) (hout : ArrayType.size out = nI * nX) (i : Nat) (hi : i < nI * nX),
      ArrayType.get (blk vals src dst nX.toUSize (nI * nX) hsrc hv hdst hI out hout).1 i
          (hi.trans_eq (blk vals src dst nX.toUSize (nI * nX) hsrc hv hdst hI out hout).2.symm) =
        if h : dst.toNat ≤ i ∧ i < dst.toNat + nX then
          g k ⟨i - dst.toNat, by omega⟩ (ArrayType.get out i (hi.trans_eq hout.symm))
        else ArrayType.get out i (hi.trans_eq hout.symm))
    (out : Ks) (hout : ArrayType.size out = nI * nX) (p : Nat) (hp : p < nI) (c : Nat)
    (hc : c < nX) :
    ArrayType.get (scatterLoop s vals nX nI nnz hs hvals hb hnX hnI hI hN hn blk 0 out hout).1
        (p * nX + c)
        ((Nat.mul_add_lt_mul_of_lt_of_lt_right hp hc).trans_eq
          (scatterLoop s vals nX nI nnz hs hvals hb hnX hnI hI hN hn blk 0 out hout).2.symm) =
      Fin.foldl nnz (fun acc k =>
          if toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s nnz k.1 hs.ge hn k.2)) = p then
            g k ⟨c, hc⟩ acc
          else acc)
        (ArrayType.get out (p * nX + c) ((Nat.mul_add_lt_mul_of_lt_of_lt_right hp hc).trans_eq hout.symm)) := by
  have hw : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hnX
  -- the loop on the state `{o // size o = nI * nX}`, one block operation per entry
  let step : (k : USize) → k.toNat < nnz → { o : Ks // ArrayType.size o = nI * nX } →
      { o : Ks // ArrayType.size o = nI * nX } := fun k hk st =>
    blk vals (k * nX.toUSize) (toUSize (uget s k (hs ▸ hk)) * nX.toUSize) nX.toUSize (nI * nX)
      (by rw [toNat_src nX nnz hnX hN k hk, hw, hvals]; exact Nat.mul_add_le_mul_of_lt _ hk)
      (by omega)
      (by
        rw [toNat_dst nX nI hnX hnI hI _ (hb k _), hw]
        exact Nat.mul_add_le_mul_of_lt _ (hb k _))
      hI st.1 st.2
  let obs : Fin nI → { o : Ks // ArrayType.size o = nI * nX } → K := fun q st =>
    ArrayType.get st.1 (q.1 * nX + c) ((Nat.mul_add_lt_mul_of_lt_of_lt_right q.2 hc).trans_eq st.2.symm)
  let idx : Fin nnz → Fin nI := fun k =>
    ⟨toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s nnz k.1 hs.ge hn k.2)), hb _ _⟩
  have key := scatter_obs_eq_foldl (σ := { o : Ks // ArrayType.size o = nI * nX }) (α := K) hn
    (fun k st => scatterLoop s vals nX nI nnz hs hvals hb hnX hnI hI hN hn blk k st.1 st.2)
    step obs idx (fun k acc => g k ⟨c, hc⟩ acc)
    (by
      intro k st
      rw [scatterLoop.eq_1]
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
      have hks : k.toNat < size s := hs ▸ hk
      have he := toNat_dst nX nI hnX hnI hI (uget s k hks) (hb k hks)
      have hidx : (idx ⟨k.toNat, hk⟩).1 = toNat (uget s k hks) :=
        congrArg toNat (uget_congr s (USize.ofNat_toNat (x := k)) _ hks)
      simp only [obs, step]
      rw [hblk ⟨k.toNat, hk⟩ _ _ (toNat_src nX nnz hnX hN k hk) _ _ _ _ _ _
        (Nat.mul_add_lt_mul_of_lt_of_lt_right q.2 hc)]
      by_cases hq : toNat (uget s k hks) = q.1
      · rw [dite_eq_left (by rw [he, hq]; omega), ite_eq_left (Fin.ext (hidx.trans hq))]
        congr 2
        simp only [he, hq, Nat.add_sub_cancel_left]
      · rw [dite_eq_right (by rw [he]; exact fun h => hq ((mem_block_iff nX q.1 _ c hc).1 h)),
          ite_eq_right (fun h => hq (hidx.symm.trans (congrArg Fin.val h)))])
    ⟨out, hout⟩ ⟨p, hp⟩
  refine key.trans ?_
  congr 1
  funext acc k
  simp only [idx, Fin.mk.injEq]

end Loop

section Kernel

open IndexInteger IndexArray.Internal
open IndexType (toFin)

universe u v

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {ι : Type} [IndexInteger ι] {nnz : Nat}
  {X : Type*} {I : Type*} {nX nI : Nat} [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [Zero X]

/-- A result of `scatterKernel` has passed the size test: no size or product wraps. -/
theorem fit_of_scatterKernel_eq_some (s : Store ι) (hs : size s = nnz) (vals : Tensor X (Fin nnz))
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) {d : Tensor X I}
    (hd : scatterKernel s hs vals hb = some d) : Fits nX nI nnz := by
  unfold scatterKernel at hd
  split at hd
  · assumption
  · cases hd

/-- Component `c` of the entry `i` of a result of `scatterKernel` is the fold of the writes of the
component `c` of the stored values whose position is `i`, started at the component of `0`. -/
private theorem getComp_scatterKernel (s : Store ι) (hs : size s = nnz)
    (vals : Tensor X (Fin nnz))
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) {d : Tensor X I}
    (hd : scatterKernel s hs vals hb = some d) (i : I) (c : Nat) (hc : c < nX) :
    HasFlatRepr.getComp (Ks := Ks) d[i] c hc =
      Fin.foldl nnz (fun acc k =>
          if toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s nnz k.1 hs.ge
              (fit_of_scatterKernel_eq_some s hs vals hb hd).2.2.2.2 k.2)) = (toFin i).1 then
            ArrayType.get vals.data (k.1 * nX + c) (vals.lt_size_data (Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 hc))
          else acc)
        (HasFlatRepr.getComp (Ks := Ks) (0 : X) c hc) := by
  have hfit := fit_of_scatterKernel_eq_some s hs vals hb hd
  have hw : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hfit.1
  unfold scatterKernel at hd
  split at hd
  · obtain rfl := Option.some.inj hd
    rw [Tensor.getComp_getElem_eq_get]
    refine (get_scatterLoop s vals.data nX nI nnz hs vals.size_data hb _ _ _ _ _ copyBlock
      (fun k c _ => ArrayType.get vals.data (k.1 * nX + c.1) (vals.lt_size_data (Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 c.2)))
      ?_ _ _ _ (toFin i).2 c hc).trans ?_
    · intro k src dst hsrcK hsrc hv hdst out hout j hj
      rw [get_copyBlock _ _ _ _ _ _ _ _ _ _ _ j hj]
      by_cases h : dst.toNat ≤ j ∧ j < dst.toNat + nX
      · rw [dite_eq_left (by rw [hw]; exact h), dite_eq_left h]
        exact ArrayType.get_congr _ (by rw [hsrcK]) _ _
      · rw [dite_eq_right (by rw [hw]; exact h), dite_eq_right h]
    · congr 1
      exact HasFlatRepr.array_get_replicate nI 0 _ c (toFin i).2 hc
  · cases hd

/-- **The read of `scatterKernel`.** When the positions of `s` are pairwise distinct, the entry `i` of
a result of `scatterKernel` is the stored value of the entry `k` whose position is `i`. -/
theorem getElem_scatterKernel (s : Store ι) (hs : size s = nnz) (vals : Tensor X (Fin nnz))
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) {d : Tensor X I}
    (hd : scatterKernel s hs vals hb = some d)
    (hdist : ∀ (k k' : USize) (hk : k.toNat < size s) (hk' : k'.toNat < size s),
      toNat (uget s k hk) = toNat (uget s k' hk') → k = k')
    (i : I) (k : USize) (hk : k.toNat < size s) (hki : toNat (uget s k hk) = (toFin i).1) :
    d[i] = vals[(⟨k.toNat, hs ▸ hk⟩ : Fin nnz)] := by
  have hn := (fit_of_scatterKernel_eq_some s hs vals hb hd).2.2.2.2
  apply HasFlatRepr.ext (Ks := Ks)
  intro c hc
  rw [getComp_scatterKernel s hs vals hb hd i c hc, Tensor.getComp_getElem_eq_get]
  refine (foldl_write_of_eq _ (fun k : Fin nnz => ArrayType.get vals.data (k.1 * nX + c)
    (vals.lt_size_data (Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 hc))) _ _ ⟨k.toNat, hs ▸ hk⟩ ?_ ?_).trans rfl
  · intro a b hab
    have hab' := hdist _ _ _ _ hab
    exact Fin.ext (by
      rw [← USize.toNat_toUSize_of_lt a.1 (Nat.lt_trans a.2 hn),
        ← USize.toNat_toUSize_of_lt b.1 (Nat.lt_trans b.2 hn), hab'])
  · exact (congrArg toNat (uget_congr s (USize.ofNat_toNat (x := k)) _ hk)).trans hki

/-- **The read of `scatterKernel` off the positions.** The entry `i` of a result of `scatterKernel`
is `0` when no position of `s` is `i`. -/
theorem getElem_scatterKernel_eq_zero (s : Store ι) (hs : size s = nnz)
    (vals : Tensor X (Fin nnz))
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) {d : Tensor X I}
    (hd : scatterKernel s hs vals hb = some d) (i : I)
    (hi : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) ≠ (toFin i).1) :
    d[i] = 0 := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro c hc
  rw [getComp_scatterKernel s hs vals hb hd i c hc]
  exact foldl_write_of_forall_ne _ _ _ _ fun k => hi _ _

omit [Zero X] in
/-- **The law of `scatterAddKernel`.** Component `p * nX + c` of the result is the fold, in table order, of
`a * vals[k * nX + c] + acc` over the entries `k` whose position is `p`, started at the component of `y`:
`scatterAddKernel` adds componentwise with `K`'s `*` and `+`, and the accumulator on the right of the sum. -/
theorem get_scatterAddKernel [Mul K] [Add K] (a : K) (s : Store ι) (hs : size s = nnz)
    (vals : Tensor X (Fin nnz))
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) (hfit : Fits nX nI nnz)
    (y : Tensor X I) (p : Nat) (hp : p < nI) (c : Nat) (hc : c < nX) :
    ArrayType.get (scatterAddKernel a s hs vals hb hfit y).data (p * nX + c)
        ((scatterAddKernel a s hs vals hb hfit y).lt_size_data (Nat.mul_add_lt_mul_of_lt_of_lt_right hp hc)) =
      Fin.foldl nnz (fun acc k =>
          if toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s nnz k.1 hs.ge hfit.2.2.2.2 k.2)) = p then
            a * ArrayType.get vals.data (k.1 * nX + c) (vals.lt_size_data (Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 hc)) + acc
          else acc)
        (ArrayType.get y.data (p * nX + c) (y.lt_size_data (Nat.mul_add_lt_mul_of_lt_of_lt_right hp hc))) := by
  have hw : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hfit.1
  refine (get_scatterLoop s vals.data nX nI nnz hs vals.size_data hb _ _ _ _ _ (axpyBlock a)
    (fun k c acc => a * ArrayType.get vals.data (k.1 * nX + c.1) (vals.lt_size_data (Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 c.2)) + acc)
    ?_ _ _ p hp c hc).trans ?_
  · intro k src dst hsrcK hsrc hv hdst out hout j hj
    rw [get_axpyBlock _ _ _ _ _ _ _ _ _ _ _ _ j hj]
    by_cases h : dst.toNat ≤ j ∧ j < dst.toNat + nX
    · rw [dite_eq_left (by rw [hw]; exact h), dite_eq_left h]
      congr 2
      exact ArrayType.get_congr _ (by rw [hsrcK]) _ _
    · rw [dite_eq_right (by rw [hw]; exact h), dite_eq_right h]
  · rfl

end Kernel

end SparseVector.Internal
