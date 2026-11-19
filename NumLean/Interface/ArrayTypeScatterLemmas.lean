module

public import NumLean.Interface.ArrayTypeScatter
public import NumLean.Loop.Internal.RcoNative
public import NumLean.Loop.Range.RcoLoops
public import NumLean.Storage.IndexIntegerLemmas
public import NumLean.Storage.HasFlatReprLemmas

/-!
# The laws of `ArrayType.scatterBlocks` and `ArrayType.scatterAddBlocks`

What the scatter of blocks (`Interface/ArrayTypeScatter.lean`) computes, from the order of its loop. A position
`p * width + c` of the destination (`c < width`) is changed only by the blocks `k` that the table sends to the
block `p`, and the result is the `Fin.foldl`, over the table in order, of the conditional updates:

* `get_scatterBlocks`: the element is the last `src[k * width + c]` with `map[k] = p` (a write), started at
  `dst[p * width + c]`;
* `get_scatterAddBlocks`: the element is the fold of `a * src[k * width + c] + acc` over the entries `k` with
  `map[k] = p`, started at `dst[p * width + c]`: the accumulator on the right of the sum. Both hold with
  repeated positions in the table;
* `get_scatterBlocks_of_injective`, `get_scatterBlocks_of_forall_ne`: for a table without repeated positions,
  block `map[k]` of the result is block `k` of `src`, and a block that the table never hits keeps `dst`;
* `size_scatterBlocks`, `size_scatterAddBlocks`: the size of `dst` is kept;
* `get_pushBlock` (and `get_pushBlock_flat_lt`, `get_pushBlock_flat_size` at the width of a flat type): the law of
  `ArrayType.Internal.pushBlock`, which appends a block to its output where `writeBlock` writes into a fixed size.

They are the specification of every scatter kernel: the loop is the `Fin.foldl` of its steps
(`rangeLoop_eq_foldl`), the steps change one slot each, so the observation of a slot is the fold of the updates
(`Fin.obs_foldl_eq_foldl` in `Mathlib/Data/Fin/Foldl.lean`, `scatter_obs_eq_foldl` in `Loop/Internal/RcoNative.lean`). `ArrayType.get_blockLoop` is the law
of the loop over the components of one block, for any block operation `f vals[src + j] out[dst + j]`, and
`ArrayType.mem_block_iff` places a component in a block.
-/

@[expose] public section

namespace NumLean

universe u v

namespace ArrayType

variable {Ks : Type u} {K : Type v} [ArrayType Ks K]

/-- **The law of a block-update loop.** A loop over the components `j < w` of a block, given by its
unfolding equation `hloop`, whose step writes `f vals[src + j] out[dst + j]` at `dst + j`, run from `0`:
component `dst + c` (`c < w`) of the result is `f vals[src + c] out[dst + c]`, and every other component
is that of `out`. It is the range loop (`rangeLoop_eq_foldl`) of steps that change one slot each
(`Fin.obs_foldl_eq_foldl`), and each slot `dst + c` is hit once. `writeBlock`, `addBlock` and the block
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
    Fin.obs_foldl_eq_foldl _ obs (fun t : Fin w.toNat => dst.toNat + t.1)
      (fun t acc => f (ArrayType.get vals (src.toNat + t.1) (by have := t.2; omega)) acc) i hstep]
  split
  · rename_i h
    rw [Fin.foldl_update_of_eq _ _ i _ ⟨i - dst.toNat, by omega⟩
      (fun a b e => Fin.ext (Nat.add_left_cancel e)) (by simp only; omega)]
  · rename_i h
    rw [Fin.foldl_update_of_forall_ne _ _ i _ (fun k hk => h ⟨by omega, by have := k.2; omega⟩)]


/-- The component `p * w + c` lies in the block of the position `q` exactly when `q = p`. -/
theorem mem_block_iff (w p q c : Nat) (hc : c < w) :
    (q * w ≤ p * w + c ∧ p * w + c < q * w + w) ↔ q = p := by
  constructor
  · intro h
    by_contra hne
    rcases Nat.mul_add_le_or_mul_add_le_of_ne w hne with h' | h' <;> omega
  · rintro rfl; omega

namespace Internal

/-- **The component law of `writeBlock`.** Component `dst + c` (`c < w`) of the result is component
`src + c` of `vals`; every other component is that of `out`. -/
theorem get_writeBlock (vals : Ks) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (out : Ks)
    (hout : ArrayType.size out = m) (i : Nat) (hi : i < m) :
    ArrayType.get (writeBlock vals src dst w m hsrc hv hdst hm out hout).1 i
        (by rw [(writeBlock vals src dst w m hsrc hv hdst hm out hout).2]; exact hi) =
      if h : dst.toNat ≤ i ∧ i < dst.toNat + w.toNat then
        ArrayType.get vals (src.toNat + (i - dst.toNat)) (by omega)
      else ArrayType.get out i (by omega) :=
  get_blockLoop (fun v _ => v) vals src dst w m hsrc hv hdst hm
    (fun j s => writeBlockLoop vals src dst w m hsrc hv hdst hm j s.1 s.2)
    (fun j s => by rw [writeBlockLoop]) out hout i hi

/-- **The component law of `addBlock`.** Component `dst + c` (`c < w`) of the result is
`a * vals[src + c] + out[dst + c]`; every other component is that of `out`. -/
theorem get_addBlock [Mul K] [Add K] (a : K) (vals : Ks) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (out : Ks)
    (hout : ArrayType.size out = m) (i : Nat) (hi : i < m) :
    ArrayType.get (addBlock a vals src dst w m hsrc hv hdst hm out hout).1 i
        (by rw [(addBlock a vals src dst w m hsrc hv hdst hm out hout).2]; exact hi) =
      if h : dst.toNat ≤ i ∧ i < dst.toNat + w.toNat then
        a * ArrayType.get vals (src.toNat + (i - dst.toNat)) (by omega) +
          ArrayType.get out i (by omega)
      else ArrayType.get out i (by omega) :=
  get_blockLoop (fun v o => a * v + o) vals src dst w m hsrc hv hdst hm
    (fun j s => addBlockLoop a vals src dst w m hsrc hv hdst hm j s.1 s.2)
    (fun j s => by rw [addBlockLoop]) out hout i hi

variable {ι : Type} [IndexInteger ι]

open IndexInteger

/-- **The law of `blocksLoop`.** If the block operation `blk` changes, at the entry `k`, the component `dst + c`
(`c < width`) by `g k c` and leaves every other component alone (`hblk`), then component `p * width + c` of the
result is the fold of the updates `g k c` over the entries `k` with `map[k] = p`, in order, started at the
component of `out`. -/
theorem get_blocksLoop (s : Store ι) (vals : Ks) (width m d : Nat) (hs : IndexInteger.size s = m)
    (hvals : ArrayType.size vals = m * width)
    (hmap : ∀ (k : USize) (hk : k.toNat < IndexInteger.size s),
      IndexInteger.toNat (IndexInteger.uget s k hk) * width + width ≤ d)
    (hw : width < USize.size) (hd : d < USize.size) (hN : m * width < USize.size)
    (hn : m < USize.size)
    (blk : (vals : Ks) → (src dst w : USize) → w.toNat = width → (m : Nat) → src.toNat + w.toNat ≤ ArrayType.size vals →
      ArrayType.size vals < USize.size → dst.toNat + w.toNat ≤ m → m < USize.size → (out : Ks) →
      ArrayType.size out = m → { o : Ks // ArrayType.size o = m })
    (g : Fin m → Fin width → K → K)
    (hblk : ∀ (k : Fin m) (src dst : USize), src.toNat = k.1 * width →
      ∀ (hsrc : src.toNat + width.toUSize.toNat ≤ ArrayType.size vals)
        (hv : ArrayType.size vals < USize.size) (hdst : dst.toNat + width.toUSize.toNat ≤ d)
        (out : Ks) (hout : ArrayType.size out = d) (i : Nat) (hi : i < d),
      ArrayType.get (blk vals src dst width.toUSize (USize.toNat_toUSize_of_lt width hw) d hsrc hv hdst hd out hout).1 i
          (hi.trans_eq (blk vals src dst width.toUSize (USize.toNat_toUSize_of_lt width hw) d hsrc hv hdst hd out hout).2.symm) =
        if h : dst.toNat ≤ i ∧ i < dst.toNat + width then
          g k ⟨i - dst.toNat, by omega⟩ (ArrayType.get out i (hi.trans_eq hout.symm))
        else ArrayType.get out i (hi.trans_eq hout.symm))
    (out : Ks) (hout : ArrayType.size out = d) (p : Nat) (c : Nat) (hc : c < width)
    (hpc : p * width + c < d) :
    ArrayType.get (blocksLoop s vals width m d hs hvals hmap hw hd hN hn blk 0 out hout).1
        (p * width + c)
        (hpc.trans_eq (blocksLoop s vals width m d hs hvals hmap hw hd hN hn blk 0 out hout).2.symm) =
      Fin.foldl m (fun acc k =>
          if IndexInteger.toNat (IndexInteger.uget s k.1.toUSize
              (toNat_toUSize_lt_size s m k.1 hs.ge hn k.2)) = p then
            g k ⟨c, hc⟩ acc
          else acc)
        (ArrayType.get out (p * width + c) (hpc.trans_eq hout.symm)) := by
  have hww : width.toUSize.toNat = width := USize.toNat_toUSize_of_lt width hw
  have hmul1 : ∀ k : USize, k.toNat < m → (k * width.toUSize).toNat = k.toNat * width := by
    intro k hk
    have : k.toNat * width < USize.size := by
      have := Nat.mul_le_mul_right width (Nat.le_of_lt hk); omega
    rw [USize.toNat_mul_of_lt _ _ (by rw [hww]; exact this), hww]
  have hmul2 : ∀ (k : USize) (hks : k.toNat < IndexInteger.size s),
      (IndexInteger.toUSize (IndexInteger.uget s k hks) * width.toUSize).toNat =
        IndexInteger.toNat (IndexInteger.uget s k hks) * width := by
    intro k hks
    have := hmap k hks
    rw [IndexInteger.toUSize_eq]
    exact USize.toNat_toUSize_mul_toUSize _ _ (by omega)
  -- the loop on the state `{o // size o = d}`, one block operation per entry
  let step : (k : USize) → k.toNat < m → { o : Ks // ArrayType.size o = d } →
      { o : Ks // ArrayType.size o = d } := fun k hk st =>
    blk vals (k * width.toUSize)
      (IndexInteger.toUSize (IndexInteger.uget s k (hs ▸ hk)) * width.toUSize) width.toUSize hww d
      (by rw [hmul1 k hk, hww, hvals]; exact Nat.mul_add_le_mul_of_lt _ hk)
      (by omega)
      (by rw [hmul2 k (hs ▸ hk), hww]; exact hmap k (hs ▸ hk))
      hd st.1 st.2
  let obs : { q : Nat // q * width + c < d } → { o : Ks // ArrayType.size o = d } → K := fun q st =>
    ArrayType.get st.1 (q.1 * width + c) (q.2.trans_eq st.2.symm)
  let idx : Fin m → { q : Nat // q * width + c < d } := fun k =>
    ⟨IndexInteger.toNat (IndexInteger.uget s k.1.toUSize
        (toNat_toUSize_lt_size s m k.1 hs.ge hn k.2)), by
      have := hmap k.1.toUSize (toNat_toUSize_lt_size s m k.1 hs.ge hn k.2)
      omega⟩
  have key := scatter_obs_eq_foldl (σ := { o : Ks // ArrayType.size o = d }) (α := K) (P := { q : Nat // q * width + c < d }) hn
    (fun k st => blocksLoop s vals width m d hs hvals hmap hw hd hN hn blk k st.1 st.2)
    step obs idx (fun k acc => g k ⟨c, hc⟩ acc)
    (by
      intro k st
      rw [blocksLoop]
      by_cases hk : k.toNat < m
      · have hk' : k < m.toUSize := by
          rw [USize.lt_iff_toNat_lt, USize.toNat_toUSize_of_lt m hn]; exact hk
        simp only [hk, hk', ↓reduceDIte]
        rfl
      · have hk' : ¬ k < m.toUSize := by
          rw [USize.lt_iff_toNat_lt, USize.toNat_toUSize_of_lt m hn]; exact hk
        simp only [hk, hk', ↓reduceDIte])
    (by
      intro k hk st q
      have hks : k.toNat < IndexInteger.size s := hs ▸ hk
      have he := hmul2 k hks
      have hidx : (idx ⟨k.toNat, hk⟩).1 = IndexInteger.toNat (IndexInteger.uget s k hks) :=
        congrArg IndexInteger.toNat (uget_congr s (USize.ofNat_toNat (x := k)) _ hks)
      simp only [obs, step]
      rw [hblk ⟨k.toNat, hk⟩ _ _ (hmul1 k hk) _ _ _ _ _ _ q.2]
      by_cases hq : IndexInteger.toNat (IndexInteger.uget s k hks) = q.1
      · rw [dite_eq_left (by rw [he, hq]; omega), ite_eq_left (Subtype.ext (hidx.trans hq))]
        congr 2
        simp only [he, hq, Nat.add_sub_cancel_left]
      · rw [dite_eq_right (by rw [he]; exact fun h => hq ((mem_block_iff width q.1 _ c hc).1 h)),
          ite_eq_right (fun h => hq (hidx.symm.trans (congrArg Subtype.val h)))])
    ⟨out, hout⟩ ⟨p, hpc⟩
  refine key.trans ?_
  congr 1
  funext acc k
  simp only [idx, Subtype.mk.injEq]

end Internal

section Laws

variable {ι : Type} [IndexInteger ι] (src : Ks) (m width : Nat) (map : IndexInteger.Store ι)
  (hmap_size : IndexInteger.size map = m) (hsrc : ArrayType.size src = m * width) (dst : Ks)
  (hmap : ∀ (k : USize) (hk : k.toNat < IndexInteger.size map),
    IndexInteger.toNat (IndexInteger.uget map k hk) * width + width ≤ ArrayType.size dst)
  (hfit : ScatterFit m width (ArrayType.size dst))

/-- The scatter keeps the size of the destination. -/
theorem size_scatterBlocks :
    ArrayType.size (scatterBlocks src m width map hmap_size hsrc dst hmap hfit) = ArrayType.size dst :=
  (Internal.blocksLoop map src width m (ArrayType.size dst) hmap_size hsrc hmap hfit.1 hfit.2.1 hfit.2.2.1
    hfit.2.2.2 (fun vals src dst w _ => Internal.writeBlock vals src dst w) 0 dst rfl).2

/-- The scatter-add keeps the size of the destination. -/
theorem size_scatterAddBlocks [Mul K] [Add K] (a : K) :
    ArrayType.size (scatterAddBlocks a src m width map hmap_size hsrc dst hmap hfit) =
      ArrayType.size dst :=
  (Internal.blocksLoop map src width m (ArrayType.size dst) hmap_size hsrc hmap hfit.1 hfit.2.1 hfit.2.2.1
    hfit.2.2.2 (fun vals src dst w _ => Internal.addBlock a vals src dst w) 0 dst rfl).2

/-- **The law of `scatterBlocks`.** Element `p * width + c` (`c < width`) of the result is the fold, over the
table in order, of the writes of `src[k * width + c]` for the entries `k` with `map[k] = p`, started at the
element of `dst`: the last block written to the position `p` wins. It holds with repeated positions in the
table. -/
theorem get_scatterBlocks (p c : Nat) (hc : c < width) (hpc : p * width + c < ArrayType.size dst) :
    ArrayType.get (scatterBlocks src m width map hmap_size hsrc dst hmap hfit) (p * width + c)
        (hpc.trans_eq (size_scatterBlocks src m width map hmap_size hsrc dst hmap hfit).symm) =
      Fin.foldl m (fun acc k =>
          if IndexInteger.toNat (IndexInteger.uget map k.1.toUSize
              (IndexInteger.toNat_toUSize_lt_size map m k.1 hmap_size.ge hfit.2.2.2 k.2)) = p then
            ArrayType.get src (k.1 * width + c)
              (by rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 hc)
          else acc)
        (ArrayType.get dst (p * width + c) hpc) := by
  have hw : width.toUSize.toNat = width := USize.toNat_toUSize_of_lt width hfit.1
  refine (Internal.get_blocksLoop map src width m (ArrayType.size dst) hmap_size hsrc hmap hfit.1 hfit.2.1
    hfit.2.2.1 hfit.2.2.2 (fun vals src dst w _ => Internal.writeBlock vals src dst w)
    (fun k c' _ => ArrayType.get src (k.1 * width + c')
      (by rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 c'.2))
    ?_ dst rfl p c hc hpc).trans ?_
  · intro k src' dst' hsrcK hsrc' hv hdst out hout j hj
    rw [Internal.get_writeBlock _ _ _ _ _ _ _ _ _ _ _ j hj]
    by_cases h : dst'.toNat ≤ j ∧ j < dst'.toNat + width
    · rw [dite_eq_left (by rw [hw]; exact h), dite_eq_left h]
      exact ArrayType.get_congr _ (by rw [hsrcK]) _ _
    · rw [dite_eq_right (by rw [hw]; exact h), dite_eq_right h]
  · rfl

/-- **The law of `scatterAddBlocks`.** Element `p * width + c` (`c < width`) of the result is the fold, over the
table in order, of `a * src[k * width + c] + acc` for the entries `k` with `map[k] = p`, started at the
element of `dst`: the accumulator on the right of the sum. It holds with repeated positions in the table. -/
theorem get_scatterAddBlocks [Mul K] [Add K] (a : K) (p c : Nat) (hc : c < width)
    (hpc : p * width + c < ArrayType.size dst) :
    ArrayType.get (scatterAddBlocks a src m width map hmap_size hsrc dst hmap hfit) (p * width + c)
        (hpc.trans_eq (size_scatterAddBlocks src m width map hmap_size hsrc dst hmap hfit a).symm) =
      Fin.foldl m (fun acc k =>
          if IndexInteger.toNat (IndexInteger.uget map k.1.toUSize
              (IndexInteger.toNat_toUSize_lt_size map m k.1 hmap_size.ge hfit.2.2.2 k.2)) = p then
            a * ArrayType.get src (k.1 * width + c)
              (by rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 hc) + acc
          else acc)
        (ArrayType.get dst (p * width + c) hpc) := by
  have hw : width.toUSize.toNat = width := USize.toNat_toUSize_of_lt width hfit.1
  refine (Internal.get_blocksLoop map src width m (ArrayType.size dst) hmap_size hsrc hmap hfit.1 hfit.2.1
    hfit.2.2.1 hfit.2.2.2 (fun vals src dst w _ => Internal.addBlock a vals src dst w)
    (fun k c' acc => a * ArrayType.get src (k.1 * width + c')
      (by rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 c'.2) + acc)
    ?_ dst rfl p c hc hpc).trans ?_
  · intro k src' dst' hsrcK hsrc' hv hdst out hout j hj
    rw [Internal.get_addBlock _ _ _ _ _ _ _ _ _ _ _ _ j hj]
    by_cases h : dst'.toNat ≤ j ∧ j < dst'.toNat + width
    · rw [dite_eq_left (by rw [hw]; exact h), dite_eq_left h]
      congr 2
      exact ArrayType.get_congr _ (by rw [hsrcK]) _ _
    · rw [dite_eq_right (by rw [hw]; exact h), dite_eq_right h]
  · rfl

/-- **A table without repeated positions.** If no two entries of the table are equal, block `map[k]` of
`scatterBlocks` is block `k` of `src`: element `map[k] * width + c` is `src[k * width + c]`. -/
theorem get_scatterBlocks_of_injective
    (hdist : ∀ (k k' : USize) (hk : k.toNat < IndexInteger.size map) (hk' : k'.toNat < IndexInteger.size map),
      IndexInteger.toNat (IndexInteger.uget map k hk) = IndexInteger.toNat (IndexInteger.uget map k' hk') →
        k = k')
    (k : USize) (hk : k.toNat < IndexInteger.size map) (c : Nat) (hc : c < width) :
    ArrayType.get (scatterBlocks src m width map hmap_size hsrc dst hmap hfit)
        (IndexInteger.toNat (IndexInteger.uget map k hk) * width + c)
        (by have := hmap k hk; have := (size_scatterBlocks src m width map hmap_size hsrc dst hmap hfit);
            omega) =
      ArrayType.get src (k.toNat * width + c)
        (by rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right (hmap_size ▸ hk) hc) := by
  have hn := hfit.2.2.2
  have hlt : IndexInteger.toNat (IndexInteger.uget map k hk) * width + c < ArrayType.size dst := by
    have := hmap k hk; omega
  rw [get_scatterBlocks src m width map hmap_size hsrc dst hmap hfit _ c hc hlt]
  refine (Fin.foldl_write_of_eq _ (fun j : Fin m => ArrayType.get src (j.1 * width + c)
    (by rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 hc)) _ _ ⟨k.toNat, hmap_size ▸ hk⟩ ?_ ?_).trans rfl
  · intro a b hab
    have hab' := hdist _ _ _ _ hab
    exact Fin.ext (by
      rw [← USize.toNat_toUSize_of_lt a.1 (Nat.lt_trans a.2 hn),
        ← USize.toNat_toUSize_of_lt b.1 (Nat.lt_trans b.2 hn), hab'])
  · exact congrArg IndexInteger.toNat (IndexInteger.uget_congr map (USize.ofNat_toNat (x := k)) _ hk)

/-- **A block that the table never hits** keeps the element of `dst`. -/
theorem get_scatterBlocks_of_forall_ne (p c : Nat) (hc : c < width) (hpc : p * width + c < ArrayType.size dst)
    (hne : ∀ (k : USize) (hk : k.toNat < IndexInteger.size map), IndexInteger.toNat (IndexInteger.uget map k hk) ≠ p) :
    ArrayType.get (scatterBlocks src m width map hmap_size hsrc dst hmap hfit) (p * width + c)
        (hpc.trans_eq (size_scatterBlocks src m width map hmap_size hsrc dst hmap hfit).symm) =
      ArrayType.get dst (p * width + c) hpc := by
  rw [get_scatterBlocks src m width map hmap_size hsrc dst hmap hfit p c hc hpc]
  exact Fin.foldl_write_of_forall_ne _ (fun j : Fin m => ArrayType.get src (j.1 * width + c)
    (by rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 hc)) _ _ fun k => hne _ _

end Laws

/-! ### The law of `pushBlock` -/

section PushBlock

variable {Ks : Type u} {K : Type v} [ArrayType Ks K]

/-- **The law of `pushBlock`.** The components of `out` are kept, and component `size out + c` (`c < w`) of the
result is component `off + c` of `src`. The loop is the `Fin.foldl` of its pushes over the range
(`rangeLoop_eq_foldl_dep`: its state carries `size out = m + c`), and a fold that pushes keeps what it has pushed
(`Fin.foldl_induction`). -/
theorem get_pushBlock (src : Ks) (off w : USize) (hsrc : off.toNat + w.toNat ≤ ArrayType.size src)
    (hv : ArrayType.size src < USize.size) (out : Ks) (k : Nat)
    (hk : k < ArrayType.size (Internal.pushBlock src off w hsrc hv out).1) :
    ArrayType.get (Internal.pushBlock src off w hsrc hv out).1 k hk =
      if h : k < ArrayType.size out then ArrayType.get out k h
      else ArrayType.get src (off.toNat + (k - ArrayType.size out))
        (by rw [(Internal.pushBlock src off w hsrc hv out).2] at hk; omega) := by
  have hsz := (Internal.pushBlock src off w hsrc hv out).2
  -- the loop is a fold of pushes
  let step : (c : USize) → c < w → Ks → Ks := fun c hc s =>
    ArrayType.push s (ArrayType.uget src (off + c) (by
      have := USize.lt_iff_toNat_lt.mp hc
      rw [USize.toNat_add_of_lt_size (by omega)]; omega))
  have hfold : (Internal.pushBlock src off w hsrc hv out).1 =
      Fin.foldl w.toNat (fun s t => step ((0 : USize).toNat + t.1).toUSize
        (toUSize_add_lt 0 w (by rw [USize.toNat_zero]; rfl) t.2) s) out := by
    have := rangeLoop_eq_foldl_dep (n := w.toNat) w
      (fun (c : USize) (s : Ks) => ArrayType.size s = ArrayType.size out + c.toNat ∧ c.toNat ≤ w.toNat) id
      (fun c s h => (Internal.pushBlock.loop src off w hsrc hv (ArrayType.size out) c h.2 s h.1).1) step
      (fun c hc s h => ⟨by simp only [step, ArrayType.size_push, h.1, USize.toNat_add_one_of_lt hc]; omega,
        by have := USize.toNat_add_one_of_lt hc; have := USize.lt_iff_toNat_lt.mp hc; omega⟩)
      (fun c s h => by
        by_cases hc : c < w
        · simp only [hc, ↓reduceDIte]
          rw [Internal.pushBlock.loop]
          simp only [hc, ↓reduceDIte]
          rfl
        · simp only [hc, ↓reduceDIte, id]
          rw [Internal.pushBlock.loop]
          simp only [hc, ↓reduceDIte])
      0 (by rw [USize.toNat_zero]; rfl) out ⟨by simp, by simp⟩
    exact this
  rw [ArrayType.get_of_eq hfold _ hk (by rw [← hfold]; exact hk)]
  -- what the fold has pushed after `i` steps
  have key := Fin.foldl_induction (n := w.toNat)
    (fun (i : Nat) (s : Ks) => ∀ (_ : i ≤ w.toNat), ∃ (hs : ArrayType.size s = ArrayType.size out + i),
      ∀ (j : Nat) (hj : j < ArrayType.size s), ArrayType.get s j hj =
        if h : j < ArrayType.size out then ArrayType.get out j h
        else ArrayType.get src (off.toNat + (j - ArrayType.size out)) (by omega))
    (fun s t => step ((0 : USize).toNat + t.1).toUSize
        (toUSize_add_lt 0 w (by rw [USize.toNat_zero]; rfl) t.2) s) out
    (fun _ => ⟨by simp, fun j hj => by
      have : j < ArrayType.size out := by simpa using hj
      simp only [this, ↓reduceDIte]⟩)
    (fun t s ih hi => by
      obtain ⟨hs, hget⟩ := ih (by omega)
      refine ⟨by simp only [step, ArrayType.size_push, hs]; omega, fun j hj => ?_⟩
      simp only [step] at hj ⊢
      by_cases hjs : j < ArrayType.size s
      · rw [ArrayType.get_push_lt _ _ hjs hj, hget j hjs]
      · have hj' := hj
        rw [ArrayType.size_push] at hj'
        have hje : j = ArrayType.size out + t.1 := by omega
        refine (ArrayType.get_push _ _ _ hj).trans ?_
        simp only [hjs, show ¬ j < ArrayType.size out by omega, ↓reduceDIte]
        have hc' : ((0 : USize).toNat + t.1).toUSize.toNat = t.1 := by
          rw [USize.toNat_zero, Nat.zero_add]
          exact USize.toNat_toUSize_of_lt _ (by have := w.toNat_lt_size; have := t.2; omega)
        have hoff : (off + ((0 : USize).toNat + t.1).toUSize).toNat = off.toNat + t.1 := by
          rw [USize.toNat_add_of_lt_size (by rw [hc']; have := t.2; omega), hc']
        refine (ArrayType.uget_eq _ _ _).trans (ArrayType.get_congr _ ?_ _ _)
        rw [hoff]
        omega)
  obtain ⟨hs2, hget2⟩ := key (Nat.le_refl _)
  exact hget2 k (by rw [hs2]; omega)

variable {X : Type*} {nX : Nat} [HasFlatRepr X Ks nX]

/-- At the width `nX`, the blocks of `out` are kept by `pushBlock`. -/
theorem get_pushBlock_flat_lt (src : Ks) (off w : USize)
    (hsrc : off.toNat + w.toNat ≤ ArrayType.size src) (hv : ArrayType.size src < USize.size)
    (out : Ks) (o : Nat) (ho : o + nX ≤ ArrayType.size out)
    (ho' : o + nX ≤ ArrayType.size (Internal.pushBlock src off w hsrc hv out).1) :
    HasFlatRepr.get (X := X) (Internal.pushBlock src off w hsrc hv out).1 o ho' =
      HasFlatRepr.get (X := X) out o ho := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro c hc
  rw [HasFlatRepr.getComp_get_eq_array_get, HasFlatRepr.getComp_get_eq_array_get, get_pushBlock,
    dite_eq_left (by omega)]

/-- At the width `w = nX`, the block that `pushBlock` appends is the block of `src` at `off`. -/
theorem get_pushBlock_flat_size (src : Ks) (off w : USize) (hw : w.toNat = nX)
    (hsrc : off.toNat + w.toNat ≤ ArrayType.size src) (hv : ArrayType.size src < USize.size)
    (out : Ks) (ho : ArrayType.size out + nX ≤ ArrayType.size (Internal.pushBlock src off w hsrc hv out).1) :
    HasFlatRepr.get (X := X) (Internal.pushBlock src off w hsrc hv out).1 (ArrayType.size out) ho =
      HasFlatRepr.get (X := X) src off.toNat (by omega) := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro c hc
  rw [HasFlatRepr.getComp_get_eq_array_get, HasFlatRepr.getComp_get_eq_array_get, get_pushBlock,
    dite_eq_right (by omega)]
  exact ArrayType.get_congr _ (by omega) _ _

end PushBlock

end ArrayType

end NumLean
