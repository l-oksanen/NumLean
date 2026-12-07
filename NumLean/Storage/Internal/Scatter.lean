/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.ArrayTypeLemmas
public import NumLean.Loop.Internal.RcoNative
public import NumLean.Loop.Range.RcoLoops
public import NumLean.Mathlib.Data.UInt
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Storage.IndexIntegerLemmas

/-!
# The loops of the block scatter: `writeBlock`, `addBlock`, `pushBlock`, `blocksLoop`

The run-time bodies of `ArrayType.scatterBlocks`, `ArrayType.scatterAddBlocks` (`Storage/Scatter.lean`) and
`Tensor.scatterAdd`, and their laws. All of them read and write with `ArrayType.uget`, `ArrayType.uset` and
`ArrayType.push` at `USize` offsets; what makes the offsets exact is a hypothesis of the loop, never a test inside it.

* `writeBlock` and `addBlock` replace, or add `a *` to, the `w` elements at `dst` of a destination of fixed size `m`
  by those of `vals` at `src`, in place; `writeBlockLoop` and `addBlockLoop` are their loops over the components.
* `pushBlock` appends the `w` elements of `src` at `off` to its output, one by one. It grows its output, where
  `writeBlock` writes into a destination of fixed size: a loop that does not know its count in advance (the merge
  of two sparse vectors, `Sparse/Internal/SparseVector/MergeKernels.lean`) pushes; with `writeBlock` it would need an
  output of the largest size, `(p + q) * nX`, and a truncation.
* `addElem` is the element operation of the scatter-add of whole elements (`Tensor.scatterAdd`, and through it
  `CooTensor.toDense`): it reads the `X` at `dst` of the destination and the `X` at `src` of `vals` and writes their sum
  with `X`'s `+`, the accumulator on the left.
* `blocksLoop` applies a block operation to the entries `k` of an index table in order.

Their laws: `get_blockLoop` (the loop over the components of one block, for any block operation
`f vals[src + j] out[dst + j]`), `mem_block_iff` (a component lies in one block), `get_writeBlock`,
`get_addBlock`, `get_addElem` (read as one `X`), `get_blocksLoop` (the fold of the updates over the entries that hit a block), `get_pushBlock` and,
at the width of a flat type, `get_pushBlock_flat_lt`, `get_pushBlock_flat_size`. The loop is the `Fin.foldl` of its steps
(`rangeLoop_eq_foldl`), the steps change one slot each, so the observation of a slot is the fold of the updates
(`Fin.obs_foldl_eq_foldl` in `Mathlib/Data/Fin/Foldl.lean`, `scatter_obs_eq_foldl` in `Loop/Internal/RcoNative.lean`).
-/

@[expose] public section

namespace NumLean

universe u v

namespace ArrayType.Internal

variable {Ks : Type u} {K : Type v} [ArrayType Ks K]


/-- `writeBlock` from the component `j` on: `out[dst + j'] := vals[src + j']` for `j ≤ j' < w`. -/
@[specialize] def writeBlockLoop (vals : Ks) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (j : USize) (out : Ks)
    (hout : ArrayType.size out = m) : { o : Ks // ArrayType.size o = m } :=
  if hj : j < w then
    have hj' := USize.lt_iff_toNat_lt.mp hj
    have e1 : (src + j).toNat = src.toNat + j.toNat := USize.toNat_add_of_lt_size (by omega)
    have e2 : (dst + j).toNat = dst.toNat + j.toNat := USize.toNat_add_of_lt_size (by omega)
    have hd : (dst + j).toNat < ArrayType.size out := by omega
    have hs : (src + j).toNat < ArrayType.size vals := by omega
    have := USize.toNat_add_one_of_lt hj
    writeBlockLoop vals src dst w m hsrc hv hdst hm (j + 1)
      (ArrayType.uset out (dst + j) (ArrayType.uget vals (src + j) hs) hd)
      (by rw [ArrayType.size_uset]; exact hout)
  else ⟨out, hout⟩
termination_by w.toNat - j.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hj
  have := USize.lt_iff_toNat_lt.mp hj
  omega

/-- `out` with the `w` elements at `dst` replaced by the `w` elements of `vals` at `src`, in place. -/
@[inline] def writeBlock (vals : Ks) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (out : Ks)
    (hout : ArrayType.size out = m) : { o : Ks // ArrayType.size o = m } :=
  writeBlockLoop vals src dst w m hsrc hv hdst hm 0 out hout

/-- `pushBlock` from the element `c` on: append `src[off + c']` for `c ≤ c' < w`. -/
@[specialize] def pushBlock.loop (src : Ks) (off w : USize)
    (hsrc : off.toNat + w.toNat ≤ ArrayType.size src) (hv : ArrayType.size src < USize.size)
    (m : Nat) (c : USize) (hc : c.toNat ≤ w.toNat) (out : Ks)
    (hout : ArrayType.size out = m + c.toNat) : { o : Ks // ArrayType.size o = m + w.toNat } :=
  if h : c < w then
    have h' := USize.lt_iff_toNat_lt.mp h
    have e : (off + c).toNat = off.toNat + c.toNat := USize.toNat_add_of_lt_size (by omega)
    have e1 := USize.toNat_add_one_of_lt h
    pushBlock.loop src off w hsrc hv m (c + 1) (by omega)
      (ArrayType.push out (ArrayType.uget src (off + c) (by omega)))
      (by rw [ArrayType.size_push, hout, e1]; omega)
  else
    have : ¬ c.toNat < w.toNat := fun h' => h (USize.lt_iff_toNat_lt.mpr h')
    ⟨out, by rw [hout]; omega⟩
termination_by w.toNat - c.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt h
  have := USize.lt_iff_toNat_lt.mp h
  omega

/-- `out` with the `w` elements of `src` at `off` appended, one by one. It grows its output, where
`writeBlock` writes into a destination of fixed size: a loop that does not know its count in advance (the
merge of two sparse vectors) pushes, and with `writeBlock` it would need an output of the largest size and a
truncation. -/
@[inline] def pushBlock (src : Ks) (off w : USize) (hsrc : off.toNat + w.toNat ≤ ArrayType.size src)
    (hv : ArrayType.size src < USize.size) (out : Ks) :
    { o : Ks // ArrayType.size o = ArrayType.size out + w.toNat } :=
  pushBlock.loop src off w hsrc hv (ArrayType.size out) 0 (by simp) out (by simp)

/-- `addBlock` from the component `j` on: `out[dst + j'] := a * vals[src + j'] + out[dst + j']` for
`j ≤ j' < w`, each component read and written once. -/
@[specialize] def addBlockLoop [Mul K] [Add K] (a : K) (vals : Ks) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (j : USize) (out : Ks)
    (hout : ArrayType.size out = m) : { o : Ks // ArrayType.size o = m } :=
  if hj : j < w then
    have hj' := USize.lt_iff_toNat_lt.mp hj
    have e1 : (src + j).toNat = src.toNat + j.toNat := USize.toNat_add_of_lt_size (by omega)
    have e2 : (dst + j).toNat = dst.toNat + j.toNat := USize.toNat_add_of_lt_size (by omega)
    have hd : (dst + j).toNat < ArrayType.size out := by omega
    have hs : (src + j).toNat < ArrayType.size vals := by omega
    have := USize.toNat_add_one_of_lt hj
    addBlockLoop a vals src dst w m hsrc hv hdst hm (j + 1)
      (ArrayType.uset out (dst + j)
        (a * ArrayType.uget vals (src + j) hs + ArrayType.uget out (dst + j) hd) hd)
      (by rw [ArrayType.size_uset]; exact hout)
  else ⟨out, hout⟩
termination_by w.toNat - j.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hj
  have := USize.lt_iff_toNat_lt.mp hj
  omega

/-- `out` with the `w` elements at `dst` replaced by `a` times the `w` elements of `vals` at `src` plus
themselves, in place. -/
@[inline] def addBlock [Mul K] [Add K] (a : K) (vals : Ks) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (out : Ks)
    (hout : ArrayType.size out = m) : { o : Ks // ArrayType.size o = m } :=
  addBlockLoop a vals src dst w m hsrc hv hdst hm 0 out hout

section AddElem

variable {X : Type*} {nX : Nat} [HasFlatRepr X Ks nX] [Add X]

/-- **The element operation of the scatter-add.** `out` with the block of `nX` scalars at `dst`, read as one
`X` `o`, replaced by `o + e`, where `e` is the `X` at `src` of `vals`: both read with `HasFlatRepr.uget` and the
sum written with `HasFlatRepr.uset`, at the `USize` offsets that `blocksLoop` forms, with
`X`'s own `+` and the accumulator on the left. It is a block operation of `blocksLoop` (`w = nX`, `hw`), but not
`addBlock` at `a = 1`: that adds the components with `K`'s `*` and `+`, `1 * v + o`, with the
accumulator on the right, which is not `X`'s `+` (no law of `X` says they agree, and at `Float64` the bits
differ for `-0.0`). -/
@[inline] def addElem (vals : Ks) (src dst w : USize) (hw : w.toNat = nX) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (_hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (_hm : m < USize.size) (out : Ks)
    (hout : ArrayType.size out = m) : { o : Ks // ArrayType.size o = m } :=
  have h1 : src.toNat + nX ≤ ArrayType.size vals := hw ▸ hsrc
  have h2 : dst.toNat + nX ≤ ArrayType.size out := by rw [hout]; exact hw ▸ hdst
  let e : X := HasFlatRepr.uget vals src h1
  let o : X := HasFlatRepr.uget out dst h2
  ⟨HasFlatRepr.uset out dst (o + e) h2, by rw [HasFlatRepr.uset_eq, HasFlatRepr.size_set]; exact hout⟩

end AddElem

variable {ι : Type} [IndexInteger ι]

/-- The entries `k` from `k` on: apply the block operation `blk` to the `width` components of `vals` at
`k * width` and to the block at the offset `map[k] * width` of `out`. `d` is the size of the destination. The
block operation is told that its block size `w` is `width` (`w.toNat = width`): `writeBlock` and `addBlock`
ignore it, an operation on whole elements of `width` components (`addElem`) needs it. -/
@[specialize] def blocksLoop (s : IndexInteger.Store ι) (vals : Ks) (width m d : Nat) (hs : IndexInteger.size s = m)
    (hvals : ArrayType.size vals = m * width)
    (hmap : ∀ (k : USize) (hk : k.toNat < IndexInteger.size s), IndexInteger.toNat (IndexInteger.uget s k hk) * width + width ≤ d)
    (hw : width < USize.size) (hd : d < USize.size) (hN : m * width < USize.size)
    (hn : m < USize.size)
    (blk : (vals : Ks) → (src dst w : USize) → w.toNat = width → (m : Nat) → src.toNat + w.toNat ≤ ArrayType.size vals →
      ArrayType.size vals < USize.size → dst.toNat + w.toNat ≤ m → m < USize.size → (out : Ks) →
      ArrayType.size out = m → { o : Ks // ArrayType.size o = m })
    (k : USize) (out : Ks) (hout : ArrayType.size out = d) : { o : Ks // ArrayType.size o = d } :=
  if hk' : k < m.toUSize then
    have hk : k.toNat < m := by
      have := USize.lt_iff_toNat_lt.mp hk'
      rwa [USize.toNat_toUSize_of_lt m hn] at this
    have hks : k.toNat < IndexInteger.size s := hs ▸ hk
    have he := hmap k hks
    have hww : width.toUSize.toNat = width := USize.toNat_toUSize_of_lt width hw
    have hmul1 : k.toNat * width < USize.size := by
      have := Nat.mul_le_mul_right width (Nat.le_of_lt hk); omega
    have hmul2 : IndexInteger.toNat (IndexInteger.uget s k hks) * width < USize.size := by omega
    have e2 : (IndexInteger.toUSize (IndexInteger.uget s k hks) * width.toUSize).toNat = IndexInteger.toNat (IndexInteger.uget s k hks) * width := by
      rw [IndexInteger.toUSize_eq]; exact USize.toNat_toUSize_mul_toUSize _ _ hmul2
    have e3 : (k * width.toUSize).toNat = k.toNat * width := by
      rw [USize.toNat_mul_of_lt _ _ (by rw [hww]; exact hmul1), hww]
    have h1 : (k * width.toUSize).toNat + width.toUSize.toNat ≤ ArrayType.size vals := by
      rw [e3, hww, hvals]; exact Nat.mul_add_le_mul_of_lt _ hk
    have h2 : (IndexInteger.toUSize (IndexInteger.uget s k hks) * width.toUSize).toNat + width.toUSize.toNat ≤ d := by
      rw [e2, hww]; exact he
    let r := blk vals (k * width.toUSize) (IndexInteger.toUSize (IndexInteger.uget s k hks) * width.toUSize) width.toUSize
      hww d h1 (by omega) h2 hd out hout
    blocksLoop s vals width m d hs hvals hmap hw hd hN hn blk (k + 1) r.1 r.2
  else ⟨out, hout⟩
termination_by m - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk'
  omega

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

section AddElem

variable {X : Type*} {nX : Nat} [HasFlatRepr X Ks nX] [Add X]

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

end AddElem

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

section PushBlock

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

end ArrayType.Internal

end NumLean
