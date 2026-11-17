module

public import NumLean.Sparse.Internal.Compressed.Pattern
public import NumLean.Sparse.Internal.IndexArray.Dispatch
public import NumLean.Sparse.Internal.IndexArray.IndexIntegerLemmas

/-!
# The segment loops of the compressed kernels

The kernels over a compressed pattern (`positionsLoop`, the product kernels `segmentProductLoop`,
`scatterProductLoop`, `rowMatrixLoop`, `scatterMatrixLoop`, `blockProductLoop`, `blockScatterLoop`) share
one shape. An outer `USize` loop runs over the segments `o < no`; `cur` is the start of the segment `o`,
`next := toUSize sp[o + 1]` and `stop := min next nx` (the kernels write `if next ≤ nx then next else nx`,
which is `min` at `USize`); the body of the segment runs an inner `USize` loop over `cur ≤ k < stop`, and
the outer loop goes on at `o + 1` from `next`. The facts that the specifications of these loops need are
stated here once, for any loop given by its unfolding equation:

* `rangeLoop_eq_foldl`: a loop `loop k s = if k < stop then loop (k + 1) (step k s) else s` (the inner
  loops, and every other loop over a `USize` range) is the `Fin.foldl` of its steps at
  `start, start + 1, …, stop - 1`;
* the pointer facts through the link `hlp : Quot.mk _ (wrap sp hp) = p.pointers` of a store `sp` with the
  pointers of `p`: the read `toNat_toUSize_uget_pointers`, the first pointer `toUSize_uget_pointers_zero`,
  the clamped end of a segment `toNat_min_toUSize_uget_pointers` (`p.stop o`, the clamp returns the
  pointer since the pointers are at most `nnz`) and the unclamped one `toNat_toUSize_uget_pointers_succ`
  (also `p.stop o`, which is `p.start (o + 1)`, the next `cur`);
* `segmentLoop_eq_foldl`: the outer loop from `o = 0` and `cur = pointers[0]` is the `Fin.foldl nOuter` of
  its body at `cur = p.start o` and `stop = p.stop o`;
* `obs_foldl_eq_foldl`: if every step changes one slot, the observation of the slot `q` after a
  `Fin.foldl` of the steps is the `Fin.foldl` of the conditional updates of the slot, the shape of
  `CompressedLayout.foldInner` per segment. `SparseVector.Internal.scatter_obs_eq_foldl` is this with
  `rangeLoop_eq_foldl`.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Internal

open IndexInteger IndexArray.Internal

/-! ### A loop over a `USize` range -/

section RangeLoop

variable {σ : Type _}

/-- The position `start + t` of a range `start ≤ k < stop` with `n = stop - start` entries, as a `USize`,
is below `stop`. -/
theorem toUSize_add_lt (start stop : USize) {n : Nat} (hn : stop.toNat - start.toNat = n) {t : Nat}
    (ht : t < n) : (start.toNat + t).toUSize < stop := by
  have := stop.toNat_lt_size
  apply USize.lt_iff_toNat_lt.mpr
  rw [USize.toNat_toUSize_of_lt _ (by omega)]
  omega

/-- The step at the position `j` of the range below `stop`, and nothing from `stop` on. -/
private def guardedStep (stop : USize) (step : (k : USize) → k < stop → σ → σ) (j : Nat) (s : σ) : σ :=
  if h : j < stop.toNat then
    step j.toUSize (USize.lt_iff_toNat_lt.mpr (by
      rw [USize.toNat_toUSize_of_lt _ (Nat.lt_trans h stop.toNat_lt_size)]; exact h)) s
  else s

/-- A step does not depend on how its position is written. -/
private theorem step_congr {stop : USize} (step : (k : USize) → k < stop → σ → σ) {a b : USize}
    (e : a = b) (ha : a < stop) (hb : b < stop) (s : σ) : step a ha s = step b hb s := by
  subst e; rfl

/-- The loop from `k` is the fold of the guarded steps at `k, k + 1, …, stop - 1`. -/
private theorem rangeLoop_eq_foldl_guarded (stop : USize) (loop : USize → σ → σ)
    (step : (k : USize) → k < stop → σ → σ)
    (hloop : ∀ (k : USize) (s : σ), loop k s = if hk : k < stop then loop (k + 1) (step k hk s) else s)
    (k : USize) (s : σ) :
    loop k s =
      Fin.foldl (stop.toNat - k.toNat) (fun s t => guardedStep stop step (k.toNat + t.1) s) s := by
  rw [hloop]
  by_cases hk : k < stop
  · have hk' := USize.lt_iff_toNat_lt.mp hk
    have h1 := USize.toNat_add_one_of_lt hk
    simp only [hk, ↓reduceDIte]
    rw [rangeLoop_eq_foldl_guarded stop loop step hloop (k + 1), h1]
    obtain ⟨m, hm⟩ : ∃ m, stop.toNat - k.toNat = m + 1 := ⟨stop.toNat - k.toNat - 1, by omega⟩
    rw [hm, Fin.foldl_succ, show stop.toNat - (k.toNat + 1) = m by omega]
    congr 1
    · funext s t
      simp only [Fin.val_succ, show k.toNat + 1 + t.1 = k.toNat + (t.1 + 1) by omega]
    · simp only [guardedStep, Fin.val_zero, Nat.add_zero, hk', ↓reduceDIte]
      exact step_congr step (by rw [Nat.toUSize_eq]; exact USize.ofNat_toNat.symm) _ _ s
  · have : ¬ k.toNat < stop.toNat := fun h => hk (USize.lt_iff_toNat_lt.mpr h)
    simp only [hk, ↓reduceDIte, show stop.toNat - k.toNat = 0 by omega, Fin.foldl_zero]
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- **A range loop is a fold.** A loop over `start ≤ k < stop` with the `USize` test of the kernels,
given by its unfolding equation `hloop` (the step may use the proof of `k < stop`), is the `Fin.foldl`
of its steps at `start + t` for the `n = stop - start` positions `t < n` (`n` is `0` when
`stop ≤ start`). -/
theorem rangeLoop_eq_foldl (stop : USize) (loop : USize → σ → σ)
    (step : (k : USize) → k < stop → σ → σ)
    (hloop : ∀ (k : USize) (s : σ), loop k s = if hk : k < stop then loop (k + 1) (step k hk s) else s)
    (start : USize) {n : Nat} (hn : stop.toNat - start.toNat = n) (s : σ) :
    loop start s =
      Fin.foldl n (fun s t => step (start.toNat + t.1).toUSize (toUSize_add_lt start stop hn t.2) s) s := by
  rw [rangeLoop_eq_foldl_guarded stop loop step hloop start, hn]
  congr 1
  funext s t
  have := toUSize_add_lt start stop hn t.2
  have := stop.toNat_lt_size
  have h : start.toNat + t.1 < stop.toNat := by omega
  simp only [guardedStep, h, ↓reduceDIte]

end RangeLoop

/-! ### The pointers through their link -/

section Pointers

variable {ι : Type} [IndexInteger ι] {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)
  {sp : Store ι} {hp : size sp = nOuter + 1}

/-- Through the link `hlp`, the pointer `i` read as a `USize` is `p.pointers[i]`: the pointers are at most
`nnz`, which fits a `USize`. -/
theorem toNat_toUSize_uget_pointers (hlp : Quot.mk _ (wrap sp hp) = p.pointers)
    (hnnz : p.nnz < USize.size) (i : USize) (hi : i.toNat < size sp) :
    (toUSize (uget sp i hi)).toNat = p.pointers[i.toNat]'(hp ▸ hi) := by
  have he : toNat (uget sp i hi) = p.pointers[i.toNat]'(hp ▸ hi) := toNat_uget_eq_entry hlp i hi
  have hle := p.pointersValid.le_nValues ⟨i.toNat, hp ▸ hi⟩
  rw [toNat_toUSize _ (by rw [he]; exact Nat.lt_of_le_of_lt hle hnnz), he]

/-- Through the link `hlp`, the first pointer read as a `USize` is `0`. -/
theorem toUSize_uget_pointers_zero (hlp : Quot.mk _ (wrap sp hp) = p.pointers)
    (hnnz : p.nnz < USize.size) (h0 : (0 : USize).toNat < size sp) : toUSize (uget sp 0 h0) = 0 := by
  apply USize.toNat_inj.mp
  rw [toNat_toUSize_uget_pointers p hlp hnnz 0 h0]
  simp only [USize.toNat_zero]
  exact p.pointersValid.zero

/-- The pointer `o + 1` of the segment `o < nOuter` can be read from the store. -/
theorem succ_lt_size_pointers {no : USize} (hno : no.toNat = nOuter) (hp : size sp = nOuter + 1)
    {o : USize} (ho : o < no) : (o + 1).toNat < size sp := by
  have := USize.lt_iff_toNat_lt.mp ho
  rw [USize.toNat_add_one_of_lt ho, hp]; omega

/-- Through the link `hlp`, the pointer `o + 1` of a segment `o < no = nOuter`, read as a `USize`, is the
end of the segment `o`, which is the start of the segment `o + 1`, the next `cur` of a segment loop. -/
theorem toNat_toUSize_uget_pointers_succ (hlp : Quot.mk _ (wrap sp hp) = p.pointers)
    (hnnz : p.nnz < USize.size) {no : USize} (hno : no.toNat = nOuter) {o : USize} (ho : o < no)
    (h1 : (o + 1).toNat < size sp) :
    (toUSize (uget sp (o + 1) h1)).toNat = p.stop ⟨o.toNat, hno ▸ USize.lt_iff_toNat_lt.mp ho⟩ := by
  rw [toNat_toUSize_uget_pointers p hlp hnnz _ h1, stop_eq]
  simp only [USize.toNat_add_one_of_lt ho]

/-- The end of a segment, clamped to `nx = nnz` as the kernels do, is at most `nx`. -/
theorem toNat_min_le (next nx : USize) : (min next nx).toNat ≤ nx.toNat := by
  show (if next ≤ nx then next else nx).toNat ≤ nx.toNat
  split
  · exact USize.le_iff_toNat_le.mp (by assumption)
  · exact Nat.le_refl _

/-- Through the link `hlp`, the end of the segment `o < no = nOuter` clamped to `nx = nnz` is
`p.stop o`: the pointers are at most `nnz`, so the clamp returns the pointer. -/
theorem toNat_min_toUSize_uget_pointers (hlp : Quot.mk _ (wrap sp hp) = p.pointers) {no nx : USize}
    (hno : no.toNat = nOuter) (hnx : nx.toNat = p.nnz) {o : USize} (ho : o < no)
    (h1 : (o + 1).toNat < size sp) :
    (min (toUSize (uget sp (o + 1) h1)) nx).toNat =
      p.stop ⟨o.toNat, hno ▸ USize.lt_iff_toNat_lt.mp ho⟩ := by
  have hnext := toNat_toUSize_uget_pointers_succ p hlp (hnx ▸ nx.toNat_lt_size) hno ho h1
  have hle : toUSize (uget sp (o + 1) h1) ≤ nx :=
    USize.le_iff_toNat_le.mpr (by rw [hnext, hnx]; exact p.stop_le_nnz _)
  show (if toUSize (uget sp (o + 1) h1) ≤ nx then _ else nx).toNat = _
  simp only [hle, ↓reduceIte, hnext]

end Pointers

/-! ### The loop over the segments -/

section SegmentLoop

variable {σ : Type _} {ι : Type} [IndexInteger ι] {nOuter nInner : Nat}
  (p : CompressedPattern nOuter nInner) {sp : Store ι} {hp : size sp = nOuter + 1}

/-- The segment `o < nOuter` as a `USize` is below `no = nOuter`. -/
theorem toUSize_lt_of_lt {no : USize} (hno : no.toNat = nOuter) {o : Nat} (ho : o < nOuter) :
    o.toUSize < no := by
  have := no.toNat_lt_size
  apply USize.lt_iff_toNat_lt.mpr
  rw [USize.toNat_toUSize_of_lt _ (by omega)]; omega

/-- The end of a segment as a `USize` is at most `nx = nnz`. -/
theorem toNat_toUSize_stop_le {nx : USize} (hnx : nx.toNat = p.nnz) (o : Fin nOuter) :
    (p.stop o).toUSize.toNat ≤ nx.toNat := by
  have := nx.toNat_lt_size
  have := p.stop_le_nnz o
  rw [USize.toNat_toUSize_of_lt _ (by omega)]; omega

/-- The body of the segment `j`, at its start and end, and nothing from `nOuter` on. -/
private def guardedBody {no nx : USize} (hno : no.toNat = nOuter) (hnx : nx.toNat = p.nnz)
    (body : (o : USize) → o < no → (cur stop : USize) → stop.toNat ≤ nx.toNat → σ → σ) (j : Nat)
    (s : σ) : σ :=
  if h : j < nOuter then
    body j.toUSize (toUSize_lt_of_lt hno h) (p.start ⟨j, h⟩).toUSize (p.stop ⟨j, h⟩).toUSize
      (toNat_toUSize_stop_le p hnx ⟨j, h⟩) s
  else s

/-- A body does not depend on how its segment, start and end are written. -/
private theorem body_congr {no nx : USize}
    (body : (o : USize) → o < no → (cur stop : USize) → stop.toNat ≤ nx.toNat → σ → σ)
    {o o' cur cur' stop stop' : USize} (eo : o = o') (ec : cur = cur') (es : stop = stop') (ho : o < no)
    (ho' : o' < no) (hs : stop.toNat ≤ nx.toNat) (hs' : stop'.toNat ≤ nx.toNat) (s : σ) :
    body o ho cur stop hs s = body o' ho' cur' stop' hs' s := by
  subst eo ec es; rfl

/-- The loop from the segment `o`, `cur` being its start, is the fold of the guarded bodies of the
segments `o, o + 1, …, nOuter - 1`. -/
private theorem segmentLoop_eq_foldl_guarded (hlp : Quot.mk _ (wrap sp hp) = p.pointers)
    {no nx : USize} (hno : no.toNat = nOuter) (hnx : nx.toNat = p.nnz) (loop : USize → USize → σ → σ)
    (body : (o : USize) → o < no → (cur stop : USize) → stop.toNat ≤ nx.toNat → σ → σ)
    (hloop : ∀ (o cur : USize) (s : σ), loop o cur s =
      if ho : o < no then
        loop (o + 1) (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho)))
          (body o ho cur (min (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho))) nx)
            (toNat_min_le _ _) s)
      else s)
    (o cur : USize) (hoo : o.toNat ≤ nOuter) (hcur : cur.toNat = p.pointers[o.toNat]'(by omega))
    (s : σ) :
    loop o cur s =
      Fin.foldl (nOuter - o.toNat) (fun s t => guardedBody p hno hnx body (o.toNat + t.1) s) s := by
  have hnnz : p.nnz < USize.size := hnx ▸ nx.toNat_lt_size
  rw [hloop]
  by_cases ho : o < no
  · have ho' := USize.lt_iff_toNat_lt.mp ho
    have h1 := USize.toNat_add_one_of_lt ho
    have hs1 := succ_lt_size_pointers hno hp ho
    have hnext := toNat_toUSize_uget_pointers_succ p hlp hnnz hno ho hs1
    have hstop := toNat_min_toUSize_uget_pointers p hlp hno hnx ho hs1
    simp only [ho, ↓reduceDIte]
    rw [segmentLoop_eq_foldl_guarded hlp hno hnx loop body hloop (o + 1) _ (by omega)
      (by rw [hnext, stop_eq]; simp only [h1]), h1]
    obtain ⟨m, hm⟩ : ∃ m, nOuter - o.toNat = m + 1 := ⟨nOuter - o.toNat - 1, by omega⟩
    rw [hm, Fin.foldl_succ, show nOuter - (o.toNat + 1) = m by omega]
    congr 1
    · funext s t
      simp only [Fin.val_succ, show o.toNat + 1 + t.1 = o.toNat + (t.1 + 1) by omega]
    · have hlt : o.toNat < nOuter := by omega
      have hsz := p.stop_le_nnz ⟨o.toNat, hlt⟩
      simp only [guardedBody, Fin.val_zero, Nat.add_zero, hlt, ↓reduceDIte]
      refine body_congr body (by rw [Nat.toUSize_eq]; exact USize.ofNat_toNat.symm) ?_ ?_ _ _ _ _ s
      · apply USize.toNat_inj.mp
        rw [hcur, USize.toNat_toUSize_of_lt _ (by have := p.start_le_nnz ⟨o.toNat, hlt⟩; omega)]
        rfl
      · apply USize.toNat_inj.mp
        rw [hstop, USize.toNat_toUSize_of_lt _ (by omega)]
  · have : ¬ o.toNat < no.toNat := fun h => ho (USize.lt_iff_toNat_lt.mpr h)
    simp only [ho, ↓reduceDIte, show nOuter - o.toNat = 0 by omega, Fin.foldl_zero]
termination_by nOuter - o.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

/-- **A segment loop is a fold over the segments.** The outer loop of a compressed kernel over the
segments `o < no = nOuter` of `p`, with the pointers in the store `sp` (linked by `hlp`) and `nx = nnz`,
given by its unfolding equation `hloop`: the body of the segment `o` runs from `cur` to the clamped end
`min sp[o + 1] nx`, and the loop goes on from `sp[o + 1]`. From `o = 0` and `cur = sp[0]` it is the
`Fin.foldl` of the bodies at `cur = p.start o` and `stop = p.stop o`. -/
theorem segmentLoop_eq_foldl (hlp : Quot.mk _ (wrap sp hp) = p.pointers) {no nx : USize}
    (hno : no.toNat = nOuter) (hnx : nx.toNat = p.nnz) (loop : USize → USize → σ → σ)
    (body : (o : USize) → o < no → (cur stop : USize) → stop.toNat ≤ nx.toNat → σ → σ)
    (hloop : ∀ (o cur : USize) (s : σ), loop o cur s =
      if ho : o < no then
        loop (o + 1) (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho)))
          (body o ho cur (min (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho))) nx)
            (toNat_min_le _ _) s)
      else s)
    (h0 : (0 : USize).toNat < size sp) (s : σ) :
    loop 0 (toUSize (uget sp 0 h0)) s =
      Fin.foldl nOuter (fun s o => body o.1.toUSize (toUSize_lt_of_lt hno o.2) (p.start o).toUSize
        (p.stop o).toUSize (toNat_toUSize_stop_le p hnx o) s) s := by
  have hnnz : p.nnz < USize.size := hnx ▸ nx.toNat_lt_size
  rw [segmentLoop_eq_foldl_guarded p hlp hno hnx loop body hloop 0 _ (Nat.zero_le _)
    (by rw [toUSize_uget_pointers_zero p hlp hnnz h0]; simp only [USize.toNat_zero];
        exact p.pointersValid.zero.symm)]
  simp only [USize.toNat_zero, Nat.sub_zero, Nat.zero_add]
  congr 1
  funext s o
  simp only [guardedBody, Fin.val_cast, o.2, ↓reduceDIte]

end SegmentLoop

/-! ### The observation of one slot -/

section Slot

variable {σ α P : Type _} [DecidableEq P]

/-- **The slot lemma.** If the step `k` changes the observation of the slot `q` by `g k` when it writes to
`q` (`idx k = q`) and leaves it alone otherwise, the observation of the slot `q` after the `Fin.foldl` of
the steps is the `Fin.foldl` of the conditional updates, from the observation of the start state. -/
theorem obs_foldl_eq_foldl {n : Nat} (step : Fin n → σ → σ) (obs : σ → α) (idx : Fin n → P)
    (g : Fin n → α → α) (q : P)
    (hstep : ∀ (k : Fin n) (s : σ), obs (step k s) = if idx k = q then g k (obs s) else obs s)
    (s : σ) :
    obs (Fin.foldl n (fun s k => step k s) s) =
      Fin.foldl n (fun acc k => if idx k = q then g k acc else acc) (obs s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, hstep,
      ih (fun k => step k.castSucc) (fun k => idx k.castSucc) (fun k => g k.castSucc)
        (fun k s => hstep k.castSucc s)]

end Slot

end CompressedPattern.Internal

end NumLean
