module

public import NumLean.Tensor.Internal.Compressed.Kernels
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Tensor.Internal.Compressed.SegmentLoop
public import NumLean.Storage.Internal.IndexArray.Dispatch
public import NumLean.Storage.IndexIntegerLemmas

/-!
# What the expansion loops of `positions` push

The loops `positionsSegment`, `positionsLoop` and `positionsRun` of `Tensor/Internal/Compressed/Kernels.lean`
push, in the order of the stored positions `k`, the entries `entry (base o) indices[k]`, `o` the segment
of `k`. The statements are on the stores and their `USize` positions, with `Nat` sizes:

* `uget_positionsSegment_of_lt`, `uget_positionsSegment_of_le` (and `size_positionsSegment`, in
  `Kernels.lean`, where the loop over the segments needs it): one segment appends `stop - k` entries,
  `entry b indices[k']` at the new position `size out + (k' - k)`. The push is `pushAt`, which the
  statements see as `push` (`pushAt_eq`);
* `size_positionsLoop`, `uget_positionsLoop_of_lt`, `uget_positionsLoop_of_le`: from the segment `o` on,
  on pointers `P` that are monotone and at most `nx` (so the test of a segment end, `cur ≤ next ≤ nx`, holds
  at every segment), the new position `size out + (k' - P o)` holds `entry (base o') indices[k']`, where `o'`
  is the segment with `P o' ≤ k' < P (o' + 1)`;
* `positionsRun_fit`, `positionsRun_get`: on the stores of the pointers and indices of a pattern `p`,
  entry `k` of the result is `entry (base (outer k)) indices[k]`;
* `positionsKernel_eq`, `positionsKernelNat_eq`: a result of the kernel with the `USize` arithmetic, and
  of the kernel with the `Nat` arithmetic, is `IndexArray.ofFn` of the formula `outer k * so + indices[k] *
  si`. The `USize` arithmetic is exact by `USize.toNat_affine_toUSize`, and the output entry by `ofNatUSize`
  being exact below the bound (`IndexInteger.toNat_ofNatUSize_uint32`,
  `IndexInteger.toNat_ofNatUSize_uint64_of_le`, `IndexInteger.toNat_ofNatUSize_nat`, in `Storage/IndexInteger.lean`).
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Internal

open IndexInteger IndexArray.Internal

variable {ι κ μ β : Type} [IndexInteger ι] [IndexInteger κ] [IndexInteger μ]

/-- Reading the same position of two equal stores gives the same entry. -/
private theorem uget_eq_of_eq {s t : Store μ} (e : s = t) (j : USize) (hs : j.toNat < size s)
    (ht : j.toNat < size t) : uget s j hs = uget t j ht := by
  subst e; rfl

/-! ### One segment -/

section Segment

variable (sx : Store κ) (stop : USize) (hstop : stop.toNat ≤ size sx) (entry : β → κ → μ) (b : β)

/-- One step of `positionsSegment`: below `stop`, push the entry of `k` and go on from `k + 1`. -/
private theorem positionsSegment_of_lt (k : USize) (out : Store μ) (hout : size out = k.toNat)
    (hk : k < stop) :
    positionsSegment sx stop hstop entry b k out hout =
      positionsSegment sx stop hstop entry b (k + 1)
        (push out (entry b (uget sx k
          (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop))))
        (by rw [size_push, hout, USize.toNat_add_one_of_lt hk]) := by
  rw [positionsSegment]; simp only [hk, ↓reduceDIte, pushAt_eq]

/-- At `stop`, `positionsSegment` returns `out`. -/
private theorem positionsSegment_of_not_lt (k : USize) (out : Store μ) (hout : size out = k.toNat)
    (hk : ¬ k < stop) : positionsSegment sx stop hstop entry b k out hout = out := by
  rw [positionsSegment]; simp only [hk, ↓reduceDIte]

/-- The segment keeps the entries of `out`. -/
theorem uget_positionsSegment_of_lt (k : USize) (out : Store μ) (hout : size out = k.toNat) (j : USize)
    (hj : j.toNat < size (positionsSegment sx stop hstop entry b k out hout)) (h : j.toNat < size out) :
    uget (positionsSegment sx stop hstop entry b k out hout) j hj = uget out j h := by
  by_cases hk : k < stop
  · have e := positionsSegment_of_lt sx stop hstop entry b k out hout hk
    have hj' := hj
    rw [e] at hj'
    rw [uget_eq_of_eq e j hj hj', uget_positionsSegment_of_lt (k + 1) _ _ j hj'
      (by rw [size_push]; omega), uget_push]; simp only [h, ↓reduceDIte]
  · exact uget_eq_of_eq (positionsSegment_of_not_lt sx stop hstop entry b k out hout hk) j hj h
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- The new position `size out + (k' - k)` of the segment holds `entry b indices[k']`. -/
theorem uget_positionsSegment_of_le (k : USize) (out : Store μ) (hout : size out = k.toNat) (j : USize)
    (hj : j.toNat < size (positionsSegment sx stop hstop entry b k out hout)) (h : size out ≤ j.toNat)
    (k' : USize) (hk' : k'.toNat < size sx) (e : k'.toNat = k.toNat + (j.toNat - size out)) :
    uget (positionsSegment sx stop hstop entry b k out hout) j hj = entry b (uget sx k' hk') := by
  have hsize := size_positionsSegment sx stop hstop entry b k out hout
  by_cases hk : k < stop
  · have h1 := USize.toNat_add_one_of_lt hk
    have e' := positionsSegment_of_lt sx stop hstop entry b k out hout hk
    have hj' := hj
    rw [e'] at hj'
    rw [uget_eq_of_eq e' j hj hj']
    by_cases hjo : j.toNat = size out
    · have hkk : k' = k := USize.toNat_inj.mp (by omega)
      subst hkk
      rw [uget_positionsSegment_of_lt sx stop hstop entry b (k' + 1) _ _ j hj'
        (by rw [size_push]; omega), uget_push]
      simp only [show ¬ j.toNat < size out by omega, ↓reduceDIte]
    · exact uget_positionsSegment_of_le (k + 1) _ _ j hj' (by rw [size_push]; omega) k' hk'
        (by rw [size_push, h1]; omega)
  · have : ¬ k.toNat < stop.toNat := fun h => hk (USize.lt_iff_toNat_lt.mpr h)
    omega
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

end Segment

/-! ### All segments from `o` on -/

section Loop

variable (sp : Store ι) (sx : Store κ) (no nx : USize) (hno : no.toNat < size sp)
  (hnx : nx.toNat ≤ size sx) (base : USize → β) (entry : β → κ → μ)

/-- One step of `positionsLoop` below `no`, where the end of the segment `o` passes the test (at least its
start `cur`, at most `nx`): the segment `o` runs from `cur` to that end. -/
private theorem positionsLoop_of_lt (o cur : USize) (out : Store μ) (hout : size out = cur.toNat)
    (ho : o < no) (h1 : (o + 1).toNat < size sp) (hcn : cur ≤ toUSize (uget sp (o + 1) h1))
    (hle : toUSize (uget sp (o + 1) h1) ≤ nx)
    (hstop : (toUSize (uget sp (o + 1) h1)).toNat ≤ size sx) :
    positionsLoop sp sx no nx hno hnx base entry o cur out hout =
      positionsLoop sp sx no nx hno hnx base entry (o + 1) (toUSize (uget sp (o + 1) h1))
        (positionsSegment sx (toUSize (uget sp (o + 1) h1)) hstop entry (base o) cur out hout)
        (by
          have := USize.le_iff_toNat_le.mp hcn
          rw [size_positionsSegment, hout]
          omega) := by
  rw [positionsLoop]
  simp only [ho, hcn, hle, and_self, ↓reduceDIte]

/-- Below `no`, where the end of the segment `o` is below its start `cur`, `positionsLoop` returns `out`. -/
private theorem positionsLoop_of_not_le (o cur : USize) (out : Store μ) (hout : size out = cur.toNat)
    (ho : o < no) (h1 : (o + 1).toNat < size sp) (hcn : ¬ cur ≤ toUSize (uget sp (o + 1) h1)) :
    positionsLoop sp sx no nx hno hnx base entry o cur out hout = out := by
  rw [positionsLoop]
  simp only [ho, hcn, false_and, ↓reduceDIte]

/-- At `no`, `positionsLoop` returns `out`. -/
private theorem positionsLoop_of_not_lt (o cur : USize) (out : Store μ) (hout : size out = cur.toNat)
    (ho : ¬ o < no) : positionsLoop sp sx no nx hno hnx base entry o cur out hout = out := by
  rw [positionsLoop]; simp only [ho, ↓reduceDIte]

variable (P : Nat → Nat) (hP : ∀ (i : USize) (hi : i.toNat < size sp), toNat (uget sp i hi) = P i.toNat)
  (hmono : ∀ i j, i ≤ j → j ≤ no.toNat → P i ≤ P j) (hnxP : ∀ i, i ≤ no.toNat → P i ≤ nx.toNat)

include hnx hP hnxP in
/-- The facts of one step of `positionsLoop` below `no`: the end of the segment `o` as a `USize` is the
pointer `P (o + 1)`, and it is at most `nx`. -/
private theorem next_facts (o : USize) (ho : o < no) (h1 : (o + 1).toNat < size sp) :
    (toUSize (uget sp (o + 1) h1)).toNat = P (o.toNat + 1) ∧ toUSize (uget sp (o + 1) h1) ≤ nx ∧
      (toUSize (uget sp (o + 1) h1)).toNat ≤ size sx := by
  have ho' := USize.lt_iff_toNat_lt.mp ho
  have ho1 := USize.toNat_add_one_of_lt ho
  have hv : toNat (uget sp (o + 1) h1) = P (o.toNat + 1) := by rw [hP, ho1]
  have hb := hnxP (o.toNat + 1) (by omega)
  have hnext : (toUSize (uget sp (o + 1) h1)).toNat = P (o.toNat + 1) := by
    rw [toNat_toUSize _ (by rw [hv]; exact Nat.lt_of_le_of_lt hb nx.toNat_lt_size), hv]
  exact ⟨hnext, USize.le_iff_toNat_le.mpr (by rw [hnext]; exact hb), by rw [hnext]; omega⟩

include hP hmono hnxP in
/-- From the segment `o` on, the loop appends `P no - P o` entries. -/
theorem size_positionsLoop (o cur : USize) (out : Store μ) (hout : size out = cur.toNat)
    (hoo : o.toNat ≤ no.toNat) (hcur : cur.toNat = P o.toNat) :
    size (positionsLoop sp sx no nx hno hnx base entry o cur out hout) =
      size out + (P no.toNat - P o.toNat) := by
  by_cases ho : o < no
  · have ho' := USize.lt_iff_toNat_lt.mp ho
    have ho1 := USize.toNat_add_one_of_lt ho
    have h1 : (o + 1).toNat < size sp := by omega
    obtain ⟨hnext, hle, hstop⟩ := next_facts sp sx no nx hnx P hP hnxP o ho h1
    have hm := hmono o.toNat (o.toNat + 1) (by omega) (by omega)
    have hcn : cur ≤ toUSize (uget sp (o + 1) h1) := USize.le_iff_toNat_le.mpr (by omega)
    rw [positionsLoop_of_lt sp sx no nx hno hnx base entry o cur out hout ho h1 hcn hle hstop,
      size_positionsLoop (o + 1) _ _ _ (by omega) (by rw [hnext, ho1]), size_positionsSegment,
      hnext, hcur, ho1]
    have := hmono (o.toNat + 1) no.toNat (by omega) (by omega)
    omega
  · have : o.toNat = no.toNat := by
      have : ¬ o.toNat < no.toNat := fun h => ho (USize.lt_iff_toNat_lt.mpr h)
      omega
    rw [positionsLoop_of_not_lt sp sx no nx hno hnx base entry o cur out hout ho, this]
    omega
termination_by no.toNat - o.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

include hP hnxP in
/-- The loop keeps the entries of `out`. -/
theorem uget_positionsLoop_of_lt (o cur : USize) (out : Store μ) (hout : size out = cur.toNat) (j : USize)
    (hj : j.toNat < size (positionsLoop sp sx no nx hno hnx base entry o cur out hout))
    (h : j.toNat < size out) :
    uget (positionsLoop sp sx no nx hno hnx base entry o cur out hout) j hj = uget out j h := by
  by_cases ho : o < no
  · have ho' := USize.lt_iff_toNat_lt.mp ho
    have ho1 := USize.toNat_add_one_of_lt ho
    have h1 : (o + 1).toNat < size sp := by omega
    obtain ⟨hnext, hle, hstop⟩ := next_facts sp sx no nx hnx P hP hnxP o ho h1
    by_cases hcn : cur ≤ toUSize (uget sp (o + 1) h1)
    · have e := positionsLoop_of_lt sp sx no nx hno hnx base entry o cur out hout ho h1 hcn hle hstop
      have hj' := hj
      rw [e] at hj'
      have hseg := size_positionsSegment sx _ hstop entry (base o) cur out hout
      rw [uget_eq_of_eq e j hj hj', uget_positionsLoop_of_lt (o + 1) _ _ _ j hj' (by omega),
        uget_positionsSegment_of_lt _ _ _ _ _ _ _ _ j _ h]
    · exact uget_eq_of_eq
        (positionsLoop_of_not_le sp sx no nx hno hnx base entry o cur out hout ho h1 hcn) j hj h
  · exact uget_eq_of_eq (positionsLoop_of_not_lt sp sx no nx hno hnx base entry o cur out hout ho) j hj h
termination_by no.toNat - o.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

include hP hmono hnxP in
/-- The new position `size out + (k' - P o)` holds `entry (base o') indices[k']`, where `o'` is a
segment from `o` on that holds `k'`: `P o' ≤ k' < P (o' + 1)`. -/
theorem uget_positionsLoop_of_le (o cur : USize) (out : Store μ) (hout : size out = cur.toNat)
    (hoo : o.toNat ≤ no.toNat) (hcur : cur.toNat = P o.toNat) (j : USize)
    (hj : j.toNat < size (positionsLoop sp sx no nx hno hnx base entry o cur out hout))
    (h : size out ≤ j.toNat) (k' : USize) (hk' : k'.toNat < size sx)
    (e : k'.toNat = P o.toNat + (j.toNat - size out)) (o' : USize) (h1 : o.toNat ≤ o'.toNat)
    (h2 : o'.toNat < no.toNat) (h3 : P o'.toNat ≤ k'.toNat) (h4 : k'.toNat < P (o'.toNat + 1)) :
    uget (positionsLoop sp sx no nx hno hnx base entry o cur out hout) j hj =
      entry (base o') (uget sx k' hk') := by
  have ho : o < no := USize.lt_iff_toNat_lt.mpr (by omega)
  have ho' := USize.lt_iff_toNat_lt.mp ho
  have ho1 := USize.toNat_add_one_of_lt ho
  have hs1 : (o + 1).toNat < size sp := by omega
  obtain ⟨hnext, hle, hstop⟩ := next_facts sp sx no nx hnx P hP hnxP o ho hs1
  have hm := hmono o.toNat (o.toNat + 1) (by omega) (by omega)
  have hcn : cur ≤ toUSize (uget sp (o + 1) hs1) := USize.le_iff_toNat_le.mpr (by omega)
  have eq := positionsLoop_of_lt sp sx no nx hno hnx base entry o cur out hout ho hs1 hcn hle hstop
  have hj' := hj
  rw [eq] at hj'
  have hseg := size_positionsSegment sx _ hstop entry (base o) cur out hout
  rw [hnext, hcur] at hseg
  rw [uget_eq_of_eq eq j hj hj']
  by_cases hoo' : o'.toNat = o.toNat
  · have hoe : o' = o := USize.toNat_inj.mp hoo'
    subst hoe
    rw [uget_positionsLoop_of_lt sp sx no nx hno hnx base entry P hP hnxP (o' + 1) _ _ _ j hj'
      (by omega), uget_positionsSegment_of_le _ _ _ _ _ _ _ _ j _ h k' hk' (by omega)]
  · have := hmono (o.toNat + 1) o'.toNat (by omega) (by omega)
    exact uget_positionsLoop_of_le (o + 1) _ _ _ (by omega) (by rw [hnext, ho1]) j hj' (by omega)
      k' hk' (by rw [ho1]; omega) o' (by omega) h2 h3 h4
termination_by no.toNat - o.toNat
decreasing_by
  omega

end Loop

/-! ### On the stores of a pattern -/

/-- `positionsRun` gives a result only when the sizes fit a `USize`. -/
theorem positionsRun_fit {nOuter nnz : Nat} (sp : Store ι) (hp : size sp = nOuter + 1)
    (sx : Store κ) (hx : size sx = nnz) (base : USize → β) (entry : β → κ → μ)
    {r : IndexArray.Storage nnz} (hr : positionsRun sp hp sx hx base entry = some r) :
    PositionsFit nOuter nnz := by
  unfold positionsRun at hr
  split at hr
  · assumption
  · exact absurd hr (by simp)

variable {nOuter nInner : Nat}

/-- Entry `k` of the result of `positionsRun` on the store `sp` of the pointers of `p` (linked by `hlp`)
and a store `sx` of `nnz` indices is `entry (base (outer k)) sx[k]`. Only the pointers need the link:
the entry reads `sx` itself, and `entry_eq_toNat_uget` turns `sx[k]` into `p.indices[k]` where `sx` is
the store of the indices. -/
theorem positionsRun_get (p : CompressedPattern nOuter nInner) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = p.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = p.pointers)
    (base : USize → β) (entry : β → κ → μ) {r : IndexArray.Storage p.nnz}
    (hr : positionsRun sp hp sx hx base entry = some r) (k : Fin p.nnz) :
    r.get k = toNat (entry (base (p.outer k).1.toUSize) (uget sx k.1.toUSize
      (toNat_toUSize_lt_size sx p.nnz k.1 (Nat.le_of_eq hx.symm)
        (positionsRun_fit sp hp sx hx base entry hr).2 k.2))) := by
  have hfit := positionsRun_fit sp hp sx hx base entry hr
  have hno' : (nOuter.toUSize).toNat = nOuter :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_trans (Nat.lt_succ_self _) hfit.1)
  have hnx' : (p.nnz.toUSize).toNat = p.nnz := USize.toNat_toUSize_of_lt _ hfit.2
  -- the pointers as a function of `Nat`, constant from `nOuter` on
  let P : Nat → Nat := fun i => p.pointers[min i nOuter]'(Nat.lt_succ_of_le (Nat.min_le_right _ _))
  have hPi : ∀ i (hi : i ≤ nOuter), P i = p.pointers[i] := fun i hi => by
    simp only [P, Nat.min_eq_left hi]
  unfold positionsRun at hr
  simp only [hfit, ↓reduceDIte] at hr
  split at hr
  · rename_i h
    obtain rfl := Option.some.inj hr
    rw [get_wrap_eq_toNat_uget _ h hfit.2 k]
    have hk := USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hfit.2)
    have ho := USize.toNat_toUSize_of_lt _ (Nat.lt_trans (p.outer k).2
      (Nat.lt_trans (Nat.lt_succ_self _) hfit.1))
    have h1 := p.start_outer_le k
    have h2 := p.lt_stop_outer k
    rw [start_eq, ← hPi _ (by omega)] at h1
    rw [stop_eq, ← hPi _ (by omega)] at h2
    congr 1
    refine uget_positionsLoop_of_le sp sx _ _ _ _ base entry P
      (fun i hi => (toNat_uget_eq_entry hlp i hi).trans (hPi _ (by omega)).symm)
      (fun i j hij _ => p.pointersValid.le_of_le (Fin.le_def.2 (show min i nOuter ≤ min j nOuter by omega)))
      (fun i _ => by simp only [hnx']; exact p.pointersValid.le_nValues _) 0 0 _ _ (Nat.zero_le _) ?_ _ _
      (by rw [size_emptyWithCapacity]; exact Nat.zero_le _) _ _ ?_ _ (Nat.zero_le _) ?_ ?_ ?_
    · rw [USize.toNat_zero, hPi 0 (Nat.zero_le _)]
      exact p.pointersValid.zero.symm
    · rw [size_emptyWithCapacity, USize.toNat_zero, hPi 0 (Nat.zero_le _)]
      have h0 : p.pointers[0] = 0 := p.pointersValid.zero
      omega
    · rw [ho, hno']; exact (p.outer k).2
    · rw [ho, hk]; exact h1
    · rw [ho, hk]; exact h2
  · exact absurd hr (by simp)

/-! ### The arithmetic of the kernels -/

/-- On the stores of the pointers and the indices of `p`, a result of `positionsKernel` is the formula
`outer k * so + indices[k] * si`, if every value is below `bound ≤ USize.size` and `ofNatUSize` is exact
at `μ` below `bound` (`hμ`: `toNat_ofNatUSize_uint32 hb`, `toNat_ofNatUSize_uint64_of_le hb`, and
`fun v _ => toNat_ofNatUSize_nat v _` at `Nat`). The `USize` arithmetic is exact by `USize.toNat_affine_toUSize`. -/
theorem positionsKernel_eq (μ : Type) [IndexInteger μ] (p : CompressedPattern nOuter nInner)
    (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = p.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = p.pointers) (hlx : Quot.mk _ (wrap sx hx) = p.indices)
    {so si bound : Nat} (hb : bound ≤ USize.size)
    (hμ : ∀ v, v < bound → toNat (ofNatUSize v v.toUSize : μ) = v)
    (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound)
    {r : IndexArray.Storage p.nnz}
    (hr : positionsKernel μ sp hp sx hx so.toUSize si.toUSize = some r) :
    (Quot.mk _ r : IndexArray p.nnz) =
      IndexArray.ofFn bound (fun k => (p.outer k).1 * so + p.indices[k] * si) h := by
  unfold positionsKernel at hr
  have hfit := positionsRun_fit sp hp sx hx _ _ hr
  refine Quot.sound fun k => ?_
  rw [IndexArray.Storage.get_ofFn, positionsRun_get p sp hp sx hx hlp _ _ hr k]
  have hi : toNat (uget sx k.1.toUSize
      (toNat_toUSize_lt_size sx p.nnz k.1 (Nat.le_of_eq hx.symm) hfit.2 k.2)) = p.indices[k] :=
    (entry_eq_toNat_uget hlx hfit.2 k).symm
  have hk := h k
  have he : (p.outer k).1.toUSize * so.toUSize + toUSize (uget sx k.1.toUSize
      (toNat_toUSize_lt_size sx p.nnz k.1 (Nat.le_of_eq hx.symm) hfit.2 k.2)) * si.toUSize =
      ((p.outer k).1 * so + p.indices[k] * si).toUSize := by
    rw [toUSize_eq, hi]
    apply USize.toNat_inj.mp
    rw [USize.toNat_affine_toUSize _ _ _ _ (by omega), USize.toNat_toUSize_of_lt _ (by omega)]
  simp only [he]
  rw [USize.toNat_toUSize_of_lt _ (by omega)]
  exact hμ _ hk

/-- On the stores of the pointers and the indices of `p`, a result of `positionsKernelNat` is the formula
`outer k * so + indices[k] * si`. The segment `outer k` is exact as a `USize`, since the number of
pointers fits one (`positionsRun_fit`); the rest of the arithmetic is on `Nat`. -/
theorem positionsKernelNat_eq (p : CompressedPattern nOuter nInner) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = p.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = p.pointers) (hlx : Quot.mk _ (wrap sx hx) = p.indices)
    {so si bound : Nat} (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound)
    {r : IndexArray.Storage p.nnz} (hr : positionsKernelNat sp hp sx hx so si = some r) :
    (Quot.mk _ r : IndexArray p.nnz) =
      IndexArray.ofFn bound (fun k => (p.outer k).1 * so + p.indices[k] * si) h := by
  unfold positionsKernelNat at hr
  have hfit := positionsRun_fit sp hp sx hx _ _ hr
  refine Quot.sound fun k => ?_
  rw [IndexArray.Storage.get_ofFn, positionsRun_get p sp hp sx hx hlp _ _ hr k]
  have hi : toNat (uget sx k.1.toUSize
      (toNat_toUSize_lt_size sx p.nnz k.1 (Nat.le_of_eq hx.symm) hfit.2 k.2)) = p.indices[k] :=
    (entry_eq_toNat_uget hlx hfit.2 k).symm
  have ho : (p.outer k).1.toUSize.toNat = (p.outer k).1 :=
    USize.toNat_toUSize_of_lt _ (by have := (p.outer k).2; have := hfit.1; omega)
  show (p.outer k).1.toUSize.toNat * so + toNat (uget sx k.1.toUSize _) * si = _
  rw [ho, hi]

end CompressedPattern.Internal

end NumLean
