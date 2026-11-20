module

public import NumLean.Sparse.Internal.SparseMatrixSubmatrix.Kernel
public import NumLean.Sparse.Internal.SparseMatrixSubmatrix.Segments
public import NumLean.Mathlib.Data.Fintype.BigOperators
public import NumLean.Mathlib.Data.List.Filter
public import NumLean.Tensor.Internal.CountOffsetsSpec
public import NumLean.Tensor.Internal.Compressed.SegmentLoop
public import NumLean.Sparse.SparseVectorLemmas

/-!
# What the submatrix kernel computes

The kernel of `Kernel.lean` on the stores of the pointers and of the indices of a compressed pattern `p`
(linked by `hlp` and `hlx`), under the fit facts (`nnz` and the sizes below `USize.size`):

* `toNat_get_selectionTable`: the words of a selection are its positions;
* `toNat_get_rankTable`: the words of the rank table are the entries of
  `SparseVector.Pattern.Internal.rank` (`Rank.lean`), through `countOffsetsKernel_eq`, since
  `countOffsetsKernel` returns the table under the size facts (`countOffsetsKernel_selectionTable`);
* `toNat_submatrixSegmentCount`: the count of one segment is the number of its kept positions,
  `(keptInSegment p innerSel o).length` (`Segments.lean`): an inner index `j` is counted when
  `rank[j] < rank[j + 1]`, which is `j ∈ innerSel` (`rank_lt_rank_succ_iff`);
* `toNat_get_submatrixCounts`: counter `o'` is `(keptInSegment p innerSel outerSel[o']).length`;
* `toNat_uget_submatrixPointers`: the output pointer `o'` is the pointer `o'` of
  `CompressedLayout.Internal.submatrixFormula` (`getElem_pointers_submatrixFormula`), where the output entry
  type holds the values up to `nnz` (`hμ`).

* `toList_submatrixFill`, `submatrixFill_eq_formula`: the fill holds, segment by segment in stored order,
  the sources `submatrixSources`, each below `nnz` (`length_submatrixSources_le` bounds their number);
* `submatrixIndices_eq_formula`: the gather through the sources has the new inner indices of `submatrixFormula`
  (`getElem_indices_submatrixFormula`).

The loops are described as folds by `rangeLoop_eq_foldl`, and the counters, written one slot per selected
segment, by `Fin.obs_foldl_eq_foldl` (`Mathlib/Data/Fin/Foldl.lean`). A store holding a list of values is
`IndexInteger.toList s = l`; the pushes of the fill of one segment are `toList_foldl_ite_push`, over the offsets of the
segment (`keptInSegment_eq_map`), and the segments one after the other are `Fin.foldl_append_of_step`.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Internal

open IndexInteger IndexArray.Internal Tensor.Internal SparseVector.Pattern.Internal
open NumLean.Tensor.Lemmas

variable {ι κ μ : Type} [IndexInteger ι] [IndexInteger κ] [IndexInteger μ]

/-! ### Two folds -/

/-! ### The tables -/

/-- The words of a selection are its positions, where the length fits a `USize`. -/
theorem toNat_get_selectionTable {n : Nat} (p : SparseVector.Pattern n) (hn : n < USize.size) (k : Nat)
    (hk : k < (selectionTable p).size) :
    ((selectionTable p).get k hk).toNat = p.indices[k]'(by simpa [selectionTable] using hk) :=
  IndexArray.Lemmas.toNat_get_toBuffer64Wrapping p.indices ⟨k, _⟩
    (Nat.lt_of_lt_of_le (p.bounded _) (Nat.le_trans (Nat.le_of_lt hn) USize.size_le))

/-- Under the size facts, `countOffsetsKernel` on the words of `p` at `UInt64` returns the rank table: the
same two passes. -/
theorem countOffsetsKernel_selectionTable {n : Nat} (p : SparseVector.Pattern n) (hfit : CountFit n p.nnz) :
    countOffsetsKernel (ι := UInt64) UInt64 (selectionTable p) (IndexArray.Lemmas.size_toBuffer64Wrapping p.indices) n =
      some (wrap (ι := UInt64) (rankTable p _ rfl hfit).1 (rankTable p _ rfl hfit).2) := by
  unfold countOffsetsKernel
  rw [dite_eq_left_of_eq_true (eq_true hfit)]
  exact dite_eq_left_of_eq_true (eq_true (rankTable p _ rfl hfit).2)

/-- The words of the rank table of `p` are the entries of `rank p`. -/
theorem toNat_get_rankTable {n : Nat} (p : SparseVector.Pattern n) (words : Buffer UInt64)
    (hwords : words = selectionTable p) (hfit : CountFit n p.nnz) (j : Nat) (hj : j < n + 1) :
    ((rankTable p words hwords hfit).1.get j (by rw [(rankTable p words hwords hfit).2]; exact hj)).toNat =
      (rank p)[j] := by
  subst hwords
  have hn64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hfit.1 USize.size_le
  have hlk : Quot.mk _ (wrap (ι := UInt64) (selectionTable p) (IndexArray.Lemmas.size_toBuffer64Wrapping p.indices)) =
      p.indices :=
    IndexArray.Lemmas.ofBuffer_toBuffer64Wrapping p.indices fun i => Nat.lt_trans (p.bounded i) hn64
  have hμ : ∀ v, v < p.nnz + 1 → toNat (ofNatUSize v v.toUSize : UInt64) = v :=
    fun v hv => toNat_ofNatUSize_uint64_of_le (bound := p.nnz + 1) (by have := hfit.2; omega) v hv
  have e := countOffsetsKernel_eq UInt64 p.indices _ _ hlk n p.bounded hμ
    (countOffsetsKernel_selectionTable p hfit)
  have ej := congrArg (fun x : IndexArray (n + 1) => x[(⟨j, hj⟩ : Fin (n + 1))]) e
  rw [IndexArray.Lemmas.getElem_ofFn] at ej
  refine ej.trans ?_
  change _ = (Tensor.countOffsets n p.indices p.bounded)[(⟨j, hj⟩ : Fin (n + 1))]
  rw [Tensor.Lemmas.getElem_countOffsets]

/-! ### The count of one segment -/

variable {nOuter nInner : Nat}

/-- The kept positions of the segment `o`, counted by their offset `t` from the start of the segment. -/
theorem length_keptInSegment (p : CompressedPattern nOuter nInner) (innerSel : SparseVector.Pattern nInner)
    (o : Fin nOuter) :
    (keptInSegment p innerSel o).length =
      (Finset.univ.filter fun t : Fin (p.stop o - p.start o) =>
        p.indices[p.start o + t.1]'(by have := CompressedPattern.Lemmas.stop_le_nnz p o; omega) ∈ innerSel).card := by
  change (SparseVector.Internal.keptPositions p.nnz _).length = _
  rw [SparseVector.Internal.length_keptPositions]
  have hs := CompressedPattern.Lemmas.stop_le_nnz p o
  refine (Finset.card_bij (fun t _ => (⟨p.start o + t.1, by omega⟩ : Fin p.nnz)) ?_ ?_ ?_).symm
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ht ⊢
    exact ⟨by omega, by omega, ht⟩
  · intro t _ t' _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    refine ⟨⟨k.1 - p.start o, by omega⟩, ?_, Fin.ext (by simp only; omega)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have e : p.start o + (k.1 - p.start o) = k.1 := by omega
    simp only [e]
    exact h3

/-- **The count of one segment.** From the start `p.start o` to the end `p.stop o` of the segment `o`, on the
store `sx` of the indices of `p` (linked by `hlx`) and a table `ranks` with the words of `rank innerSel`
(`hranks`), `submatrixSegmentCount` from `0` is the number of the kept positions of the segment. -/
theorem toNat_submatrixSegmentCount (p : CompressedPattern nOuter nInner)
    (innerSel : SparseVector.Pattern nInner) {sx : Store κ} {hx : size sx = p.nnz}
    (hlx : Quot.mk _ (wrap sx hx) = p.indices) (hnnz : p.nnz < USize.size) (hnInner : nInner < USize.size)
    (ranks : Buffer UInt64) (hrs : ranks.size = nInner + 1)
    (hranks : ∀ (j : Nat) (hj : j < nInner + 1),
      (ranks.get j (by rw [hrs]; exact hj)).toNat = (rank innerSel)[j])
    (ni : USize) (hni : ni.toNat < ranks.size)
    (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni)
    (o : Fin nOuter) (start stop : USize) (hstart : start.toNat = p.start o)
    (hstop' : stop.toNat = p.stop o) (hstop : stop.toNat ≤ size sx) :
    (submatrixSegmentCount sx ranks ni hni hj stop hstop start 0).toNat =
      (keptInSegment p innerSel o).length := by
  rw [rangeLoop_eq_foldl stop (fun k c => submatrixSegmentCount sx ranks ni hni hj stop hstop k c) _
    (fun k c => by rw [submatrixSegmentCount]) start (n := p.stop o - p.start o) (by rw [hstart, hstop']) 0]
  have hs := CompressedPattern.Lemmas.stop_le_nnz p o
  have hU : USize.size ≤ 2 ^ 64 := USize.size_le
  rw [UInt64.toNat_foldl_ite_add_one _ 0 (by simp only [UInt64.toNat_zero]; omega), UInt64.toNat_zero, Nat.zero_add,
    length_keptInSegment]
  congr 1
  refine Finset.filter_congr fun t _ => ?_
  -- the stored position `start o + t` and its inner index `j`
  have hK : (start.toNat + t.1).toUSize.toNat = p.start o + t.1 := by
    rw [hstart, USize.toNat_toUSize_of_lt _ (by omega)]
  have hKs : (start.toNat + t.1).toUSize.toNat < size sx := by rw [hK, hx]; omega
  have he : toNat (uget sx (start.toNat + t.1).toUSize hKs) =
      p.indices[p.start o + t.1]'(by omega) := by
    rw [toNat_uget_eq_entry hlx _ hKs]
    exact congrArg (entry p.indices) (Fin.ext hK)
  have hjb : p.indices[p.start o + t.1]'(by omega) < nInner := p.bounded _
  have hjt : (toUSize (uget sx (start.toNat + t.1).toUSize hKs)).toNat =
      p.indices[p.start o + t.1]'(by omega) := by
    rw [toNat_toUSize _ (by rw [he]; omega), he]
  -- the words of `ranks` read at a `USize` position
  have hread : ∀ (u : USize) (h : u.toNat < ranks.size),
      (ranks.uget u h).toNat = (rank innerSel)[u.toNat]'(by rw [← hrs]; exact h) := by
    intro u h
    rw [Buffer.Lemmas.uget_eq_get]
    exact hranks u.toNat _
  have hjn := hj _ hKs
  have hj1 : (toUSize (uget sx (start.toNat + t.1).toUSize hKs) + 1).toNat =
      p.indices[p.start o + t.1]'(by omega) + 1 := by
    rw [USize.toNat_add_one_of_lt hjn, hjt]
  rw [UInt64.lt_iff_toNat_lt, hread, hread]
  simp only [hjt, hj1]
  exact rank_lt_rank_succ_iff ⟨_, hjb⟩

/-! ### The counts of the selected segments -/

/-- The selected segment `t`, read at the position `u = t` of the table `rows` of the positions of `outerSel`
(`hrow`): the start `sp[o]` and the clamped end `min sp[o + 1] nx` of the segment `o := rows[u]` are those of
`outerSel[t]`. -/
theorem selected_segment_bounds (p : CompressedPattern nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) {sp : Store ι} {hp : size sp = nOuter + 1}
    (hlp : Quot.mk _ (wrap sp hp) = p.pointers) (hnnz : p.nnz < USize.size)
    (rows : Buffer UInt64) (hrs : rows.size = outerSel.nnz)
    (hrow : ∀ (o' : Nat) (h : o' < outerSel.nnz),
      (rows.get o' (by rw [hrs]; exact h)).toNat = outerSel.indices[o'])
    (nseg nx : USize) (hnseg' : nseg.toNat = nOuter) (hnx' : nx.toNat = p.nnz)
    (hrows : ∀ (o' : USize) (h : o'.toNat < rows.size), (rows.uget o' h).toUSize < nseg)
    (u : USize) (hu : u.toNat < rows.size) (t : Fin outerSel.nnz) (ht : u.toNat = t.1)
    (h0 : (rows.uget u hu).toUSize.toNat < size sp) (h1 : ((rows.uget u hu).toUSize + 1).toNat < size sp) :
    (toUSize (uget sp (rows.uget u hu).toUSize h0)).toNat = p.start outerSel[t] ∧
      (if toUSize (uget sp ((rows.uget u hu).toUSize + 1) h1) ≤ nx then
        toUSize (uget sp ((rows.uget u hu).toUSize + 1) h1) else nx).toNat = p.stop outerSel[t] := by
  have hos := hrows u hu
  have hb : outerSel.indices[t.1]'t.2 < nOuter := outerSel.bounded t
  have hseg : (rows.uget u hu).toUSize.toNat = outerSel.indices[t.1]'t.2 := by
    rw [UInt64.toNat_toUSize, Buffer.Lemmas.uget_eq_get]
    have := hrow t.1 t.2
    simp only [ht] at this ⊢
    rw [this]
    have hlt : outerSel.indices[t.1]'t.2 < USize.size := by have := nseg.toNat_lt_size; omega
    exact Nat.mod_eq_of_lt hlt
  have ho : (⟨(rows.uget u hu).toUSize.toNat, hnseg' ▸ USize.lt_iff_toNat_lt.mp hos⟩ : Fin nOuter) =
      outerSel[t] := Fin.ext (hseg.trans (SparseVector.Lemmas.Pattern.val_getElem outerSel t).symm)
  have hstart := toNat_toUSize_uget_pointers p hlp hnnz _ h0
  have hstop' := toNat_min_toUSize_uget_pointers p hlp hnseg' hnx' hos h1
  rw [ho] at hstop'
  refine ⟨?_, hstop'⟩
  rw [hstart, ← ho]
  rfl

/-- The count of the selected segment `t`, read at the position `u = t` of the table `rows` of the
positions of `outerSel` (`hrow`): the number of the kept positions of the segment `outerSel[t]`. -/
theorem toNat_submatrixSegmentCount_selected (p : CompressedPattern nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner)
    {sp : Store ι} {hp : size sp = nOuter + 1} {sx : Store κ} {hx : size sx = p.nnz}
    (hlp : Quot.mk _ (wrap sp hp) = p.pointers) (hlx : Quot.mk _ (wrap sx hx) = p.indices)
    (hnnz : p.nnz < USize.size) (hnInner : nInner < USize.size)
    (rows : Buffer UInt64) (hrs : rows.size = outerSel.nnz)
    (hrow : ∀ (o' : Nat) (h : o' < outerSel.nnz),
      (rows.get o' (by rw [hrs]; exact h)).toNat = outerSel.indices[o'])
    (ranks : Buffer UInt64) (hks : ranks.size = nInner + 1)
    (hranks : ∀ (j : Nat) (hj : j < nInner + 1),
      (ranks.get j (by rw [hks]; exact hj)).toNat = (rank innerSel)[j])
    (nseg ni nx : USize) (hnseg' : nseg.toNat = nOuter) (hnx' : nx.toNat = p.nnz)
    (hrows : ∀ (o' : USize) (h : o'.toNat < rows.size), (rows.uget o' h).toUSize < nseg)
    (hni : ni.toNat < ranks.size)
    (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni)
    (u : USize) (hu : u.toNat < rows.size) (t : Fin outerSel.nnz) (ht : u.toNat = t.1)
    (h0 : (rows.uget u hu).toUSize.toNat < size sp) (h1 : ((rows.uget u hu).toUSize + 1).toNat < size sp)
    (hstop : (if toUSize (uget sp ((rows.uget u hu).toUSize + 1) h1) ≤ nx then
      toUSize (uget sp ((rows.uget u hu).toUSize + 1) h1) else nx).toNat ≤ size sx) :
    (submatrixSegmentCount sx ranks ni hni hj
        (if toUSize (uget sp ((rows.uget u hu).toUSize + 1) h1) ≤ nx then
          toUSize (uget sp ((rows.uget u hu).toUSize + 1) h1) else nx) hstop
        (toUSize (uget sp (rows.uget u hu).toUSize h0)) 0).toNat =
      (keptInSegment p innerSel outerSel[t]).length := by
  obtain ⟨hstart, hstop'⟩ := selected_segment_bounds p outerSel hlp hnnz rows hrs hrow nseg nx hnseg' hnx'
    hrows u hu t ht h0 h1
  exact toNat_submatrixSegmentCount p innerSel hlx hnnz hnInner ranks hks hranks ni hni hj outerSel[t] _ _
    hstart hstop' hstop

/-- **The counts of the selected segments.** On the stores of the pointers and of the indices of `p` (linked by
`hlp` and `hlx`), with the table `rows` of the positions of `outerSel` (`hrow`) and the table `ranks` of the
words of `rank innerSel` (`hranks`), counter `o'` of `submatrixCounts` is the number of the kept positions of
the segment `outerSel[o']`. The proofs of the bounds are any proofs. -/
theorem toNat_get_submatrixCounts (p : CompressedPattern nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner)
    {sp : Store ι} {hp : size sp = nOuter + 1} {sx : Store κ} {hx : size sx = p.nnz}
    (hlp : Quot.mk _ (wrap sp hp) = p.pointers) (hlx : Quot.mk _ (wrap sx hx) = p.indices)
    (hnnz : p.nnz < USize.size) (hnInner : nInner < USize.size)
    (rows : Buffer UInt64) (hrs : rows.size = outerSel.nnz)
    (hrow : ∀ (o' : Nat) (h : o' < outerSel.nnz),
      (rows.get o' (by rw [hrs]; exact h)).toNat = outerSel.indices[o'])
    (ranks : Buffer UInt64) (hks : ranks.size = nInner + 1)
    (hranks : ∀ (j : Nat) (hj : j < nInner + 1),
      (ranks.get j (by rw [hks]; exact hj)).toNat = (rank innerSel)[j])
    (nseg ni nx no : USize) (hnseg' : nseg.toNat = nOuter) (hnx' : nx.toNat = p.nnz)
    (hnseg : nseg.toNat < size sp)
    (hrows : ∀ (o' : USize) (h : o'.toNat < rows.size), (rows.uget o' h).toUSize < nseg)
    (hno : no.toNat ≤ rows.size) (hni : ni.toNat < ranks.size)
    (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni) (hnx : nx.toNat ≤ size sx)
    (hm : no.toNat = outerSel.nnz) (c : { c : Buffer UInt64 // c.size = outerSel.nnz })
    (hc : submatrixCounts sp sx rows ranks nseg ni nx no hnseg hrows hno hni hj hnx outerSel.nnz hm = c)
    (o' : Fin outerSel.nnz) :
    (c.1.get o'.1 (by rw [c.2]; exact o'.2)).toNat = (keptInSegment p innerSel outerSel[o']).length := by
  subst hc
  have hloop := rangeLoop_eq_foldl no
    (fun o'' s => submatrixCountLoop sp sx rows ranks nseg ni nx no hnseg hrows hno hni hj hnx
      outerSel.nnz hm o'' s) _
    (fun o'' s => by rw [submatrixCountLoop]) 0 (n := outerSel.nnz) (by rw [hm]; rfl)
    ⟨Buffer.replicate outerSel.nnz 0, Buffer.Lemmas.size_replicate _ _⟩
  refine (congrArg (fun s : { c : Buffer UInt64 // c.size = outerSel.nnz } =>
    (s.1.get o'.1 (by rw [s.2]; exact o'.2)).toNat) hloop).trans ?_
  refine (Fin.obs_foldl_eq_foldl _ (fun s : { c : Buffer UInt64 // c.size = outerSel.nnz } =>
    (s.1.get o'.1 (by rw [s.2]; exact o'.2)).toNat) (fun t => t.1)
    (fun t _ => (keptInSegment p innerSel outerSel[t]).length) o'.1 (fun t s => ?_) _).trans
    (Fin.foldl_ite_eq _ o'.1 o'.2 _)
  have hU : ((0 : USize).toNat + t.1).toUSize.toNat = t.1 := by
    rw [USize.toNat_zero, Nat.zero_add, USize.toNat_toUSize_of_lt _ (by have := no.toNat_lt_size; omega)]
  dsimp only
  rw [Buffer.Lemmas.get_uset_eq_ite, hU]
  by_cases e : t.1 = o'.1
  · simp only [eq_true e, ↓reduceIte]
    exact toNat_submatrixSegmentCount_selected p outerSel innerSel hlp hlx hnnz hnInner rows hrs hrow ranks hks
      hranks nseg ni nx hnseg' hnx' hrows hni hj _ _ t hU _ _ _
  · simp only [eq_false e, ↓reduceIte]

/-! ### The stores of the fill -/

section Fill

/-- The kept positions of the segment `o`, as the offsets `t` from its start whose inner index is selected. -/
theorem keptInSegment_eq_map (p : CompressedPattern nOuter nInner) (innerSel : SparseVector.Pattern nInner)
    (o : Fin nOuter) :
    keptInSegment p innerSel o =
      ((List.finRange (p.stop o - p.start o)).filter fun t =>
          decide (p.indices[p.start o + t.1]'(by have := CompressedPattern.Lemmas.stop_le_nnz p o; omega) ∈ innerSel)).map
        fun t => (⟨p.start o + t.1, by have := CompressedPattern.Lemmas.stop_le_nnz p o; omega⟩ : Fin p.nnz) := by
  have hs := CompressedPattern.Lemmas.stop_le_nnz p o
  refine (pairwise_keptInSegment p innerSel o).eq_of_mem_iff ?_ fun k => ?_
  · refine List.Pairwise.map _ (fun a b h => ?_) ((List.pairwise_lt_finRange _).filter _)
    exact Fin.lt_def.2 (by have := Fin.lt_def.1 h; simp only; omega)
  · rw [mem_keptInSegment_iff, List.mem_map]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨k.1 - p.start o, by omega⟩, ?_, Fin.ext (by simp only; omega)⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      have e : p.start o + (k.1 - p.start o) = k.1 := by omega
      simp only [e]
      exact h3
    · rintro ⟨t, ht, rfl⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ht
      exact ⟨Nat.le_add_right _ _, by simp only; omega, ht⟩

/-- One step of `submatrixSegmentFill` at the position `k < stop`. -/
def segmentFillStep (sx : Store κ) (ranks : Buffer UInt64) (ni : USize) (hni : ni.toNat < ranks.size)
    (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni) (stop : USize)
    (hstop : stop.toNat ≤ size sx) (k : USize) (hk : k < stop) (s : Buffer UInt64) : Buffer UInt64 :=
  have hks : k.toNat < size sx := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
  have hjn := hj k hks
  have h0 : (toUSize (uget sx k hks)).toNat < ranks.size :=
    Nat.lt_trans (USize.lt_iff_toNat_lt.mp hjn) hni
  have h1 : (toUSize (uget sx k hks) + 1).toNat < ranks.size := by
    have := USize.lt_iff_toNat_lt.mp hjn
    rw [USize.toNat_add_one_of_lt hjn]; omega
  if ranks.uget (toUSize (uget sx k hks)) h0 < ranks.uget (toUSize (uget sx k hks) + 1) h1 then
    s.push k.toUInt64
  else s

/-- The read of a stored position `K` by the fill and the count: the test `ranks[j] < ranks[j + 1]` at its
inner index `j` is the selection of `j`, and `ranks[j]` is the rank of `j`. -/
theorem kept_read (p : CompressedPattern nOuter nInner) (innerSel : SparseVector.Pattern nInner)
    {sx : Store κ} {hx : size sx = p.nnz} (hlx : Quot.mk _ (wrap sx hx) = p.indices)
    (hnInner : nInner < USize.size) (ranks : Buffer UInt64) (hks : ranks.size = nInner + 1)
    (hranks : ∀ (j : Nat) (hj : j < nInner + 1),
      (ranks.get j (by rw [hks]; exact hj)).toNat = (rank innerSel)[j])
    (ni : USize) (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni)
    (K : USize) (hKs : K.toNat < size sx) (h0 : (toUSize (uget sx K hKs)).toNat < ranks.size)
    (h1 : (toUSize (uget sx K hKs) + 1).toNat < ranks.size) :
    (ranks.uget (toUSize (uget sx K hKs)) h0 < ranks.uget (toUSize (uget sx K hKs) + 1) h1 ↔
        p.indices[K.toNat]'(hx ▸ hKs) ∈ innerSel) ∧
      (ranks.uget (toUSize (uget sx K hKs)) h0).toNat =
        (rank innerSel)[p.indices[K.toNat]'(hx ▸ hKs)]'(Nat.lt_succ_of_lt (p.bounded _)) := by
  have he : toNat (uget sx K hKs) = p.indices[K.toNat]'(hx ▸ hKs) := toNat_uget_eq_entry hlx _ hKs
  have hjb : p.indices[K.toNat]'(hx ▸ hKs) < nInner := p.bounded _
  have hjt : (toUSize (uget sx K hKs)).toNat = p.indices[K.toNat]'(hx ▸ hKs) := by
    rw [toNat_toUSize _ (by rw [he]; omega), he]
  have hread : ∀ (u : USize) (h : u.toNat < ranks.size),
      (ranks.uget u h).toNat = (rank innerSel)[u.toNat]'(by rw [← hks]; exact h) := by
    intro u h
    rw [Buffer.Lemmas.uget_eq_get]
    exact hranks u.toNat _
  have hjn := hj K hKs
  have hj1 : (toUSize (uget sx K hKs) + 1).toNat = p.indices[K.toNat]'(hx ▸ hKs) + 1 := by
    rw [USize.toNat_add_one_of_lt hjn, hjt]
  refine ⟨?_, ?_⟩
  · rw [UInt64.lt_iff_toNat_lt, hread, hread]
    simp only [hjt, hj1]
    exact rank_lt_rank_succ_iff ⟨_, hjb⟩
  · rw [hread]
    simp only [hjt]

/-- **The fill of one segment.** From the start `p.start o` to the end `p.stop o` of the segment `o`, on the
store `sx` of the indices of `p` (linked by `hlx`) and the table `ranks` of the words of `rank innerSel`,
`submatrixSegmentFill` appends the kept positions of the segment. -/
theorem toList_submatrixSegmentFill (p : CompressedPattern nOuter nInner)
    (innerSel : SparseVector.Pattern nInner) {sx : Store κ} {hx : size sx = p.nnz}
    (hlx : Quot.mk _ (wrap sx hx) = p.indices) (hnInner : nInner < USize.size)
    (ranks : Buffer UInt64) (hks : ranks.size = nInner + 1)
    (hranks : ∀ (j : Nat) (hj : j < nInner + 1),
      (ranks.get j (by rw [hks]; exact hj)).toNat = (rank innerSel)[j])
    (ni : USize) (hni : ni.toNat < ranks.size)
    (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni)
    (o : Fin nOuter) (start stop : USize) (hstart : start.toNat = p.start o)
    (hstop' : stop.toNat = p.stop o) (hstop : stop.toNat ≤ size sx)
    (b : Buffer UInt64) (lb : List Nat) (hb : toList (ι := UInt64) b = lb) :
    toList (ι := UInt64) (submatrixSegmentFill sx ranks ni hni hj stop hstop start b) =
      lb ++ (keptInSegment p innerSel o).map Fin.val := by
  rw [rangeLoop_eq_foldl stop (fun k s => submatrixSegmentFill sx ranks ni hni hj stop hstop k s)
    (segmentFillStep sx ranks ni hni hj stop hstop) (fun k s => by rw [submatrixSegmentFill]; rfl)
    start (n := p.stop o - p.start o) (by rw [hstart, hstop']) b]
  have hs := CompressedPattern.Lemmas.stop_le_nnz p o
  simp only [segmentFillStep]
  -- the stored position `start o + t` read at the step `t`
  have hK : ∀ t : Nat, t < p.stop o - p.start o → (start.toNat + t).toUSize.toNat = p.start o + t :=
    fun t ht => by rw [hstart, USize.toNat_toUSize_of_lt _ (by have := stop.toNat_lt_size; omega)]
  subst hb
  refine toList_foldl_ite_push_of_eq (ι := UInt64) _ _ b _ ?_
  rw [keptInSegment_eq_map, List.map_map]
  refine List.map_filter_congr (fun t _ => ?_) (fun t _ _ => ?_)
  · refine decide_eq_decide.mpr
      ((kept_read p innerSel hlx hnInner ranks hks hranks ni hj _ _ _ _).1.trans ?_)
    simp only [hK t t.2]
  · simp only [Function.comp_apply]
    exact hK t t.2

/-- The sources of the submatrix are at most the stored positions: they are distinct, since their linear
positions increase (`pairwise_map_submatrixSources`). -/
theorem length_submatrixSources_le (p : CompressedPattern nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner) :
    (submatrixSources p outerSel innerSel).length ≤ p.nnz := by
  have hnd : (submatrixSources p outerSel innerSel).Nodup :=
    pairwise_map_submatrixSources.of_map _ fun _ _ h e => by subst e; exact Nat.lt_irrefl _ h
  simpa using hnd.length_le_card

/-- **The fill of the selected segments.** On the stores of the pointers and of the indices of `p` (linked by
`hlp` and `hlx`), with the table `rows` of the positions of `outerSel` (`hrow`) and the table `ranks` of the
words of `rank innerSel` (`hranks`), `submatrixFill` holds the sources of the submatrix, segment by segment in
stored order. The proofs of the bounds are any proofs. -/
theorem toList_submatrixFill (p : CompressedPattern nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner)
    {sp : Store ι} {hp : size sp = nOuter + 1} {sx : Store κ} {hx : size sx = p.nnz}
    (hlp : Quot.mk _ (wrap sp hp) = p.pointers) (hlx : Quot.mk _ (wrap sx hx) = p.indices)
    (hnnz : p.nnz < USize.size) (hnInner : nInner < USize.size)
    (rows : Buffer UInt64) (hrs : rows.size = outerSel.nnz)
    (hrow : ∀ (o' : Nat) (h : o' < outerSel.nnz),
      (rows.get o' (by rw [hrs]; exact h)).toNat = outerSel.indices[o'])
    (ranks : Buffer UInt64) (hks : ranks.size = nInner + 1)
    (hranks : ∀ (j : Nat) (hj : j < nInner + 1),
      (ranks.get j (by rw [hks]; exact hj)).toNat = (rank innerSel)[j])
    (nseg ni nx no : USize) (hnseg' : nseg.toNat = nOuter) (hnx' : nx.toNat = p.nnz)
    (hnseg : nseg.toNat < size sp)
    (hrows : ∀ (o' : USize) (h : o'.toNat < rows.size), (rows.uget o' h).toUSize < nseg)
    (hno : no.toNat ≤ rows.size) (hni : ni.toNat < ranks.size)
    (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni) (hnx : nx.toNat ≤ size sx)
    (hm : no.toNat = outerSel.nnz) (cap : Nat) :
    toList (ι := UInt64) (submatrixFill sp sx rows ranks nseg ni nx no hnseg hrows hno hni hj hnx cap) =
      (submatrixSources p outerSel innerSel).map Fin.val := by
  have hloop := rangeLoop_eq_foldl no
    (fun o' s => submatrixFillLoop sp sx rows ranks nseg ni nx no hnseg hrows hno hni hj hnx o' s) _
    (fun o' s => by rw [submatrixFillLoop]) 0 (n := outerSel.nnz) (by rw [hm]; rfl)
    (Buffer.emptyWithCapacity cap)
  have e : submatrixFill sp sx rows ranks nseg ni nx no hnseg hrows hno hni hj hnx cap = _ := hloop
  rw [e]
  refine Fin.foldl_append_of_step (P := fun (s : Buffer UInt64) (l : List (Fin p.nnz)) =>
      toList (ι := UInt64) s = l.map Fin.val)
    (L := fun t => keptInSegment p innerSel outerSel[t]) (B := p.nnz) _ ?_ _ []
    (toList_emptyWithCapacity (ι := UInt64) cap) (length_submatrixSources_le p outerSel innerSel)
  intro t s l _ h
  have hU : ((0 : USize).toNat + t.1).toUSize.toNat = t.1 := by
    rw [USize.toNat_zero, Nat.zero_add, USize.toNat_toUSize_of_lt _ (by have := no.toNat_lt_size; omega)]
  simp only [List.map_append]
  obtain ⟨hstart, hstop'⟩ := selected_segment_bounds p outerSel hlp hnnz rows hrs hrow nseg nx hnseg' hnx'
    hrows _ _ t hU _ _
  exact toList_submatrixSegmentFill p innerSel hlx hnInner ranks hks hranks ni hni hj outerSel[t] _ _
    hstart hstop' _ s _ h

end Fill

/-! ### The pointers -/

/-- The kept positions of all selected segments are at most the stored positions
(`length_submatrixSources_le`). -/
theorem sum_length_keptInSegment_le (p : CompressedPattern nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner) :
    ∑ o' : Fin outerSel.nnz, (keptInSegment p innerSel outerSel[o']).length ≤ p.nnz := by
  have := length_submatrixSources_le p outerSel innerSel
  rw [submatrixSources, List.length_flatMap] at this
  rw [Fin.sum_univ_def]
  exact this

end CompressedPattern.Internal

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal Tensor.Internal
open NumLean.Tensor.Lemmas

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {nOuter nInner : Nat} {μ : Type} [IndexInteger μ]

/-- The pointer pass appends one entry per counter to the first pointer. -/
theorem size_submatrixPointers (counts : Buffer UInt64) (m : USize) (hm : m.toNat ≤ counts.size) (cap : Nat) :
    size (submatrixPointers μ counts m hm cap) = m.toNat + 1 := by
  have := congrArg List.length (toList_prefixLoop (μ := μ) counts m hm 0
    (push (emptyWithCapacity (ι := μ) cap) (ofNatUSize 0 0)) (by rw [size_push, size_emptyWithCapacity]; rfl))
  simp only [length_toList, List.length_append, List.length_map, List.length_range, size_push,
    size_emptyWithCapacity] at this
  rw [submatrixPointers, this]
  omega

/-- **The pointers of the submatrix.** From counters `o'` equal to the numbers of the kept positions of the
segments `outerSel[o']` (`hcounts`, which `toNat_get_submatrixCounts` gives), the output pointer `o'` of
`submatrixPointers` is the pointer `o'` of `submatrixFormula L outerSel innerSel`, where `μ` holds the values up
to `nnz` (`hμ`). -/
theorem toNat_uget_submatrixPointers [Zero X] (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner)
    (counts : Buffer UInt64) (m : USize) (hm' : m.toNat = outerSel.nnz) (hm : m.toNat ≤ counts.size)
    (hcounts : ∀ o' : Fin outerSel.nnz,
      (counts.get o'.1 (by omega)).toNat = (keptInSegment L.pattern innerSel outerSel[o']).length)
    (hnnz : L.pattern.nnz < USize.size)
    (hμ : ∀ v, v < L.pattern.nnz + 1 → toNat (ofNatUSize v v.toUSize : μ) = v) (cap : Nat)
    (o' : Fin (outerSel.nnz + 1)) (ho' : o'.1.toUSize.toNat < size (submatrixPointers μ counts m hm cap)) :
    toNat (uget (submatrixPointers μ counts m hm cap) o'.1.toUSize ho') =
      (submatrixFormula L outerSel innerSel).pattern.pointers[o'] := by
  rw [getElem_pointers_submatrixFormula, Fin.sum_filter_castSucc_lt]
  let C : Nat → Nat := fun i =>
    if h : i < outerSel.nnz then (keptInSegment L.pattern innerSel outerSel[(⟨i, h⟩ : Fin _)]).length else 0
  have hC : ∀ (i : Nat) (hi : i < m.toNat), (counts.get i (by omega)).toNat = C i := by
    intro i hi
    simp only [C, show i < outerSel.nnz by omega, ↓reduceDIte]
    exact hcounts ⟨i, by omega⟩
  have hiu : o'.1.toUSize.toNat = o'.1 := USize.toNat_toUSize_of_lt _ (by have := m.toNat_lt_size; omega)
  have htot : ∑ i ∈ Finset.range m.toNat, C i ≤ L.pattern.nnz := by
    rw [hm']
    refine le_of_eq_of_le ?_ (sum_length_keptInSegment_le L.pattern outerSel innerSel)
    rw [← Fin.sum_univ_eq_sum_range C outerSel.nnz]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [C, i.2, ↓reduceDIte]
  have h0 : toNat (ofNatUSize 0 0 : μ) = 0 := hμ 0 (Nat.succ_pos _)
  -- the pointers are the running totals of the counters
  have hL : toList (submatrixPointers μ counts m hm cap) = _ :=
    toList_prefixLoop_of_le counts m hm C hC L.pattern.nnz hnnz hμ htot
      (push (emptyWithCapacity (ι := μ) cap) (ofNatUSize 0 0)) (by rw [size_push, size_emptyWithCapacity]; rfl)
      (by rw [toList_push, toList_emptyWithCapacity, h0, List.nil_append])
  rw [← getElem_toList, List.getElem_of_eq hL, List.getElem_map, List.getElem_range, hiu]

/-- **The sources against the formula.** Under the hypotheses of `toList_submatrixFill`, on the layout `L`:
the buffer of the sources has one entry per source, entry `t` the source `t` (`submatrixSources`), so below
`L.pattern.nnz`. -/
theorem submatrixFill_eq_formula (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner)
    {ι κ : Type} [IndexInteger ι] [IndexInteger κ]
    {sp : Store ι} {hp : size sp = nOuter + 1} {sx : Store κ} {hx : size sx = L.pattern.nnz}
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hnnz : L.pattern.nnz < USize.size) (hnInner : nInner < USize.size)
    (rows : Buffer UInt64) (hrs : rows.size = outerSel.nnz)
    (hrow : ∀ (o' : Nat) (h : o' < outerSel.nnz),
      (rows.get o' (by rw [hrs]; exact h)).toNat = outerSel.indices[o'])
    (ranks : Buffer UInt64) (hks : ranks.size = nInner + 1)
    (hranks : ∀ (j : Nat) (hj : j < nInner + 1),
      (ranks.get j (by rw [hks]; exact hj)).toNat = (SparseVector.Pattern.Internal.rank innerSel)[j])
    (nseg ni nx no : USize) (hnseg' : nseg.toNat = nOuter) (hnx' : nx.toNat = L.pattern.nnz)
    (hnseg : nseg.toNat < size sp)
    (hrows : ∀ (o' : USize) (h : o'.toNat < rows.size), (rows.uget o' h).toUSize < nseg)
    (hno : no.toNat ≤ rows.size) (hni : ni.toNat < ranks.size)
    (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni) (hnx : nx.toNat ≤ size sx)
    (hm : no.toNat = outerSel.nnz) (cap : Nat) :
    let b := submatrixFill sp sx rows ranks nseg ni nx no hnseg hrows hno hni hj hnx cap
    b.size = (submatrixSources L.pattern outerSel innerSel).length ∧
      (∀ (t : Nat) (ht : t < (submatrixSources L.pattern outerSel innerSel).length)
        (hu : t.toUSize.toNat < b.size),
        (b.uget t.toUSize hu).toNat = ((submatrixSources L.pattern outerSel innerSel)[t]).1 ∧
          (b.uget t.toUSize hu).toNat < L.pattern.nnz) := by
  intro b
  have hL : toList (ι := UInt64) b = (submatrixSources L.pattern outerSel innerSel).map Fin.val :=
    toList_submatrixFill L.pattern outerSel innerSel hlp hlx hnnz
    hnInner rows hrs hrow ranks hks hranks nseg ni nx no hnseg' hnx' hnseg hrows hno hni hj hnx hm cap
  have hs2 : b.size = (submatrixSources L.pattern outerSel innerSel).length := by
    have := length_toList (ι := UInt64) b
    rw [hL, List.length_map] at this
    exact this.symm
  refine ⟨hs2, fun t ht hu => ?_⟩
  have htu : t.toUSize.toNat = t :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_lt_of_le ht ((length_submatrixSources_le L.pattern outerSel innerSel).trans_lt hnnz).le)
  have hv : (b.uget t.toUSize hu).toNat = ((submatrixSources L.pattern outerSel innerSel)[t]).1 := by
    have hget := getElem_toList (ι := UInt64) b t.toUSize hu
    have h1 : t.toUSize.toNat < (toList (ι := UInt64) b).length := by rw [length_toList]; exact hu
    have e2 : (toList (ι := UInt64) b)[t.toUSize.toNat]'h1 =
        ((submatrixSources L.pattern outerSel innerSel)[t]).1 := by
      rw [List.getElem_of_eq hL h1, List.getElem_map]
      simp only [htu]
    exact hget.symm.trans e2
  exact ⟨hv, by rw [hv]; exact ((submatrixSources L.pattern outerSel innerSel)[t]).2⟩

/-- **The new inner indices against the formula.** From a buffer `b` of the sources of the submatrix (`hbs`,
`hbe`, which `submatrixFill_eq_formula` gives) and the table `ranks` of the words of `rank innerSel`, the gather
`submatrixIndices` has `nnz` entries of the formula, entry `t` its inner index `t`
(`getElem_indices_submatrixFormula`). `μ` holds the ranks (`hμ`). -/
theorem submatrixIndices_eq_formula [Zero X] (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner)
    {κ : Type} [IndexInteger κ] {sx : Store κ} {hx : size sx = L.pattern.nnz}
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) (hnnz : L.pattern.nnz < USize.size)
    (hnInner : nInner < USize.size) (ranks : Buffer UInt64) (hks : ranks.size = nInner + 1)
    (hranks : ∀ (j : Nat) (hj : j < nInner + 1),
      (ranks.get j (by rw [hks]; exact hj)).toNat = (SparseVector.Pattern.Internal.rank innerSel)[j])
    (ni : USize) (hni : ni.toNat < ranks.size)
    (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni) (nx : USize)
    (hnx : nx.toNat ≤ size sx) (b : Buffer UInt64)
    (hbs : b.size = (submatrixSources L.pattern outerSel innerSel).length)
    (hbe : ∀ (t : Nat) (ht : t < (submatrixSources L.pattern outerSel innerSel).length)
      (hu : t.toUSize.toNat < b.size),
      (b.uget t.toUSize hu).toNat = ((submatrixSources L.pattern outerSel innerSel)[t]).1)
    (hs : ∀ (t : USize) (ht : t.toNat < b.size), (b.uget t ht).toUSize < nx)
    (hμ : ∀ v, v < innerSel.nnz + 1 → toNat (ofNatUSize v v.toUSize : μ) = v) :
    size (submatrixIndices μ sx ranks ni hni hj nx hnx b hs) =
        (submatrixFormula L outerSel innerSel).pattern.nnz ∧
      ∀ (t : Fin (submatrixFormula L outerSel innerSel).pattern.nnz)
        (ht : t.1.toUSize.toNat < size (submatrixIndices μ sx ranks ni hni hj nx hnx b hs)),
        toNat (uget (submatrixIndices μ sx ranks ni hni hj nx hnx b hs) t.1.toUSize ht) =
          (submatrixFormula L outerSel innerSel).pattern.indices[t] := by
  have hsize : size (submatrixIndices μ sx ranks ni hni hj nx hnx b hs) = b.size := size_ofUFn _ _
  refine ⟨hsize.trans (hbs.trans (nnz_submatrixFormula L outerSel innerSel).symm), fun t ht => ?_⟩
  have htl : t.1 < (submatrixSources L.pattern outerSel innerSel).length :=
    nnz_submatrixFormula L outerSel innerSel ▸ t.2
  have hu : t.1.toUSize.toNat < b.size := hsize ▸ ht
  rw [getElem_indices_submatrixFormula]
  unfold submatrixIndices
  rw [uget_ofUFn _ _ _ hu]
  dsimp only
  -- the source `K` of the entry `t` and the rank of its inner index
  have hK : (b.uget t.1.toUSize hu).toUSize.toNat = ((submatrixSources L.pattern outerSel innerSel)[t.1]).1 := by
    rw [UInt64.toNat_toUSize, hbe t.1 htl hu]
    exact Nat.mod_eq_of_lt (Nat.lt_trans ((submatrixSources L.pattern outerSel innerSel)[t.1]).2 hnnz)
  have hk : (b.uget t.1.toUSize hu).toUSize.toNat < size sx :=
    Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp (hs _ hu)) hnx
  have hjn := hj _ hk
  have h0 : (toUSize (uget sx _ hk)).toNat < ranks.size := Nat.lt_trans (USize.lt_iff_toNat_lt.mp hjn) hni
  have h1 : (toUSize (uget sx _ hk) + 1).toNat < ranks.size := by
    have := USize.lt_iff_toNat_lt.mp hjn
    rw [USize.toNat_add_one_of_lt hjn]; omega
  obtain ⟨-, h2⟩ := kept_read L.pattern innerSel hlx hnInner ranks hks hranks ni hj _ hk h0 h1
  simp only [hK] at h2
  have hsel : innerSel.nnz < USize.size := Nat.lt_of_le_of_lt (SparseVector.Lemmas.Pattern.nnz_le innerSel) hnInner
  have hle := SparseVector.Pattern.Internal.rank_le_nnz innerSel _
    (CompressedPattern.Internal.indices_lt_succ L.pattern (submatrixSources L.pattern outerSel innerSel)[t.1])
  generalize hr : ranks.uget (toUSize (uget sx _ hk)) h0 = r at h2 ⊢
  have h2' : r.toNat = (SparseVector.Pattern.Internal.rank innerSel)[L.pattern.indices[
      (submatrixSources L.pattern outerSel innerSel)[t.1]]]'(CompressedPattern.Internal.indices_lt_succ _ _) := h2
  have hv : r.toUSize.toNat = r.toNat := by
    rw [UInt64.toNat_toUSize]
    exact Nat.mod_eq_of_lt (show r.toNat < USize.size by rw [h2']; omega)
  have e : r.toUSize.toNat.toUSize = r.toUSize :=
    USize.toNat_inj.mp (USize.toNat_toUSize_of_lt _ r.toUSize.toNat_lt_size)
  have := hμ r.toUSize.toNat (by rw [hv, h2']; omega)
  rw [e] at this
  rw [this, hv, h2']

end CompressedLayout.Internal

end NumLean
