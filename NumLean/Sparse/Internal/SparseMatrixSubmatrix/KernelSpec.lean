module

public import NumLean.Sparse.Internal.SparseMatrixSubmatrix.Kernel
public import NumLean.Sparse.Internal.SparseMatrixSubmatrix.Segments
public import NumLean.Sparse.Internal.Compressed.CountPointersSpec
public import NumLean.Sparse.Internal.Compressed.SegmentLoop
public import NumLean.Sparse.SparseVectorLemmas

/-!
# What the submatrix kernel computes

The kernel of `Kernel.lean` on the stores of the pointers and of the indices of a compressed pattern `p`
(linked by `hlp` and `hlx`), under the fit facts (`nnz` and the sizes below `USize.size`):

* `toNat_get_selectionTable`: the words of a selection are its positions;
* `toNat_get_rankTable`: the words of the rank table are the entries of
  `SparseVector.Pattern.Internal.rank` (`Rank.lean`), through `countPointersKernel_eq`, since
  `countPointersKernel` returns the table under the size facts (`countPointersKernel_selectionTable`);
* `toNat_submatrixSegmentCount`: the count of one segment is the number of its kept positions,
  `(keptInSegment p innerSel o).length` (`Segments.lean`): an inner index `j` is counted when
  `rank[j] < rank[j + 1]`, which is `j ∈ innerSel` (`rank_lt_rank_succ_iff`);
* `toNat_get_submatrixCounts`: counter `o'` is `(keptInSegment p innerSel outerSel[o']).length`;
* `toNat_uget_submatrixPointers`: the output pointer `o'` is the pointer `o'` of
  `CompressedLayout.Internal.submatrixFormula` (`getElem_pointers_submatrixFormula`), where the output entry
  type holds the values up to `nnz` (`hμ`).

* `storeHolds_submatrixFill`, `submatrixFill_eq_formula`: the fill holds, segment by segment in stored order,
  the sources `submatrixSources`, each below `nnz` (`length_submatrixSources_le` bounds their number);
* `submatrixIndices_eq_formula`: the gather through the sources has the new inner indices of `submatrixFormula`
  (`getElem_indices_submatrixFormula`).

The loops are described as folds by `rangeLoop_eq_foldl`, and the counters, written one slot per selected
segment, by `obs_foldl_eq_foldl` (`Internal/Compressed/SegmentLoop.lean`). A store holding a list of values is
`StoreHolds`; the pushes of the fill of one segment are `storeHolds_foldl_ite_push`, over the offsets of the
segment (`keptInSegment_eq_map`), and the segments one after the other are `foldl_append_of_step`.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Internal

open IndexInteger IndexArray.Internal SparseVector.Pattern.Internal

variable {ι κ μ : Type} [IndexInteger ι] [IndexInteger κ] [IndexInteger μ]

/-! ### Two folds -/

/-- A count in a `UInt64`: the fold of `c ↦ if Q t then c + 1 else c` over `t < n` from `c` adds the number
of `t` with `Q t`, if no sum reaches `2 ^ 64`. -/
theorem toNat_foldl_ite_add_one {n : Nat} (Q : Fin n → Prop) [DecidablePred Q] (c : UInt64)
    (hc : c.toNat + n < 2 ^ 64) :
    (Fin.foldl n (fun c t => if Q t then c + 1 else c) c).toNat =
      c.toNat + (Finset.univ.filter Q).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (Finset.univ.filter Q).card =
        (Finset.univ.filter fun t : Fin n => Q t.castSucc).card + if Q (Fin.last n) then 1 else 0 := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    rw [Fin.foldl_succ_last, hsplit]
    have := ih (fun t => Q t.castSucc) (by omega)
    have hle : (Finset.univ.filter fun t : Fin n => Q t.castSucc).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    by_cases h : Q (Fin.last n)
    · simp only [h, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_one]
      rw [this, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [h, ↓reduceIte]
      rw [this]
      omega

/-- The fold that overwrites its state at the step `q` only, with `g q`, ends with `g q`. -/
theorem foldl_ite_eq {α : Type _} {n : Nat} (g : Fin n → α) (q : Nat) (hq : q < n) (a : α) :
    Fin.foldl n (fun acc t => if t.1 = q then g t else acc) a = g ⟨q, hq⟩ := by
  induction n with
  | zero => exact absurd hq (Nat.not_lt_zero _)
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    by_cases h : n = q
    · subst h
      simp only [Fin.val_last, ↓reduceIte]
      rfl
    · have := ih (fun t => g t.castSucc) (by omega)
      simp only [Fin.val_last, h, ↓reduceIte, Fin.val_castSucc] at this ⊢
      exact this

/-! ### The tables -/

/-- The words of a selection are its positions, where the length fits a `USize`. -/
theorem toNat_get_selectionTable {n : Nat} (p : SparseVector.Pattern n) (hn : n < USize.size) (k : Nat)
    (hk : k < (selectionTable p).size) :
    ((selectionTable p).get k hk).toNat = p.indices[k]'(by simpa [selectionTable] using hk) :=
  IndexArray.toNat_get_toBuffer64Wrapping p.indices ⟨k, _⟩
    (Nat.lt_of_lt_of_le (p.bounded _) (Nat.le_trans (Nat.le_of_lt hn) USize.size_le))

/-- Under the size facts, `countPointersKernel` on the words of `p` at `UInt64` returns the rank table: the
same two passes. -/
theorem countPointersKernel_selectionTable {n : Nat} (p : SparseVector.Pattern n) (hfit : CountFit n p.nnz) :
    countPointersKernel (ι := UInt64) UInt64 (selectionTable p) p.indices.size_toBuffer64Wrapping n =
      some (wrap (ι := UInt64) (rankTable p _ rfl hfit).1 (rankTable p _ rfl hfit).2) := by
  unfold countPointersKernel
  rw [dite_eq_left_of_eq_true (eq_true hfit)]
  exact dite_eq_left_of_eq_true (eq_true (rankTable p _ rfl hfit).2)

/-- The words of the rank table of `p` are the entries of `rank p`. -/
theorem toNat_get_rankTable {n : Nat} (p : SparseVector.Pattern n) (words : Buffer UInt64)
    (hwords : words = selectionTable p) (hfit : CountFit n p.nnz) (j : Nat) (hj : j < n + 1) :
    ((rankTable p words hwords hfit).1.get j (by rw [(rankTable p words hwords hfit).2]; exact hj)).toNat =
      (rank p)[j] := by
  subst hwords
  have hn64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hfit.1 USize.size_le
  have hlk : Quot.mk _ (wrap (ι := UInt64) (selectionTable p) p.indices.size_toBuffer64Wrapping) =
      p.indices :=
    IndexArray.ofBuffer64_toBuffer64Wrapping p.indices fun i => Nat.lt_trans (p.bounded i) hn64
  have hμ : ∀ v, v < p.nnz + 1 → toNat (ofNatUSize v v.toUSize : UInt64) = v :=
    fun v hv => toNat_ofNatUSize_uint64_of_le (bound := p.nnz + 1) (by have := hfit.2; omega) v hv
  have e := countPointersKernel_eq UInt64 p.indices _ _ hlk n p.bounded hμ
    (countPointersKernel_selectionTable p hfit)
  have ej := congrArg (fun x : IndexArray (n + 1) => x[(⟨j, hj⟩ : Fin (n + 1))]) e
  rw [IndexArray.getElem_ofFn] at ej
  refine ej.trans ?_
  change _ = (CompressedPattern.countPointers n p.indices p.bounded)[(⟨j, hj⟩ : Fin (n + 1))]
  rw [CompressedPattern.getElem_countPointers]

/-! ### The count of one segment -/

variable {nOuter nInner : Nat}

/-- The kept positions of the segment `o`, counted by their offset `t` from the start of the segment. -/
theorem length_keptInSegment (p : CompressedPattern nOuter nInner) (innerSel : SparseVector.Pattern nInner)
    (o : Fin nOuter) :
    (keptInSegment p innerSel o).length =
      (Finset.univ.filter fun t : Fin (p.stop o - p.start o) =>
        p.indices[p.start o + t.1]'(by have := p.stop_le_nnz o; omega) ∈ innerSel).card := by
  change (SparseVector.Internal.keptPositions p.nnz _).length = _
  rw [SparseVector.Internal.length_keptPositions]
  have hs := p.stop_le_nnz o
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
  have hs := p.stop_le_nnz o
  have hU : USize.size ≤ 2 ^ 64 := USize.size_le
  rw [toNat_foldl_ite_add_one _ 0 (by simp only [UInt64.toNat_zero]; omega), UInt64.toNat_zero, Nat.zero_add,
    length_keptInSegment]
  congr 1
  refine Finset.filter_congr fun t _ => ?_
  -- the stored position `start o + t` and its inner index `j`
  have hK : (start.toNat + t.1).toUSize.toNat = p.start o + t.1 := by
    rw [hstart, toNat_toUSize_of_lt _ (by omega)]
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
    rw [Buffer.uget_eq_get]
    exact hranks u.toNat _
  have hjn := hj _ hKs
  have hj1 : (toUSize (uget sx (start.toNat + t.1).toUSize hKs) + 1).toNat =
      p.indices[p.start o + t.1]'(by omega) + 1 := by
    rw [USize.toNat_add_one_of_lt hjn, hjt]
  rw [UInt64.lt_iff_toNat_lt, hread, hread]
  simp only [hjt, hj1]
  exact rank_lt_rank_succ_iff ⟨_, hjb⟩

/-! ### The counts of the selected segments -/

/-- Reading a slot of a buffer after a write: the written word at the written slot, the old word elsewhere. -/
theorem get_uset_eq_ite (b : Buffer UInt64) (u : USize) (v : UInt64)
    (h : u.toNat < b.size) (q : Nat) (hq : q < (b.uset u v h).size) :
    (b.uset u v h).get q hq = if u.toNat = q then v else b.get q (by simpa using hq) := by
  simp only [Buffer.uset_eq_set]
  by_cases e : u.toNat = q
  · subst e
    simp
  · simp only [e, ↓reduceIte]
    exact Buffer.get_set_ne _ _ _ _ _ (Ne.symm e) _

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
    rw [UInt64.toNat_toUSize, Buffer.uget_eq_get]
    have := hrow t.1 t.2
    simp only [ht] at this ⊢
    rw [this]
    have hlt : outerSel.indices[t.1]'t.2 < USize.size := by have := nseg.toNat_lt_size; omega
    exact Nat.mod_eq_of_lt hlt
  have ho : (⟨(rows.uget u hu).toUSize.toNat, hnseg' ▸ USize.lt_iff_toNat_lt.mp hos⟩ : Fin nOuter) =
      outerSel[t] := Fin.ext (hseg.trans (SparseVector.Pattern.val_getElem outerSel t).symm)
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
    ⟨Buffer.replicate outerSel.nnz 0, Buffer.size_replicate _ _⟩
  refine (congrArg (fun s : { c : Buffer UInt64 // c.size = outerSel.nnz } =>
    (s.1.get o'.1 (by rw [s.2]; exact o'.2)).toNat) hloop).trans ?_
  refine (obs_foldl_eq_foldl _ (fun s : { c : Buffer UInt64 // c.size = outerSel.nnz } =>
    (s.1.get o'.1 (by rw [s.2]; exact o'.2)).toNat) (fun t => t.1)
    (fun t _ => (keptInSegment p innerSel outerSel[t]).length) o'.1 (fun t s => ?_) _).trans
    (foldl_ite_eq _ o'.1 o'.2 _)
  have hU : ((0 : USize).toNat + t.1).toUSize.toNat = t.1 := by
    rw [USize.toNat_zero, Nat.zero_add, toNat_toUSize_of_lt _ (by have := no.toNat_lt_size; omega)]
  dsimp only
  rw [get_uset_eq_ite, hU]
  by_cases e : t.1 = o'.1
  · simp only [eq_true e, ↓reduceIte]
    exact toNat_submatrixSegmentCount_selected p outerSel innerSel hlp hlx hnnz hnInner rows hrs hrow ranks hks
      hranks nseg ni nx hnseg' hnx' hrows hni hj _ _ t hU _ _ _
  · simp only [eq_false e, ↓reduceIte]

/-! ### The stores of the fill -/

section Fill

/-- The store `s` holds the values `l`: it has `l.length` entries and entry `i` has the value `l[i]`. -/
def StoreHolds {ι : Type} [IndexInteger ι] (s : Store ι) (l : List Nat) : Prop :=
  size s = l.length ∧
    ∀ (i : Nat) (hi : i < l.length) (hu : i.toUSize.toNat < size s), toNat (uget s i.toUSize hu) = l[i]

/-- An empty store holds no values. -/
theorem storeHolds_emptyWithCapacity {ι : Type} [IndexInteger ι] (c : Nat) :
    StoreHolds (emptyWithCapacity (ι := ι) c) [] :=
  ⟨size_emptyWithCapacity c, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- Pushing `x` appends its value, while the length fits a `USize`. -/
theorem StoreHolds.push {ι : Type} [IndexInteger ι] {s : Store ι} {l : List Nat} (h : StoreHolds s l)
    (x : ι) (hl : l.length + 1 < USize.size) : StoreHolds (push s x) (l ++ [toNat x]) := by
  refine ⟨by rw [size_push, h.1, List.length_append, List.length_singleton], fun i hi hu => ?_⟩
  rw [List.length_append, List.length_singleton] at hi
  have hiu : i.toUSize.toNat = i := toNat_toUSize_of_lt _ (by omega)
  by_cases hil : i < l.length
  · rw [toNat_uget_push_lt _ _ _ hu (by rw [hiu, h.1]; exact hil), h.2 i hil, List.getElem_append_left hil]
  · have e : i = l.length := by omega
    rw [toNat_uget_push_size _ _ _ hu (by rw [hiu, h.1]; exact e)]
    simp [e]

/-- **Pushes at the counted steps.** The fold that pushes `y t` to a buffer at the steps with `Q t` appends the
values of the pushed words, while the length fits a `USize`. -/
theorem storeHolds_foldl_ite_push {n : Nat} (Q : Fin n → Prop) [DecidablePred Q] (y : Fin n → UInt64)
    (b : Buffer UInt64) (lb : List Nat) (hb : StoreHolds (ι := UInt64) b lb)
    (hnb : lb.length + ((List.finRange n).filter fun t => decide (Q t)).length < USize.size) :
    StoreHolds (ι := UInt64) (Fin.foldl n (fun (s : Buffer UInt64) t => if Q t then s.push (y t) else s) b)
      (lb ++ ((List.finRange n).filter fun t => decide (Q t)).map fun t => (y t).toNat) := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    have hf : ((List.finRange (n + 1)).filter fun t => decide (Q t)) =
        ((List.finRange n).filter fun t => decide (Q t.castSucc)).map Fin.castSucc ++
          if Q (Fin.last n) then [Fin.last n] else [] := by
      rw [List.finRange_succ_last, List.filter_append, List.filter_map]
      by_cases h : Q (Fin.last n) <;> simp [h, Function.comp_def]
    rw [hf] at hnb ⊢
    have hlen : ∀ l : List (Fin n), (l.map Fin.castSucc).length = l.length := fun l => List.length_map _
    have h2 := ih (fun t => Q t.castSucc) (fun t => y t.castSucc)
      (by rw [List.length_append, hlen] at hnb; omega)
    rw [Fin.foldl_succ_last]
    by_cases h : Q (Fin.last n)
    · simp only [h, ↓reduceIte, List.map_append, List.map_map, List.map_cons, List.map_nil,
        ← List.append_assoc] at h2 hnb ⊢
      rw [List.length_append, hlen, List.length_singleton] at hnb
      exact StoreHolds.push (ι := UInt64) h2 (y (Fin.last n)) (by rw [List.length_append, List.length_map]; omega)
    · simp only [h, ↓reduceIte, List.map_map, List.append_nil] at h2 ⊢
      exact h2

/-- **A fold that appends a list per step.** If every step `F t` takes a state of the list `l` to a state of
`l ++ L t` while the length stays at most `B`, the fold of the steps takes a state of `l` to a state of
`l ++ (finRange n).flatMap L`. -/
theorem foldl_append_of_step {σ α : Type _} {n : Nat} (F : Fin n → σ → σ) (L : Fin n → List α)
    (P : σ → List α → Prop) (B : Nat)
    (hF : ∀ (t : Fin n) (s : σ) (l : List α), (l ++ L t).length ≤ B → P s l → P (F t s) (l ++ L t))
    (s : σ) (l : List α) (h : P s l) (hB : (l ++ (List.finRange n).flatMap L).length ≤ B) :
    P (Fin.foldl n (fun s t => F t s) s) (l ++ (List.finRange n).flatMap L) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Fin.foldl_succ_last, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
      List.flatMap_singleton, ← List.append_assoc]
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton,
      ← List.append_assoc] at hB
    refine hF (Fin.last n) _ _ hB ?_
    exact ih (fun t => F t.castSucc) (fun t => L t.castSucc) (fun t s l => hF t.castSucc s l)
      (by simp only [List.length_append] at hB ⊢; omega)

/-- `storeHolds_foldl_ite_push` with the appended list named (`hKb`), so that the fold is found from the
goal. -/
theorem storeHolds_foldl_ite_push_of_eq {n : Nat} (Q : Fin n → Prop) [DecidablePred Q] (y : Fin n → UInt64)
    (b : Buffer UInt64) (lb Kb : List Nat)
    (hKb : (((List.finRange n).filter fun t => decide (Q t)).map fun t => (y t).toNat) = Kb)
    (hb : StoreHolds (ι := UInt64) b lb) (hnb : lb.length + Kb.length < USize.size) :
    StoreHolds (ι := UInt64) (Fin.foldl n (fun (s : Buffer UInt64) t => if Q t then s.push (y t) else s) b)
      (lb ++ Kb) := by
  subst hKb
  rw [List.length_map] at hnb
  exact storeHolds_foldl_ite_push Q y b lb hb hnb

/-- The kept positions of the segment `o`, as the offsets `t` from its start whose inner index is selected. -/
theorem keptInSegment_eq_map (p : CompressedPattern nOuter nInner) (innerSel : SparseVector.Pattern nInner)
    (o : Fin nOuter) :
    keptInSegment p innerSel o =
      ((List.finRange (p.stop o - p.start o)).filter fun t =>
          decide (p.indices[p.start o + t.1]'(by have := p.stop_le_nnz o; omega) ∈ innerSel)).map
        fun t => (⟨p.start o + t.1, by have := p.stop_le_nnz o; omega⟩ : Fin p.nnz) := by
  have hs := p.stop_le_nnz o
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

/-- Two filters of one list mapped: equal where the tests agree on the list and the maps agree on the kept
entries. -/
theorem map_filter_congr {α β : Type _} {l : List α} {P Q : α → Bool} {f g : α → β}
    (hPQ : ∀ t ∈ l, P t = Q t) (hfg : ∀ t ∈ l, Q t = true → f t = g t) :
    (l.filter P).map f = (l.filter Q).map g := by
  rw [List.filter_congr hPQ]
  exact List.map_congr_left fun t ht => hfg t (List.mem_filter.1 ht).1 (List.mem_filter.1 ht).2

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
    rw [Buffer.uget_eq_get]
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
`submatrixSegmentFill` appends the kept positions of the segment, while the length fits a `USize`. -/
theorem storeHolds_submatrixSegmentFill (p : CompressedPattern nOuter nInner)
    (innerSel : SparseVector.Pattern nInner) {sx : Store κ} {hx : size sx = p.nnz}
    (hlx : Quot.mk _ (wrap sx hx) = p.indices) (hnInner : nInner < USize.size)
    (ranks : Buffer UInt64) (hks : ranks.size = nInner + 1)
    (hranks : ∀ (j : Nat) (hj : j < nInner + 1),
      (ranks.get j (by rw [hks]; exact hj)).toNat = (rank innerSel)[j])
    (ni : USize) (hni : ni.toNat < ranks.size)
    (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni)
    (o : Fin nOuter) (start stop : USize) (hstart : start.toNat = p.start o)
    (hstop' : stop.toNat = p.stop o) (hstop : stop.toNat ≤ size sx)
    (b : Buffer UInt64) (lb : List Nat) (hb : StoreHolds (ι := UInt64) b lb)
    (hnb : lb.length + (keptInSegment p innerSel o).length < USize.size) :
    StoreHolds (ι := UInt64) (submatrixSegmentFill sx ranks ni hni hj stop hstop start b)
      (lb ++ (keptInSegment p innerSel o).map Fin.val) := by
  rw [rangeLoop_eq_foldl stop (fun k s => submatrixSegmentFill sx ranks ni hni hj stop hstop k s)
    (segmentFillStep sx ranks ni hni hj stop hstop) (fun k s => by rw [submatrixSegmentFill]; rfl)
    start (n := p.stop o - p.start o) (by rw [hstart, hstop']) b]
  have hs := p.stop_le_nnz o
  simp only [segmentFillStep]
  -- the stored position `start o + t` read at the step `t`
  have hK : ∀ t : Nat, t < p.stop o - p.start o → (start.toNat + t).toUSize.toNat = p.start o + t :=
    fun t ht => by rw [hstart, toNat_toUSize_of_lt _ (by have := stop.toNat_lt_size; omega)]
  refine storeHolds_foldl_ite_push_of_eq _ _ b lb _ ?_ hb ?_
  · rw [keptInSegment_eq_map, List.map_map]
    refine map_filter_congr (fun t _ => ?_) (fun t _ _ => ?_)
    · refine decide_eq_decide.mpr
        ((kept_read p innerSel hlx hnInner ranks hks hranks ni hj _ _ _ _).1.trans ?_)
      simp only [hK t t.2]
    · simp only [Function.comp_apply, USize.toNat_toUInt64]
      exact hK t t.2
  · rw [List.length_map]; exact hnb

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
theorem storeHolds_submatrixFill (p : CompressedPattern nOuter nInner)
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
    StoreHolds (ι := UInt64) (submatrixFill sp sx rows ranks nseg ni nx no hnseg hrows hno hni hj hnx cap)
      ((submatrixSources p outerSel innerSel).map Fin.val) := by
  have hloop := rangeLoop_eq_foldl no
    (fun o' s => submatrixFillLoop sp sx rows ranks nseg ni nx no hnseg hrows hno hni hj hnx o' s) _
    (fun o' s => by rw [submatrixFillLoop]) 0 (n := outerSel.nnz) (by rw [hm]; rfl)
    (Buffer.emptyWithCapacity cap)
  have e : submatrixFill sp sx rows ranks nseg ni nx no hnseg hrows hno hni hj hnx cap = _ := hloop
  rw [e]
  refine foldl_append_of_step (P := fun (s : Buffer UInt64) (l : List (Fin p.nnz)) =>
      StoreHolds (ι := UInt64) s (l.map Fin.val))
    (L := fun t => keptInSegment p innerSel outerSel[t]) (B := p.nnz) _ ?_ _ []
    (storeHolds_emptyWithCapacity (ι := UInt64) cap) (length_submatrixSources_le p outerSel innerSel)
  intro t s l hl h
  have hU : ((0 : USize).toNat + t.1).toUSize.toNat = t.1 := by
    rw [USize.toNat_zero, Nat.zero_add, toNat_toUSize_of_lt _ (by have := no.toNat_lt_size; omega)]
  rw [List.length_append] at hl
  simp only [List.map_append]
  obtain ⟨hstart, hstop'⟩ := selected_segment_bounds p outerSel hlp hnnz rows hrs hrow nseg nx hnseg' hnx'
    hrows _ _ t hU _ _
  exact storeHolds_submatrixSegmentFill p innerSel hlx hnInner ranks hks hranks ni hni hj outerSel[t] _ _
    hstart hstop' _ s _ h (by rw [List.length_map]; omega)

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

/-- A sum over the segments before `o'` is a sum over `range o'`. -/
theorem sum_filter_castSucc_lt {m : Nat} (f : Fin m → Nat) (o' : Fin (m + 1)) :
    ∑ o'' : Fin m with o''.castSucc < o', f o'' =
      ∑ i ∈ Finset.range o'.1, (if h : i < m then f ⟨i, h⟩ else 0) := by
  have ho := o'.2
  rw [Finset.sum_filter]
  calc ∑ o'' : Fin m, (if o''.castSucc < o' then f o'' else 0)
      = ∑ o'' : Fin m, (fun i => if i < o'.1 then (if h : i < m then f ⟨i, h⟩ else 0) else 0) o''.1 :=
        Finset.sum_congr rfl fun o'' _ => by simp [Fin.lt_def, o''.2]
    _ = ∑ i ∈ Finset.range m, (if i < o'.1 then (if h : i < m then f ⟨i, h⟩ else 0) else 0) :=
        Fin.sum_univ_eq_sum_range (fun i => if i < o'.1 then (if h : i < m then f ⟨i, h⟩ else 0) else 0) m
    _ = _ := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega

end CompressedPattern.Internal

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {nOuter nInner : Nat} {μ : Type} [IndexInteger μ]

/-- The pointer pass appends one entry per counter to the first pointer. -/
theorem size_submatrixPointers (counts : Buffer UInt64) (m : USize) (hm : m.toNat ≤ counts.size) (cap : Nat) :
    size (submatrixPointers μ counts m hm cap) = m.toNat + 1 := by
  rw [submatrixPointers, size_prefixLoop, size_push, size_emptyWithCapacity]
  simp only [USize.toNat_zero]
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
  rw [getElem_pointers_submatrixFormula, sum_filter_castSucc_lt]
  let C : Nat → Nat := fun i =>
    if h : i < outerSel.nnz then (keptInSegment L.pattern innerSel outerSel[(⟨i, h⟩ : Fin _)]).length else 0
  have hC : ∀ (i : Nat) (hi : i < m.toNat), (counts.get i (by omega)).toNat = C i := by
    intro i hi
    simp only [C, show i < outerSel.nnz by omega, ↓reduceDIte]
    exact hcounts ⟨i, by omega⟩
  have hiu : o'.1.toUSize.toNat = o'.1 := toNat_toUSize_of_lt _ (by have := m.toNat_lt_size; omega)
  have hsize0 : size (push (emptyWithCapacity (ι := μ) cap) (ofNatUSize 0 0)) = 1 := by
    rw [size_push, size_emptyWithCapacity]
  have htot : (0 : USize).toNat + ∑ i ∈ Finset.Ico (0 : USize).toNat m.toNat, C i ≤ L.pattern.nnz := by
    rw [USize.toNat_zero, Nat.zero_add, ← Finset.range_eq_Ico, hm']
    refine le_of_eq_of_le ?_ (sum_length_keptInSegment_le L.pattern outerSel innerSel)
    rw [← Fin.sum_univ_eq_sum_range C outerSel.nnz]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [C, i.2, ↓reduceDIte]
  rcases Nat.eq_zero_or_pos o'.1 with hi0 | hi0
  · rw [uget_prefixLoop_of_lt counts m hm 0 0 _ (submatrixPointers μ counts m hm cap) rfl _ _
      (by rw [hsize0, hiu]; omega), uget_push]
    simp only [size_emptyWithCapacity, Nat.not_lt_zero, ↓reduceDIte]
    have h0 := hμ 0 (Nat.succ_pos _)
    have e0 : (0 : Nat).toUSize = 0 := rfl
    rw [e0] at h0
    rw [h0, hi0, Finset.range_zero, Finset.sum_empty]
  · rw [toNat_uget_prefixLoop_of_le counts m hm C hC L.pattern.nnz hnnz hμ 0 0 _ (Nat.zero_le _) htot
      (submatrixPointers μ counts m hm cap) rfl _ _ (by rw [hsize0, hiu]; omega), hsize0, hiu, USize.toNat_zero,
      Nat.zero_add, show 0 + (o'.1 - 1) + 1 = o'.1 by omega, ← Finset.range_eq_Ico]

/-- **The sources against the formula.** Under the hypotheses of `storeHolds_submatrixFill`, on the layout `L`:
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
  obtain ⟨hs2, he2⟩ := storeHolds_submatrixFill L.pattern outerSel innerSel hlp hlx hnnz
    hnInner rows hrs hrow ranks hks hranks nseg ni nx no hnseg' hnx' hnseg hrows hno hni hj hnx hm cap
  rw [List.length_map] at hs2
  refine ⟨hs2, fun t ht hu => ?_⟩
  have := he2 t (by rw [List.length_map]; exact ht) hu
  rw [List.getElem_map] at this
  have hv : (b.uget t.toUSize hu).toNat = ((submatrixSources L.pattern outerSel innerSel)[t]).1 := this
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
  have hsel : innerSel.nnz < USize.size := Nat.lt_of_le_of_lt innerSel.nnz_le hnInner
  have hle := SparseVector.Pattern.Internal.rank_le_nnz innerSel _
    (CompressedPattern.Internal.indices_lt_succ L.pattern (submatrixSources L.pattern outerSel innerSel)[t.1])
  generalize hr : ranks.uget (toUSize (uget sx _ hk)) h0 = r at h2 ⊢
  have h2' : r.toNat = (SparseVector.Pattern.Internal.rank innerSel)[L.pattern.indices[
      (submatrixSources L.pattern outerSel innerSel)[t.1]]]'(CompressedPattern.Internal.indices_lt_succ _ _) := h2
  have hv : r.toUSize.toNat = r.toNat := by
    rw [UInt64.toNat_toUSize]
    exact Nat.mod_eq_of_lt (show r.toNat < USize.size by rw [h2']; omega)
  have e : r.toUSize.toNat.toUSize = r.toUSize :=
    USize.toNat_inj.mp (toNat_toUSize_of_lt _ r.toUSize.toNat_lt_size)
  have := hμ r.toUSize.toNat (by rw [hv, h2']; omega)
  rw [e] at this
  rw [this, hv, h2']

end CompressedLayout.Internal

end NumLean
