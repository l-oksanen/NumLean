module

public import NumLean.Sparse.Internal.SparseMatrixSymmetry.Kernels
public import NumLean.Sparse.Internal.SparseMatrixProduct.KernelsSpec

/-!
# What the mirrored-entry fold computes

On the stores of the pointers and of the indices of a square layout `L` (linked by `hlp` and `hlx`), a
result of `mirrorFoldKernel` with the values of `L` is
`L.foldStored init fun acc o j v => f acc v (L.get j o)` (`mirrorFoldKernel_eq`): the fold over the stored
entries, segment by segment and in stored order, of the stored value with the entry across the
diagonal. The statement is exact for every `Y` and every `f`, with no laws.

The proof follows that of the row kernel of the products (`getElem_segmentProductKernel`):

* `mirrorFoldLoop` from the start `pointers[0]` is the `Fin.foldl` over the segments of its body, at the
  start `p.start o` and the end `p.stop o` of each segment (`segmentLoop_eq_foldl`);
* `mirrorSegmentLoop` from `p.start o` to `p.stop o` is the `Fin.foldl` of its steps over the
  `segmentLength o` stored positions (`rangeLoop_eq_foldl`), those of `foldSegment`
  (`mirrorSegmentLoop_eq_foldSegment`);
* the mirrored read at the answer `r` of the search is `L.get j o` (`mirrorRead_eq`): `r` is the
  position that `L.pattern.find j o` finds, or `nnz` (`toNat_searchSegment_of_lt`).
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Zero R]
  {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {n : Nat}

/-- A result of `mirrorFoldKernel` has passed the size test: the pointers and the stored entries fit a
`USize`. -/
theorem fit_of_mirrorFoldKernel_eq_some {Y : Type} {nnz : Nat} (sp : Store ι) (hp : size sp = n + 1)
    (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < n)
    (vals : Tensor R (Fin nnz)) (init : Y) (f : Y → R → R → Y) {y : Y}
    (hy : mirrorFoldKernel sp hp sx hx hb vals init f = some y) :
    n + 1 < USize.size ∧ nnz < USize.size := by
  unfold mirrorFoldKernel at hy
  split at hy
  · assumption
  · cases hy

/-- The mirrored read: at the answer `r` of a search for the inner index `b` in the segment `a` (the
position that `L.pattern.find a b` finds, or `nnz = nx`), the value read if `r < nx`, and `0` otherwise,
is the entry `L.get a b`. -/
theorem mirrorRead_eq (L : CompressedLayout R n n) {nx : USize} (hnx : nx.toNat = L.pattern.nnz)
    (hnv : nx.toNat ≤ ArrayType.size L.values.data) (a b : Fin n) (r : USize)
    (hr : r.toNat = match L.pattern.find a b.1 with
      | some k => k.1
      | none => L.pattern.nnz) :
    (if h : r < nx then
        ArrayType.uget L.values.data r (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hnv)
      else 0) = L.get a b := by
  rcases hfind : L.pattern.find a b.1 with _ | k
  · rw [hfind] at hr
    simp only at hr
    have : ¬ r < nx := fun h => by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    simp only [this, ↓reduceDIte]
    rw [L.get_of_find_eq_none a b hfind]
  · rw [hfind] at hr
    simp only at hr
    have hlt : r < nx := USize.lt_iff_toNat_lt.mpr (by rw [hr, hnx]; exact k.2)
    simp only [hlt, ↓reduceDIte]
    rw [L.get_of_find_eq_some a b k hfind, ArrayType.uget_eq,
      Tensor.getElem_eq_get_data L.values k (by rw [L.values.size_data, Nat.mul_one]; exact k.2)]
    exact ArrayType.get_congr _ hr _ _

/-- The inner loop of the mirrored-entry fold over the segment `o` of `L`, from `p.start o` to
`p.stop o`, on the stores `sp` of the pointers and `sx` of the indices (linked by `hlp` and `hlx`), is
`foldSegment` of `f acc v (L.get j o)`. The proofs of the bounds are any proofs. -/
theorem mirrorSegmentLoop_eq_foldSegment {Y : Type} (L : CompressedLayout R n n) {sp : Store ι}
    {hp : size sp = n + 1} {sx : Store κ} {hx : size sx = L.pattern.nnz}
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hn : n + 1 < USize.size) {nx : USize} (hnx : nx.toNat = L.pattern.nnz)
    (hnxs : nx.toNat ≤ size sx) (hnv : nx.toNat ≤ ArrayType.size L.values.data)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat + 1 < size sp)
    (f : Y → R → R → Y) (o : Fin n) (hstop : (L.pattern.stop o).toUSize.toNat ≤ nx.toNat) (acc : Y) :
    mirrorSegmentLoop sp sx L.values.data nx hnxs hnv hb f o.1.toUSize (L.pattern.stop o).toUSize hstop
        (L.pattern.start o).toUSize acc =
      L.foldSegment o acc fun acc' j v => f acc' v (L.get j o) := by
  have hnnz : L.pattern.nnz < USize.size := hnx ▸ nx.toNat_lt_size
  have hstart : (L.pattern.start o).toUSize.toNat = L.pattern.start o :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (L.pattern.start_le_nnz o) hnnz)
  have hstop' : (L.pattern.stop o).toUSize.toNat = L.pattern.stop o :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (L.pattern.stop_le_nnz o) hnnz)
  have hlen : (L.pattern.stop o).toUSize.toNat - (L.pattern.start o).toUSize.toNat =
      L.pattern.segmentLength o := by
    rw [hstart, hstop']; rfl
  rw [rangeLoop_eq_foldl (L.pattern.stop o).toUSize
    (fun k acc => mirrorSegmentLoop sp sx L.values.data nx hnxs hnv hb f o.1.toUSize
      (L.pattern.stop o).toUSize hstop k acc)
    _ (fun k acc => by rw [mirrorSegmentLoop]) _ hlen acc]
  unfold foldSegment
  congr 1
  funext acc t
  -- the stored position `start o + t`, as a `USize`
  have hK : ((L.pattern.start o).toUSize.toNat + t.1).toUSize.toNat = L.pattern.start o + t.1 := by
    have := L.pattern.start_add_segmentLength_le o
    rw [hstart, USize.toNat_toUSize_of_lt _ (by omega)]
  have hpos : (L.segmentPosition o t).1 = L.pattern.start o + t.1 := rfl
  have hks : ((L.pattern.start o).toUSize.toNat + t.1).toUSize.toNat < size sx := by
    rw [hK, hx]; exact (L.segmentPosition o t).2
  -- the inner index read there
  have he := toNat_uget_eq_entry hlx _ hks
  have hj : (toUSize (uget sx ((L.pattern.start o).toUSize.toNat + t.1).toUSize hks)).toNat =
      (L.innerIndex (L.segmentPosition o t)).1 := by
    rw [toNat_toUSize _ (by rw [he]; exact Nat.lt_trans (L.pattern.bounded _) (by omega)), he]
    show entry L.pattern.indices _ = entry L.pattern.indices (L.segmentPosition o t)
    exact congrArg _ (Fin.ext (hK.trans hpos.symm))
  have hjn : (toUSize (uget sx ((L.pattern.start o).toUSize.toNat + t.1).toUSize hks)).toNat < n := by
    rw [hj]; exact (L.innerIndex _).2
  have ho : o.1.toUSize.toNat = o.1 := USize.toNat_toUSize_of_lt _ (by omega)
  have hs := toNat_searchSegment_of_lt L.pattern hlp hlx hn (by omega) hnx hnxs _ hjn
    (hb _ hks) o.1.toUSize
  have e1 : (⟨_, hjn⟩ : Fin n) = L.innerIndex (L.segmentPosition o t) := Fin.ext hj
  rw [e1, ho] at hs
  congr 1
  · rw [ArrayType.uget_eq, Tensor.getElem_eq_get_data L.values _
      (by rw [L.values.size_data, Nat.mul_one]; exact (L.segmentPosition o t).2)]
    exact ArrayType.get_congr _ (hK.trans hpos.symm) _ _
  · refine mirrorRead_eq L hnx hnv (L.innerIndex (L.segmentPosition o t)) o _ ?_
    -- the two `match`es are those of two statements, equal case by case
    rw [hs]
    cases L.pattern.find (L.innerIndex (L.segmentPosition o t)) o.1 <;> rfl

/-- **The mirrored-entry fold.** On the stores `sp` of the pointers and `sx` of the indices of the
square layout `L` (linked by `hlp` and `hlx`), a result of `mirrorFoldKernel` with the values of `L` is
the fold over the stored entries, segment by segment and in stored order, of `f acc v (L.get j o)`: the
stored value `v` at `(o, j)` with the entry at `(j, o)`. Exact for every `Y` and every `f`. `hb` is any
proof (at the dispatch, `IndexArray.Internal.toNat_uget_lt_of_entry_lt hlx L.pattern.bounded`). -/
theorem mirrorFoldKernel_eq {Y : Type} (L : CompressedLayout R n n) {sp : Store ι}
    {hp : size sp = n + 1} {sx : Store κ} {hx : size sx = L.pattern.nnz}
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < n) (init : Y)
    (f : Y → R → R → Y) {y : Y} (hy : mirrorFoldKernel sp hp sx hx hb L.values init f = some y) :
    y = L.foldStored init fun acc o j v => f acc v (L.get j o) := by
  have hfit := fit_of_mirrorFoldKernel_eq_some sp hp sx hx hb L.values init f hy
  have hno : n.toUSize.toNat = n := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : L.pattern.nnz.toUSize.toNat = L.pattern.nnz := USize.toNat_toUSize_of_lt _ hfit.2
  unfold mirrorFoldKernel at hy
  rw [dite_eq_left_of_eq_true (eq_true hfit)] at hy
  obtain rfl := Option.some.inj hy
  have hnolt : n.toUSize.toNat < size sp := by rw [hno, hp]; exact Nat.lt_succ_self _
  have hnxs : L.pattern.nnz.toUSize.toNat ≤ size sx := by rw [hnx, hx]
  have hnv : L.pattern.nnz.toUSize.toNat ≤ ArrayType.size L.values.data := by
    rw [hnx, L.values.size_data, Nat.mul_one]
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat + 1 < size sp :=
    fun k hk => by
      have := hb k hk
      rw [toNat_toUSize _ (by have := hfit.1; omega), hp]
      omega
  let loop : USize → USize → Y → Y := fun o cur acc =>
    mirrorFoldLoop sp sx L.values.data n.toUSize L.pattern.nnz.toUSize hnolt hnxs hnv hb' f o cur acc
  let body : (o : USize) → o < n.toUSize → (cur stop : USize) →
      stop.toNat ≤ L.pattern.nnz.toUSize.toNat → Y → Y := fun o _ cur stop hstop acc =>
    mirrorSegmentLoop sp sx L.values.data L.pattern.nnz.toUSize hnxs hnv hb' f o stop hstop cur acc
  have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
  have hloop := segmentLoop_eq_foldl L.pattern hlp hno hnx loop body
    (fun o cur s => by simp only [loop, body]; rw [mirrorFoldLoop]; rfl) h0 init
  change loop 0 (toUSize (uget sp 0 h0)) init = _
  rw [hloop]
  unfold foldStored
  congr 1
  funext acc o
  exact mirrorSegmentLoop_eq_foldSegment L hlp hlx hfit.1 hnx hnxs hnv hb' f o _ acc

end CompressedLayout.Internal

end NumLean
