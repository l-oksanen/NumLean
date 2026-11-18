module

public import NumLean.Sparse.Internal.SparseMatrixProduct.ScatterKernels
public import NumLean.Sparse.Internal.SparseMatrixProduct.KernelsSpec

/-!
# What the scatter kernel of the products computes

On the stores of the pointers and of the indices of a layout `L` (linked by `hlp` and `hlx`), entry `n` of
a result of `scatterProductKernel` is `L.foldInner n 0 fun acc o v => acc + v * x[o]`
(`getElem_scatterProductKernel`). The statement is exact for every `R` with `Zero`, `Add` and `Mul` and
no laws: the output entry `n` receives its additions in increasing stored position, from `0`, with the
stored value on the left, which is the order of `foldInner`. No distinctness of the stored indices is
used: two stored entries of a segment with the same index would add into `n` one after the other, as
`foldInner` does.

The proof uses the shared lemmas of `Tensor/Internal/Compressed/SegmentLoop.lean`, with the entry `n` of the
output observed through `ArrayType.get`:

* `scatterProductLoop` from the start `pointers[0]` is the `Fin.foldl` over the segments of its body, at
  the start `p.start o` and the end `p.stop o` of each segment (`segmentLoop_eq_foldl`); every body
  changes the entry `n` by the fold of its segment, so the entry `n` of the result is the `Fin.foldl`
  over the segments of these folds (`Fin.obs_foldl_eq_foldl` with one slot), which is `foldInner`;
* in a segment, `scatterSegmentLoop` is the `Fin.foldl` of its steps over the `segmentLength o` stored
  positions (`rangeLoop_eq_foldl`); the step at `start o + t` changes only the slot of the stored index,
  `innerIndex (segmentPosition o t)` through `toNat_uget_eq_entry hlx`, by adding
  `L.values[segmentPosition o t] * xo`, so the entry `n` after the segment is `foldSegment` with
  `if n' = n` (`Fin.obs_foldl_eq_foldl`, in `get_scatterSegmentLoop`).

The `USize` conversions are exact by the size test of the kernel (`fit_of_scatterProductKernel_eq_some`),
and the scalar entries are read as the elements of their storages (`Tensor.getElem_eq_get_data`).
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Zero R] [Add R] [Mul R]
  {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {nOuter nInner : Nat}

/-- A result of `scatterProductKernel` has passed the size test: the pointers, the stored entries and
the output fit a `USize`. -/
theorem fit_of_scatterProductKernel_eq_some {nnz : Nat} (sp : Store ι) (hp : size sp = nOuter + 1)
    (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (vals : Tensor R (Fin nnz)) (x : Tensor R (Fin nOuter)) {y : Tensor R (Fin nInner)}
    (hy : scatterProductKernel sp hp sx hx hb vals x = some y) : SegmentProductFit nOuter nInner nnz := by
  unfold scatterProductKernel at hy
  split at hy
  · assumption
  · cases hy

omit [Zero R] in
/-- The inner loop of the scatter kernel over the segment `o` of `L`, from `p.start o` to `p.stop o`, on
the store `sx` of the indices (linked by `hlx`) and the output `out`: its entry `n` is the fold over the
segment that adds `v * xo` where the stored index is `n`, from the entry `n` of `out`. The proofs of the
bounds are any proofs; `hnnz` and `hnI` are the fit of the kernel. -/
theorem get_scatterSegmentLoop (L : CompressedLayout R nOuter nInner) (sx : Store κ)
    (hx : size sx = L.pattern.nnz) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hnnz : L.pattern.nnz < USize.size) (hnI : nInner < USize.size) (o : Fin nOuter) (xo : R)
    (hstop : (L.pattern.stop o).toUSize.toNat ≤ size sx)
    (hv : (L.pattern.stop o).toUSize.toNat ≤ ArrayType.size L.values.data)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (out : Rs) (hout : ArrayType.size out = nInner) (n : Fin nInner) :
    ArrayType.get (scatterSegmentLoop sx L.values.data xo (L.pattern.stop o).toUSize hstop hv nInner hb
        (L.pattern.start o).toUSize out hout).1 n.1
        (by rw [Subtype.property (p := fun y : Rs => ArrayType.size y = nInner)]; exact n.2) =
      L.foldSegment o (ArrayType.get out n.1 (by rw [hout]; exact n.2))
        fun acc n' v => if n' = n then acc + v * xo else acc := by
  have hstart : (L.pattern.start o).toUSize.toNat = L.pattern.start o :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (L.pattern.start_le_nnz o) hnnz)
  have hstop' : (L.pattern.stop o).toUSize.toNat = L.pattern.stop o :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (L.pattern.stop_le_nnz o) hnnz)
  have hn : (L.pattern.stop o).toUSize.toNat - (L.pattern.start o).toUSize.toNat =
      L.pattern.segmentLength o := by
    rw [hstart, hstop']; rfl
  -- the loop, its state, its step and the observation of the entry `n`
  let σ := { z : Rs // ArrayType.size z = nInner }
  let loop : USize → σ → σ := fun k s =>
    scatterSegmentLoop sx L.values.data xo (L.pattern.stop o).toUSize hstop hv nInner hb k s.1 s.2
  let step : (k : USize) → k < (L.pattern.stop o).toUSize → σ → σ := fun k hk s =>
    have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
    have hj : (toUSize (uget sx k hks)).toNat < ArrayType.size s.1 := by rw [s.2]; exact hb k hks
    ⟨ArrayType.uset s.1 (toUSize (uget sx k hks)) (ArrayType.uget s.1 _ hj +
        ArrayType.uget L.values.data k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hv) * xo) hj,
      by rw [ArrayType.size_uset]; exact s.2⟩
  let obs : σ → R := fun s => ArrayType.get s.1 n.1 (by rw [s.2]; exact n.2)
  have hstep : ∀ (t : Fin (L.pattern.segmentLength o)) (s : σ),
      obs (step ((L.pattern.start o).toUSize.toNat + t.1).toUSize
        (toUSize_add_lt (L.pattern.start o).toUSize (L.pattern.stop o).toUSize hn t.2) s) =
        if L.innerIndex (L.segmentPosition o t) = n then
          obs s + L.values[L.segmentPosition o t] * xo
        else obs s := by
    intro t s
    -- the stored position `start o + t`, as a `USize`, and the index stored there
    have hK : ((L.pattern.start o).toUSize.toNat + t.1).toUSize.toNat = L.pattern.start o + t.1 := by
      have := L.pattern.start_add_segmentLength_le o
      rw [hstart, USize.toNat_toUSize_of_lt _ (by omega)]
    have hpos : (L.segmentPosition o t).1 = L.pattern.start o + t.1 := rfl
    have hks : ((L.pattern.start o).toUSize.toNat + t.1).toUSize.toNat < size sx := by
      rw [hK, hx]; exact (L.segmentPosition o t).2
    have he := toNat_uget_eq_entry hlx _ hks
    have hj : (toUSize (uget sx ((L.pattern.start o).toUSize.toNat + t.1).toUSize hks)).toNat =
        (L.innerIndex (L.segmentPosition o t)).1 := by
      rw [toNat_toUSize _ (by rw [he]; exact Nat.lt_trans (L.pattern.bounded _) hnI), he]
      show entry L.pattern.indices _ = entry L.pattern.indices (L.segmentPosition o t)
      exact congrArg _ (Fin.ext (hK.trans hpos.symm))
    simp only [obs, step, ArrayType.uset_eq, ArrayType.uget_eq]
    rw [ArrayType.get_set]
    by_cases h : L.innerIndex (L.segmentPosition o t) = n
    · have hjn := hj.trans (congrArg Fin.val h)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hjn), ite_eq_left_of_eq_true _ _ (eq_true h)]
      congr 1
      · exact ArrayType.get_congr _ hjn _ _
      · congr 1
        rw [Tensor.getElem_eq_get_data L.values _
          (by rw [L.values.size_data, Nat.mul_one]; exact (L.segmentPosition o t).2)]
        exact ArrayType.get_congr _ (hK.trans hpos.symm) _ _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => h (Fin.ext (hj.symm.trans e)))),
        ite_eq_right_of_eq_false _ _ (eq_false h)]
  change obs (loop (L.pattern.start o).toUSize ⟨out, hout⟩) = _
  rw [rangeLoop_eq_foldl (L.pattern.stop o).toUSize loop step
      (fun k s => by simp only [loop, step]; rw [scatterSegmentLoop]) _ hn ⟨out, hout⟩,
    Fin.obs_foldl_eq_foldl _ obs (fun t => L.innerIndex (L.segmentPosition o t))
      (fun t acc => acc + L.values[L.segmentPosition o t] * xo) n hstep ⟨out, hout⟩]
  rfl

/-- **The scatter kernel adds in the order of `foldInner`.** On the stores `sp` of the pointers and `sx`
of the indices of `L` (linked by `hlp` and `hlx`), entry `n` of a result of `scatterProductKernel` with
the values of `L` is `L.foldInner n 0 fun acc o v => acc + v * x[o]`: the additions to the entry `n`
happen in increasing stored position, from `0`, the stored value on the left. `hb` is any proof (at the
dispatch, `IndexArray.Internal.toNat_uget_lt_of_entry_lt hlx L.pattern.bounded`). -/
theorem getElem_scatterProductKernel (L : CompressedLayout R nOuter nInner) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (x : Tensor R (Fin nOuter)) {y : Tensor R (Fin nInner)}
    (hy : scatterProductKernel sp hp sx hx hb L.values x = some y) (n : Fin nInner) :
    y[n] = L.foldInner n 0 fun acc o v => acc + v * x[o] := by
  have hfit := fit_of_scatterProductKernel_eq_some sp hp sx hx hb L.values x hy
  have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : L.pattern.nnz.toUSize.toNat = L.pattern.nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
  unfold scatterProductKernel at hy
  rw [dite_eq_left_of_eq_true (eq_true hfit)] at hy
  obtain rfl := Option.some.inj hy
  -- the loop over the segments, its state, its body and the observation of the entry `n`
  have hnolt : nOuter.toUSize.toNat < size sp := by rw [hno, hp]; exact Nat.lt_succ_self _
  have hnxs : L.pattern.nnz.toUSize.toNat ≤ size sx := by rw [hnx, hx]
  have hnv : L.pattern.nnz.toUSize.toNat ≤ ArrayType.size L.values.data := by
    rw [hnx, L.values.size_data, Nat.mul_one]
  have hxs : nOuter.toUSize.toNat ≤ ArrayType.size x.data := by rw [hno, x.size_data, Nat.mul_one]
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2)]; exact hb k hk
  let σ := { z : Rs // ArrayType.size z = nInner }
  let loop : USize → USize → σ → σ := fun o cur s =>
    scatterProductLoop sp sx L.values.data x.data nOuter.toUSize L.pattern.nnz.toUSize hnolt hnxs hnv hxs
      nInner hb' o cur s.1 s.2
  let body : (o : USize) → o < nOuter.toUSize → (cur stop : USize) →
      stop.toNat ≤ L.pattern.nnz.toUSize.toNat → σ → σ := fun o ho cur stop hstop s =>
    scatterSegmentLoop sx L.values.data
      (ArrayType.uget x.data o (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp ho) hxs)) stop
      (Nat.le_trans hstop hnxs) (Nat.le_trans hstop hnv) nInner hb' cur s.1 s.2
  have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
  let s0 : σ := ⟨ArrayType.replicate nInner 0, ArrayType.size_replicate _ _⟩
  let obs : σ → R := fun s => ArrayType.get s.1 n.1 (by rw [s.2]; exact n.2)
  have hloop := segmentLoop_eq_foldl L.pattern hlp hno hnx loop body
    (fun o cur s => by simp only [loop, body]; rw [scatterProductLoop]; rfl) h0 s0
  -- every segment changes the entry `n` by its fold; one slot, which every segment writes
  have hstep : ∀ (k : Fin nOuter) (s : σ),
      obs (body k.1.toUSize (toUSize_lt_of_lt hno k.2) (L.pattern.start k).toUSize
        (L.pattern.stop k).toUSize (toNat_toUSize_stop_le L.pattern hnx k) s) =
        if (fun _ => ()) k = () then
          L.foldSegment k (obs s) (fun acc n' v => if n' = n then acc + v * x[k] else acc)
        else obs s := by
    intro k s
    have hk : k.1.toUSize.toNat = k.1 := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hxo : ArrayType.uget x.data k.1.toUSize
        (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp (toUSize_lt_of_lt hno k.2)) hxs) = x[k] := by
      rw [ArrayType.uget_eq, Tensor.getElem_eq_get_data x k (by rw [x.size_data, Nat.mul_one]; exact k.2)]
      exact ArrayType.get_congr _ hk _ _
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ← hxo]
    exact get_scatterSegmentLoop L sx hx hlx hfit.2.1 hfit.2.2 k _ _ _ hb' s.1 s.2 n
  rw [Tensor.getElem_eq_get_data _ n (by
    show n.1 < ArrayType.size (loop 0 (toUSize (uget sp 0 h0)) s0).1
    rw [(loop 0 (toUSize (uget sp 0 h0)) s0).2]; exact n.2)]
  change obs (loop 0 (toUSize (uget sp 0 h0)) s0) = _
  rw [hloop, Fin.obs_foldl_eq_foldl _ obs (fun _ => ()) _ () hstep s0]
  have h0n : obs s0 = 0 := ArrayType.get_replicate _ _ _ _
  rw [h0n]
  unfold foldInner
  simp only [↓reduceIte]
  rfl

end CompressedLayout.Internal

end NumLean
