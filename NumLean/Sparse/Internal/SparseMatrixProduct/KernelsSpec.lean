module

public import NumLean.Sparse.Internal.SparseMatrixProduct.Kernels
public import NumLean.Sparse.Internal.Compressed.SegmentLoop
public import NumLean.Sparse.Internal.SparseVector.ScatterSpec

/-!
# What the row kernel of the products computes

On the stores of the pointers and of the indices of a layout `L` (linked by `hlp` and `hlx`), entry `o` of
a result of `segmentProductKernel` is `L.foldSegment o 0 fun acc j v => acc + v * x[j]`
(`getElem_segmentProductKernel`). The statement is exact for every `R` with `Zero`, `Add` and `Mul` and
no laws: the kernel performs the additions of the fold, in stored order from `0`, with the stored value
on the left.

The proof uses the shared lemmas of `Internal/Compressed/SegmentLoop.lean`:

* `segmentProductLoop` from the start `pointers[0]` is the `Fin.foldl` over the segments of its body,
  at the start `p.start o` and the end `p.stop o` of each segment (`segmentLoop_eq_foldl`);
* the body writes `out[o]` and nothing else, so the entry `o` of the result is the value written at `o`
  (`obs_foldl_eq_foldl`, then `SparseVector.Internal.foldl_write_of_eq`);
* `segmentDotLoop` from `p.start o` to `p.stop o` is the `Fin.foldl` of its steps over the
  `segmentLength o` stored positions (`rangeLoop_eq_foldl`), which are those of `foldSegment`: the value
  read at `start o + t` is `L.values[segmentPosition o t]`, and the index read there is
  `innerIndex (segmentPosition o t)` through `toNat_uget_eq_entry hlx` (`segmentDotLoop_eq_foldSegment`).

The `USize` conversions are exact by the size test of the kernel (`fit_of_segmentProductKernel_eq_some`).
The entries of `x`, of the values and of the output are read as the elements of their storages
(`getElem_eq_get_data`), which the specifications of the other product kernels share.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {nOuter nInner : Nat}

/-- Entry `i` of a tensor of scalars over `Fin n` is the element `i` of its storage. NumLean states the two
halves, `Tensor.getElem_eq_getElem_flat` and `Tensor.get_data_eq_getElem_flat`, through the flat view;
this is their composition, for the kernels that read and write the storage. -/
theorem getElem_eq_get_data {n : Nat} (z : Tensor R (Fin n)) (i : Fin n)
    (h : i.1 < ArrayType.size z.data) : z[i] = ArrayType.get z.data i.1 h := by
  rw [Tensor.getElem_eq_getElem_flat, Tensor.get_data_eq_getElem_flat]; rfl

variable [Zero R] [Add R] [Mul R]

/-- A result of `segmentProductKernel` has passed the size test: the pointers, the stored entries and
`x` fit a `USize`. -/
theorem fit_of_segmentProductKernel_eq_some {nnz : Nat} (sp : Store ι) (hp : size sp = nOuter + 1)
    (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (vals : Tensor R (Fin nnz)) (x : Tensor R (Fin nInner)) {y : Tensor R (Fin nOuter)}
    (hy : segmentProductKernel sp hp sx hx hb vals x = some y) : SegmentProductFit nOuter nInner nnz := by
  unfold segmentProductKernel at hy
  split at hy
  · assumption
  · cases hy

/-- The inner loop of the row kernel over the segment `o` of `L`, from `p.start o` to `p.stop o` and
from `0`, on the store `sx` of the indices (linked by `hlx`), is `foldSegment` of `acc + v * x[j]`. The
proofs of the bounds are any proofs; `hnnz` and `hnI` are the fit of the kernel. -/
theorem segmentDotLoop_eq_foldSegment (L : CompressedLayout R nOuter nInner) (sx : Store κ)
    (hx : size sx = L.pattern.nnz) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hnnz : L.pattern.nnz < USize.size) (hnI : nInner < USize.size) (x : Tensor R (Fin nInner))
    (o : Fin nOuter) (hstop : (L.pattern.stop o).toUSize.toNat ≤ size sx)
    (hv : (L.pattern.stop o).toUSize.toNat ≤ ArrayType.size L.values.data)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx),
      (toUSize (uget sx k hk)).toNat < ArrayType.size x.data) :
    segmentDotLoop sx L.values.data x.data (L.pattern.stop o).toUSize hstop hv hb
        (L.pattern.start o).toUSize 0 =
      L.foldSegment o 0 fun acc j v => acc + v * x[j] := by
  have hstart : (L.pattern.start o).toUSize.toNat = L.pattern.start o :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (L.pattern.start_le_nnz o) hnnz)
  have hstop' : (L.pattern.stop o).toUSize.toNat = L.pattern.stop o :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (L.pattern.stop_le_nnz o) hnnz)
  have hn : (L.pattern.stop o).toUSize.toNat - (L.pattern.start o).toUSize.toNat =
      L.pattern.segmentLength o := by
    rw [hstart, hstop']; rfl
  rw [rangeLoop_eq_foldl (L.pattern.stop o).toUSize
    (fun k acc => segmentDotLoop sx L.values.data x.data (L.pattern.stop o).toUSize hstop hv hb k acc)
    _ (fun k acc => by rw [segmentDotLoop]) _ hn 0]
  unfold foldSegment
  congr 1
  funext acc t
  -- the stored position `start o + t`, as a `USize`
  have hK : ((L.pattern.start o).toUSize.toNat + t.1).toUSize.toNat = L.pattern.start o + t.1 := by
    have := L.pattern.start_add_segmentLength_le o
    rw [hstart, USize.toNat_toUSize_of_lt _ (by omega)]
  have hpos : (L.segmentPosition o t).1 = L.pattern.start o + t.1 := rfl
  simp only [ArrayType.uget_eq]
  congr 2
  · rw [getElem_eq_get_data L.values _
      (by rw [L.values.size_data, Nat.mul_one]; exact (L.segmentPosition o t).2)]
    exact ArrayType.get_congr _ (hK.trans hpos.symm) _ _
  · rw [getElem_eq_get_data x _ (by rw [x.size_data, Nat.mul_one]; exact (L.innerIndex _).2)]
    refine ArrayType.get_congr _ ?_ _ _
    have hks : ((L.pattern.start o).toUSize.toNat + t.1).toUSize.toNat < size sx := by
      rw [hK, hx]; exact (L.segmentPosition o t).2
    have he := toNat_uget_eq_entry hlx _ hks
    rw [toNat_toUSize _ (by rw [he]; exact Nat.lt_trans (L.pattern.bounded _) hnI), he]
    show entry L.pattern.indices _ = entry L.pattern.indices (L.segmentPosition o t)
    exact congrArg _ (Fin.ext (hK.trans hpos.symm))

/-- **The row kernel computes the fold.** On the stores `sp` of the pointers and `sx` of the indices of
`L` (linked by `hlp` and `hlx`), entry `o` of a result of `segmentProductKernel` with the values of `L` is
`L.foldSegment o 0 fun acc j v => acc + v * x[j]`: the additions of the fold, in stored order from `0`,
the stored value on the left. `hb` is any proof (at the dispatch,
`IndexArray.Internal.toNat_uget_lt_of_entry_lt hlx L.pattern.bounded`). -/
theorem getElem_segmentProductKernel (L : CompressedLayout R nOuter nInner) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (x : Tensor R (Fin nInner)) {y : Tensor R (Fin nOuter)}
    (hy : segmentProductKernel sp hp sx hx hb L.values x = some y) (o : Fin nOuter) :
    y[o] = L.foldSegment o 0 fun acc j v => acc + v * x[j] := by
  have hfit := fit_of_segmentProductKernel_eq_some sp hp sx hx hb L.values x hy
  have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : L.pattern.nnz.toUSize.toNat = L.pattern.nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
  unfold segmentProductKernel at hy
  rw [dite_eq_left_of_eq_true (eq_true hfit)] at hy
  obtain rfl := Option.some.inj hy
  -- the loop over the segments, its state, its body and the observation of the entry `o`
  have hnolt : nOuter.toUSize.toNat < size sp := by rw [hno, hp]; exact Nat.lt_succ_self _
  have hnxs : L.pattern.nnz.toUSize.toNat ≤ size sx := by rw [hnx, hx]
  have hnv : L.pattern.nnz.toUSize.toNat ≤ ArrayType.size L.values.data := by
    rw [hnx, L.values.size_data, Nat.mul_one]
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx),
      (toUSize (uget sx k hk)).toNat < ArrayType.size x.data := fun k hk => by
    rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2), x.size_data, Nat.mul_one]; exact hb k hk
  let σ := { z : Rs // ArrayType.size z = nOuter.toUSize.toNat }
  let loop : USize → USize → σ → σ := fun o cur s =>
    segmentProductLoop sp sx L.values.data x.data nOuter.toUSize L.pattern.nnz.toUSize hnolt hnxs hnv hb' o
      cur s.1 s.2
  let body : (o : USize) → o < nOuter.toUSize → (cur stop : USize) →
      stop.toNat ≤ L.pattern.nnz.toUSize.toNat → σ → σ := fun o ho cur stop hstop s =>
    ⟨ArrayType.uset s.1 o (segmentDotLoop sx L.values.data x.data stop (Nat.le_trans hstop hnxs)
        (Nat.le_trans hstop hnv) hb' cur 0) (by rw [s.2]; exact USize.lt_iff_toNat_lt.mp ho),
      by rw [ArrayType.size_uset]; exact s.2⟩
  have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
  let s0 : σ := ⟨ArrayType.replicate nOuter 0, by rw [ArrayType.size_replicate, hno]⟩
  let obs : σ → R := fun s => ArrayType.get s.1 o.1 (by rw [s.2, hno]; exact o.2)
  -- the value written at the segment `k`
  let w : Fin nOuter → R := fun k =>
    segmentDotLoop sx L.values.data x.data (L.pattern.stop k).toUSize
      (Nat.le_trans (toNat_toUSize_stop_le L.pattern hnx k) hnxs)
      (Nat.le_trans (toNat_toUSize_stop_le L.pattern hnx k) hnv) hb' (L.pattern.start k).toUSize 0
  have hloop := segmentLoop_eq_foldl L.pattern hlp hno hnx loop body
    (fun o cur s => by simp only [loop, body]; rw [segmentProductLoop]; rfl) h0 s0
  have hstep : ∀ (k : Fin nOuter) (s : σ),
      obs (body k.1.toUSize (toUSize_lt_of_lt hno k.2) (L.pattern.start k).toUSize
        (L.pattern.stop k).toUSize (toNat_toUSize_stop_le L.pattern hnx k) s) =
        if id k = o then (fun k (_ : R) => w k) k (obs s) else obs s := by
    intro k s
    have hk : k.1.toUSize.toNat = k.1 := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    simp only [obs, body, ArrayType.uset_eq, ArrayType.get_set, hk, id, Fin.val_inj]
    by_cases hko : k = o
    · simp only [hko, ↓reduceIte, w]
    · simp only [hko, ↓reduceIte]
  rw [getElem_eq_get_data _ o (by
    show o.1 < ArrayType.size (loop 0 (toUSize (uget sp 0 h0)) s0).1
    rw [(loop 0 (toUSize (uget sp 0 h0)) s0).2, hno]; exact o.2)]
  change obs (loop 0 (toUSize (uget sp 0 h0)) s0) = _
  rw [hloop, obs_foldl_eq_foldl _ obs id (fun k _ => w k) o hstep s0,
    SparseVector.Internal.foldl_write_of_eq id w o (obs s0) o Function.injective_id rfl]
  exact segmentDotLoop_eq_foldSegment L sx hx hlx hfit.2.1 hfit.2.2 x o _ _ hb'

end CompressedLayout.Internal

end NumLean
