/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Data.UInt
public import NumLean.Storage.IndexIntegerLemmas
public import NumLean.Sparse.Internal.SparseVector.Kernels
public import NumLean.Sparse.Internal.SparseVector.OfDenseFormula
public import NumLean.Loop.Internal.RcoNative
public import NumLean.Loop.Range.RcoLoops

/-!
# What the kernels of `SparseVector` compute

The specification of the shared kernels of `Internal/SparseVector/Kernels.lean`, in two sections: the scatter kernels
(`scatterKernel` and `scatterAddKernel`, used by `SparseVector.toDense` and `axpy`, and by `SparseMatrix.toDense`) and
the compaction kernel (`compactKernel`, used by `SparseVector.ofDense`). The dispatch that runs them is in
`ToDenseDispatch.lean`, `AxpyDispatch.lean` and `OfDenseDispatch.lean`.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

/-! ## The scatter kernels: what `scatterKernel` and `scatterAddKernel` compute

A scatter kernel walks the entries `k < n` of an index table and changes the slot `idx k` of its state at each
entry (a block copy, an addition). Its specification is the scatter of blocks of `ArrayType`:
`ArrayType.scatterBlocks` and `ArrayType.scatterAddBlocks` (`NumLean/Storage/Scatter.lean`, laws in
`NumLean/Storage/ScatterLemmas.lean`), which are proved from the scatter lemma `scatter_obs_eq_foldl` of
`NumLean/Loop/Internal/RcoNative.lean`. The component-level scatter of blocks (`SparseVector.toDense`) and the
scatter-add of `SparseVector.axpy` are the two kernels here; the scatter-add of `CooTensor.toDense` adds whole
`X`s with `X`'s `+` at repeated positions, a different operation, and has its own loop. The facts, on the store,
the flat data and `Nat` positions:

* `getElem_scatterKernel`, `getElem_scatterKernel_eq_zero`: the read of `scatterKernel`, which
  `SparseVector.toDense` and `SparseMatrix.toDense` share. With pairwise distinct positions, the entry
  at a stored position is the stored value; the entry at any other position is `0`.
* `get_scatterAddKernel`: component `p * nX + c` of `scatterAddKernel` is the fold of the updates over the entries
  `k` with `indices[k] = p`, with `K`'s `*` and `+` and the accumulator on the right.
-/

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
    (hd : scatterKernel s hs vals hb = some d) : ScatterFit nX nI nnz := by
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
            ArrayType.get vals.data (k.1 * nX + c) (Tensor.Lemmas.lt_size_data vals (Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 hc))
          else acc)
        (HasFlatRepr.getComp (Ks := Ks) (0 : X) c hc) := by
  have hfit := fit_of_scatterKernel_eq_some s hs vals hb hd
  have hw : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hfit.1
  unfold scatterKernel at hd
  split at hd
  · obtain rfl := Option.some.inj hd
    rw [Tensor.Lemmas.getComp_getElem_eq_get]
    refine (ArrayType.get_scatterBlocks vals.data nnz nX s hs vals.size_data _ _
      ⟨hfit.1, by rw [(Tensor.replicate (X := X) (I := I) (0 : X)).size_data]; exact hfit.2.2.1,
        hfit.2.2.2.1, hfit.2.2.2.2⟩ (toFin i).1 c hc
      ((Nat.mul_add_lt_mul_of_lt_of_lt_right (toFin i).2 hc).trans_eq
        (Tensor.replicate (X := X) (I := I) (0 : X)).size_data.symm)).trans ?_
    congr 1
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
  rw [getComp_scatterKernel s hs vals hb hd i c hc, Tensor.Lemmas.getComp_getElem_eq_get]
  refine (Fin.foldl_write_of_eq _ (fun k : Fin nnz => ArrayType.get vals.data (k.1 * nX + c)
    (Tensor.Lemmas.lt_size_data vals (Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 hc))) _ _ ⟨k.toNat, hs ▸ hk⟩ ?_ ?_).trans rfl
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
  exact Fin.foldl_write_of_forall_ne _ _ _ _ fun k => hi _ _

omit [Zero X] in
/-- **The law of `scatterAddKernel`.** Component `p * nX + c` of the result is the fold, in table order, of
`a * vals[k * nX + c] + acc` over the entries `k` whose position is `p`, started at the component of `y`:
`scatterAddKernel` adds componentwise with `K`'s `*` and `+`, and the accumulator on the right of the sum. -/
theorem get_scatterAddKernel [Mul K] [Add K] (a : K) (s : Store ι) (hs : size s = nnz)
    (vals : Tensor X (Fin nnz))
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) (hfit : ScatterFit nX nI nnz)
    (y : Tensor X I) (p : Nat) (hp : p < nI) (c : Nat) (hc : c < nX) :
    ArrayType.get (scatterAddKernel a s hs vals hb hfit y).data (p * nX + c)
        (Tensor.Lemmas.lt_size_data (scatterAddKernel a s hs vals hb hfit y) (Nat.mul_add_lt_mul_of_lt_of_lt_right hp hc)) =
      Fin.foldl nnz (fun acc k =>
          if toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s nnz k.1 hs.ge hfit.2.2.2.2 k.2)) = p then
            a * ArrayType.get vals.data (k.1 * nX + c) (Tensor.Lemmas.lt_size_data vals (Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 hc)) + acc
          else acc)
        (ArrayType.get y.data (p * nX + c) (Tensor.Lemmas.lt_size_data y (Nat.mul_add_lt_mul_of_lt_of_lt_right hp hc))) := by
  exact ArrayType.get_scatterAddBlocks vals.data nnz nX s hs vals.size_data y.data _
    ⟨hfit.1, by rw [y.size_data]; exact hfit.2.2.1, hfit.2.2.2.1, hfit.2.2.2.2⟩ a p c hc
    ((Nat.mul_add_lt_mul_of_lt_of_lt_right hp hc).trans_eq y.size_data.symm)

end Kernel


/-! ## The compaction kernel of `SparseVector.ofDense`: its specification

`compactKernel κ x` (`Internal/SparseVector/Kernels.lean`) walks the positions `k < nI` of a dense tensor `x`
once, and for each position whose entry is not `0` pushes the position (as an entry of `κ`) onto a store and
the entry (one whole `X`, `HasFlatRepr.push`) onto the flat values. Its meaning is that the pushed positions
are the kept positions `keptPositions nI q`, `q k = !(x[fromFin k] == 0)`, in increasing order, and the values
are the entries there. This is proved here, stated on the dense tensor and the representation (the `Storage`
of the indices and the flat values), without `SparseVector`:

* `CompactsTo c x`: the number of entries of `c` is the number of kept positions, entry `j` of its indices is
  the position `(keptPositions nI q)[j]`, and block `j` of its values is `x` at that position;
* `compactKernel_spec`: `compactKernel κ x hfit` compacts `x`, when the entry type `κ` holds the positions written
  from their `USize` (`hκ : ∀ m < nI, toNat (ofNatUSize m m.toUSize : κ) = m`); the sizes fit (`CompactFit`:
  `nI`, `nX` and `nI * nX` below `USize.size`), so that the counter and the offsets of the loop are exact;
* `compactStorage_spec`: the same for `compactStorage x hfit`, each of its three branches with its `hκ` from the laws
  of `IndexInteger` (`toNat_ofNatUSize_uint32` below `2 ^ 31`, `toNat_ofNatUSize_uint64_of_le`, `toNat_ofNatUSize_nat`).

The loop is the fold of its steps over the positions (`rangeLoop_eq_foldl`). The store of the positions is the fold
that pushes at the kept steps, so its list of values (`IndexInteger.toList`) is the kept positions
(`toList_foldl_ite_push` at `Q := kept`); the values pushed at the same steps are the entries there, block by block
(`Fin.foldl_induction` over the steps with `HasFlatRepr.get_push_lt`/`get_push_eq`: after `j` steps, block `i` is the
entry at the `i`-th kept position below `j`). -/

section Compact

open IndexInteger IndexArray.Internal

universe u v

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {X : Type*} {I : Type*} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX] [IndexType I nI] [Zero X] [BEq X]

/-- The kept positions of a dense tensor: those whose entry is not `0` (`!(x[i] == 0)`), in increasing order. -/
abbrev keptOfDense (x : Tensor X I) : List (Fin nI) :=
  keptPositions nI fun k => !(x[(fromFin k : I)] == 0)

/-- `c` is the compaction of `x`: the number of entries is the number of kept positions, entry `j` of the
indices is the `j`-th kept position, and block `j` of the values is the entry of `x` at it. -/
structure CompactsTo (c : Compacted Ks nX) (x : Tensor X I) : Prop where
  nnz_eq : c.nnz = (keptOfDense x).length
  indices_get : ∀ (j : Nat) (hj : j < (keptOfDense x).length),
    c.indices.get ⟨j, nnz_eq ▸ hj⟩ = ((keptOfDense x)[j]).1
  values_get : ∀ (j : Nat) (hj : j < (keptOfDense x).length),
    HasFlatRepr.get (X := X) c.values (j * nX)
        (by rw [c.size_values, nnz_eq]; exact Nat.mul_add_le_mul_of_lt _ hj) =
      x[(fromFin (keptOfDense x)[j] : I)]

/-- The keptness of the position `m` as a function of `Nat`: `false` from `nI` on. -/
private def keptNat (x : Tensor X I) (m : Nat) : Bool :=
  if h : m < nI then !(x[(fromFin ⟨m, h⟩ : I)] == 0) else false

/-- The entry of `x` at the position `m`, `0` from `nI` on. -/
private def entryNat (x : Tensor X I) (m : Nat) : X :=
  if h : m < nI then x[(fromFin ⟨m, h⟩ : I)] else 0

omit [Zero X] [BEq X] in
/-- The entry of `x` at the position `k` is the block of its flat data at `k * nX`. -/
private theorem getElem_fromFin_eq_get (x : Tensor X I) (k : Nat) (hk : k < nI)
    (h : k * nX + nX ≤ ArrayType.size x.data) :
    x[(fromFin ⟨k, hk⟩ : I)] = HasFlatRepr.get (X := X) x.data (k * nX) h := by
  simp only [Tensor.Lemmas.getElem_eq_get, Tensor.get, Tensor.offset, IndexType.toFin_fromFin]

/-- The kept positions as the `Nat`s `m < nI` with `keptNat`. -/
private theorem map_keptOfDense (x : Tensor X I) :
    (keptOfDense x).map (·.1) = (List.range nI).filter (keptNat x) := by
  unfold keptOfDense keptPositions
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1
  apply List.filter_congr
  intro k _
  simp [keptNat, k.2]

/-- A store and values whose list of positions is the kept positions and whose block `i` is the entry of `x` at the
`i`-th kept position are the compaction. -/
private theorem compactsTo_of_toList {κ : Type} [IndexInteger κ] (x : Tensor X I)
    (r : { r : Store κ × Ks // ArrayType.size r.2 = size r.1 * nX })
    (hidx : toList r.1.1 = (keptOfDense x).map (·.1))
    (hvals : ∀ (i : Nat) (hi : i < (keptOfDense x).length),
      HasFlatRepr.get (X := X) r.1.2 (i * nX) (by
        rw [r.2, ← length_toList, hidx, List.length_map]; exact Nat.mul_add_le_mul_of_lt _ hi) =
        x[(fromFin (keptOfDense x)[i] : I)]) :
    CompactsTo (⟨size r.1.1, wrap r.1.1 rfl, r.1.2, r.2⟩ : Compacted Ks nX) x := by
  have hlen : size r.1.1 = (keptOfDense x).length := by rw [← length_toList, hidx, List.length_map]
  refine ⟨hlen, fun j hj => ?_, fun j hj => hvals j hj⟩
  have h := getElem_toList_wrap r.1.1 j (by rw [length_toList, hlen]; exact hj)
  refine h.symm.trans ?_
  rw [List.getElem_of_eq hidx, List.getElem_map]

/-- **The compaction kernel.** If the entry type `κ` holds every position below `nI` (written from its `USize`,
`ofNatUSize`) and the sizes fit, the result of `compactKernel κ x` has the kept positions of `x`, in order, with
their entries. The loop is the fold of its steps over the positions (`rangeLoop_eq_foldl`); the positions pushed are
the kept ones (`toList_foldl_ite_push`), and the value blocks are their entries (`Fin.foldl_induction`, with
`HasFlatRepr.get_push_lt`/`get_push_eq`). -/
theorem compactKernel_spec (κ : Type) [IndexInteger κ] (x : Tensor X I)
    (hκ : ∀ m, m < nI → toNat (ofNatUSize m m.toUSize : κ) = m) (hfit : CompactFit nI nX) :
    CompactsTo (compactKernel (Ks := Ks) κ x hfit) x := by
  have hn : nI.toUSize.toNat = nI := USize.toNat_toUSize_of_lt _ hfit.1
  -- the state and the step of the loop at the position `k`
  let σ := { r : Store κ × Ks // ArrayType.size r.2 = size r.1 * nX }
  have hoff : ∀ (k : USize), k < nI.toUSize → (k * nX.toUSize).toNat + nX ≤ ArrayType.size x.data :=
    fun k hk => by
      rw [x.size_data]
      exact (USize.toNat_mul_toUSize_block k nX nI (hn ▸ USize.lt_iff_toNat_lt.mp hk) hfit.2.2).2
  let step : (k : USize) → k < nI.toUSize → σ → σ := fun k hk r =>
    if HasFlatRepr.uget (X := X) x.data (k * nX.toUSize) (hoff k hk) == 0 then r
    else ⟨(push r.1.1 (ofNatUSize k.toNat k),
        HasFlatRepr.push r.1.2 (HasFlatRepr.uget (X := X) x.data (k * nX.toUSize) (hoff k hk))),
      by rw [size_push, HasFlatRepr.size_push, r.2, Nat.add_mul, Nat.one_mul]⟩
  let r0 : σ := ⟨(emptyWithCapacity 0, ArrayType.emptyWithCapacity 0),
    by rw [size_emptyWithCapacity, ArrayType.size_emptyWithCapacity, Nat.zero_mul]⟩
  have hloop := rangeLoop_eq_foldl nI.toUSize
    (fun k (r : σ) => compactLoop (X := X) x.data x.size_data nI.toUSize hn nX.toUSize
      (USize.toNat_toUSize_of_lt _ hfit.2.1) hfit k r.1.1 r.1.2 r.2) step
    (fun k r => by
      rw [compactLoop]
      by_cases hk : k < nI.toUSize
      · simp only [hk, ↓reduceDIte, step]
        split <;> rfl
      · simp only [hk, ↓reduceDIte]; rfl)
    0 (n := nI) (by rw [hn, USize.toNat_zero, Nat.sub_zero]) r0
  -- the step at the position `t` reads the entry of `x` at `t`
  have hpos : ∀ t : Fin nI, ((0 : USize).toNat + t.1).toUSize.toNat = t.1 := fun t => by
    rw [USize.toNat_zero, Nat.zero_add]; exact USize.toNat_toUSize_of_lt _ (Nat.lt_trans t.2 hfit.1)
  have he : ∀ (t : Fin nI) (h : (((0 : USize).toNat + t.1).toUSize * nX.toUSize).toNat + nX ≤
      ArrayType.size x.data),
      HasFlatRepr.uget (X := X) x.data (((0 : USize).toNat + t.1).toUSize * nX.toUSize) h =
        x[(fromFin t : I)] := by
    intro t h
    have hm := (USize.toNat_mul_toUSize_block ((0 : USize).toNat + t.1).toUSize nX nI
      (by rw [hpos]; exact t.2) hfit.2.2).1
    rw [HasFlatRepr.uget_eq, getElem_fromFin_eq_get x t.1 t.2
      (by rw [x.size_data]; exact Nat.mul_add_le_mul_of_lt _ t.2)]
    exact HasFlatRepr.get_congr _ _ rfl _ _ (by rw [hm, hpos]) _ _
  -- the store: the positions pushed at the kept steps
  let p : Fin nI → Bool := fun t => !(x[(fromFin t : I)] == 0)
  let y : Fin nI → κ := fun t => ofNatUSize t.1 t.1.toUSize
  have hidxStep : ∀ (t : Fin nI) (r : σ),
      (step ((0 : USize).toNat + t.1).toUSize (toUSize_add_lt 0 nI.toUSize
          (by rw [hn, USize.toNat_zero, Nat.sub_zero]) t.2) r).1.1 =
        if (fun _ => ()) t = () then (fun t s => if p t = true then push s (y t) else s) t r.1.1 else r.1.1 := by
    intro t r
    simp only [step, he, p, y, ↓reduceIte]
    have hu : ((0 : USize).toNat + t.1).toUSize = t.1.toUSize := by rw [USize.toNat_zero, Nat.zero_add]
    by_cases h0 : (x[(fromFin t : I)] == 0) = true
    · simp [h0]
    · have h0' : (x[(fromFin t : I)] == 0) = false := by simpa using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [hpos, hu]
  have hidx := Fin.obs_foldl_eq_foldl (fun t r => step ((0 : USize).toNat + t.1).toUSize (toUSize_add_lt 0
      nI.toUSize (by rw [hn, USize.toNat_zero, Nat.sub_zero]) t.2) r) (fun r : σ => r.1.1) (fun _ => ())
    (fun t s => if p t = true then push s (y t) else s) () hidxStep r0
  simp only [↓reduceIte] at hidx
  have hlist : toList (Fin.foldl nI (fun r t => step ((0 : USize).toNat + t.1).toUSize
      (toUSize_add_lt 0 nI.toUSize (by rw [hn, USize.toNat_zero, Nat.sub_zero]) t.2) r) r0).1.1 =
      (keptOfDense x).map (·.1) := by
    rw [hidx, toList_foldl_ite_push (fun t => p t = true) y]
    simp only [r0, toList_emptyWithCapacity, List.nil_append, keptOfDense, keptPositions]
    refine List.map_congr_left fun t _ => ?_
    exact hκ t.1 t.2
  -- the values: the entries of `x` at the kept positions, a block each
  have hvals := Fin.foldl_induction (motive := fun j (r : σ) =>
      ∃ hs : ArrayType.size r.1.2 = ((List.range j).filter (keptNat x)).length * nX,
        ∀ (i : Nat) (hi : i < ((List.range j).filter (keptNat x)).length),
          HasFlatRepr.get (X := X) r.1.2 (i * nX) (by rw [hs]; exact Nat.mul_add_le_mul_of_lt _ hi) =
            entryNat x ((List.range j).filter (keptNat x))[i])
    (fun r t => step ((0 : USize).toNat + t.1).toUSize (toUSize_add_lt 0 nI.toUSize
      (by rw [hn, USize.toNat_zero, Nat.sub_zero]) t.2) r) r0
    ⟨by simp [r0, ArrayType.size_emptyWithCapacity], fun i hi => by simp at hi⟩
    (fun t r h => by
      obtain ⟨hs, hv⟩ := h
      have hK : keptNat x t.1 = !(x[(fromFin t : I)] == 0) := by simp only [keptNat, t.2, ↓reduceDIte]
      have hE : entryNat x t.1 = x[(fromFin t : I)] := by simp only [entryNat, t.2, ↓reduceDIte]
      by_cases h0 : (x[(fromFin t : I)] == 0) = true
      · have hst : step ((0 : USize).toNat + t.1).toUSize (toUSize_add_lt 0 nI.toUSize
            (by rw [hn, USize.toNat_zero, Nat.sub_zero]) t.2) r = r := by
          simp only [step, he, h0, ↓reduceIte]
        rw [hst]
        have hA : (List.range (t.1 + 1)).filter (keptNat x) = (List.range t.1).filter (keptNat x) := by
          rw [List.range_succ, List.filter_append]; simp [hK, h0]
        rw [hA]
        exact ⟨hs, hv⟩
      · have hst : (step ((0 : USize).toNat + t.1).toUSize (toUSize_add_lt 0 nI.toUSize
            (by rw [hn, USize.toNat_zero, Nat.sub_zero]) t.2) r).1.2 =
            HasFlatRepr.push r.1.2 x[(fromFin t : I)] := by
          simp only [step, he, h0, Bool.false_eq_true, ↓reduceIte]
        have hA : (List.range (t.1 + 1)).filter (keptNat x) = (List.range t.1).filter (keptNat x) ++ [t.1] := by
          rw [List.range_succ, List.filter_append]; simp [hK, h0]
        rw [hA]
        refine ⟨by rw [hst, HasFlatRepr.size_push, hs, List.length_append, List.length_singleton,
          Nat.add_mul, Nat.one_mul], fun i hi => ?_⟩
        rw [List.length_append, List.length_singleton] at hi
        have hbound : i * nX + nX ≤ ArrayType.size (HasFlatRepr.push (X := X) r.1.2 x[(fromFin t : I)]) := by
          rw [HasFlatRepr.size_push, hs]
          have := Nat.mul_le_mul_right nX (show i ≤ ((List.range t.1).filter (keptNat x)).length by omega)
          omega
        rw [HasFlatRepr.get_congr _ _ hst _ _ rfl _ hbound]
        by_cases hil : i < ((List.range t.1).filter (keptNat x)).length
        · rw [HasFlatRepr.get_push_lt r.1.2 (i * nX) _ (by rw [hs]; exact Nat.mul_add_le_mul_of_lt _ hil),
            hv i hil, List.getElem_append_left hil]
        · have hi' : i = ((List.range t.1).filter (keptNat x)).length := by omega
          have hoffi : i * nX = ArrayType.size r.1.2 := by rw [hs, hi']
          rw [HasFlatRepr.get_congr _ _ rfl _ _ hoffi _ (HasFlatRepr.size_add_le_size_push r.1.2 _),
            HasFlatRepr.get_push_eq, List.getElem_append_right (by omega)]
          simp only [hi', Nat.sub_self, List.getElem_cons_zero, hE])
  obtain ⟨hs, hv⟩ := hvals
  -- the kernel is the fold, which holds the kept positions and their entries
  have hk : (keptOfDense x).map (·.1) = (List.range nI).filter (keptNat x) := map_keptOfDense x
  have key := compactsTo_of_toList x _ hlist fun i hi => by
    have hi' : i < ((List.range nI).filter (keptNat x)).length := by rw [← hk, List.length_map]; exact hi
    refine (hv i hi').trans ?_
    rw [List.getElem_of_eq hk.symm, List.getElem_map]
    simp only [entryNat, (keptOfDense x)[i].2, ↓reduceDIte]
  rw [← hloop] at key
  exact key

/-- **`compactStorage`.** The compaction in the entry type that `nI` chooses: each of the three branches has its
`hκ` from the laws of `IndexInteger`. -/
theorem compactStorage_spec (x : Tensor X I) (hfit : CompactFit nI nX) :
    CompactsTo (compactStorage (Ks := Ks) x hfit) x := by
  unfold compactStorage
  split_ifs with h1 h2
  · exact compactKernel_spec UInt32 x (fun m hm => toNat_ofNatUSize_uint32 h1 m hm) hfit
  · exact compactKernel_spec UInt64 x (fun m hm => toNat_ofNatUSize_uint64_of_le (Nat.le_of_lt hfit.1) m hm) hfit
  · exact compactKernel_spec Nat x (fun m _ => toNat_ofNatUSize_nat m _) hfit

end Compact

end SparseVector.Internal

end NumLean
