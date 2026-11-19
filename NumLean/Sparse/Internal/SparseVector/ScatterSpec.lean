module

public import NumLean.Mathlib.Data.UInt
public import NumLean.Storage.IndexIntegerLemmas
public import NumLean.Sparse.Internal.SparseVector.Kernels
public import NumLean.Tensor.Internal.Compressed.SegmentLoop

/-!
# The scatter kernels: what `scatterKernel` and `scatterAddKernel` compute

A scatter kernel walks the entries `k < n` of an index table and changes the slot `idx k` of its state at each
entry (a block copy, an addition). Its specification is the scatter of blocks of `ArrayType`:
`ArrayType.scatterBlocks` and `ArrayType.scatterAddBlocks` (`NumLean/Interface/ArrayTypeScatter.lean`, laws in
`NumLean/Interface/ArrayTypeScatterLemmas.lean`), which are proved from the scatter lemma `scatter_obs_eq_foldl` of
`NumLean/Loop/Internal/RcoNative.lean`. The component-level scatter of blocks (`SparseVector.toDense`) and the
scatter-add of `SparseVector.axpy` are the two kernels here; the scatter-add of `CooTensor.toDense` adds whole
`X`s with `X`'s `+` at repeated positions, a different operation, and has its own loop. The facts, on the store,
the flat data and `Nat` positions:

* `getElem_scatterKernel`, `getElem_scatterKernel_eq_zero`: the read of `scatterKernel`, which
  `SparseVector.toDense` and `CscMatrix.toDense` share. With pairwise distinct positions, the entry
  at a stored position is the stored value; the entry at any other position is `0`.
* `get_scatterAddKernel`: component `p * nX + c` of `scatterAddKernel` is the fold of the updates over the entries
  `k` with `indices[k] = p`, with `K`'s `*` and `+` and the accumulator on the right.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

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
    (hd : scatterKernel s hs vals hb = some d) : Fits nX nI nnz := by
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
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) (hfit : Fits nX nI nnz)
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

end SparseVector.Internal
