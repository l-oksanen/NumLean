/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.SparseVector.Pattern
public import NumLean.Storage.Internal.IndexArray.Dispatch
public import NumLean.Tensor.Internal.Compressed.Entry
public import NumLean.Storage.Internal.IndexArray.Fit

/-!
# The read `v[i]` of a sparse vector, on machine words

`SparseVector.get x i` (`x[i]`) is `Tensor.Internal.entry x.values (x.indices.table.findSorted 0 x.nnz (toFin i))`
(`SparseVector.Internal.get_eq_entry`):
the stored value if `i` is a stored position, `0` otherwise. Its compiled form is `getUSize p vals hfit v`,
at the `USize` position `v` (the caller's `IndexType.toUSize i`), and `getUSize_eq` says that it is that entry:

* `getKernel`, on the store `s` of the positions: `IndexArray.Internal.searchSorted` on `0 ≤ k < nnz` (the
  bisection `lowerBoundLoop` on `USize` positions over unboxed entries, then one equality test, with the
  sentinel `nnz`, no `Option`), then the value read `Tensor.Internal.entryAt` (`HasFlatRepr.uget` at the
  offset `r * nX`). It neither allocates nor converts a stored word to a `Nat`;
* `getUSize`: one `matchStorage` on the storage of the positions, whose branch is one call of `getKernel`, so
  one kernel per width. There is no size test: the sizes that the kernel needs are the hypothesis
  `hfit : GetFit …`, taken before the match. All arguments are read, never consumed.

`getFit` decides `GetFit` for the caller: the sizes of the stores (the `nnz` positions, the `nnz * nX` scalars of
the values) by `fitsWord` (`IndexArray.Internal.fits`, the constant `true` at run time), and the length `nI`, the
size of no store, by the exact test `fitsUSize` (one comparison of scalars, the one that remains). Where the test fails the caller
runs the `Nat` search of `get` (`SparseVector.Internal.getCold`).

`SparseVector.getImpl` (`Lemmas.get_eq_getImpl`, `@[csimp]`) is the run-time body of `get`: the index goes through
`IndexType.toUSize`, `getFit` is tested, and the read is `getUSize` (machine words, bisection on `USize` positions, no
allocation); where the test fails it calls `SparseVector.Internal.getCold`, the `Nat` search of `get` with its
arguments borrowed. `getCold` is `@[noinline]` and written out as more than one call, so that its specialisation stays
a call: a specialisation that is one call is inlined into the caller, and `findSorted` takes the positions owned, so a
caller's loop would count references to the vector. The index conversion `toFin` is in it, out of the caller.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

open IndexInteger IndexArray.Internal

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Zero X] {nI : Nat}

/-- The sizes of the read of one entry fit a `USize`: the `nnz` stored entries, the `nnz * nX` scalars of the
values, and the length `nI`. -/
def GetFit (nI nnz nX : Nat) : Prop :=
  nnz < USize.size ∧ nnz * nX < USize.size ∧ nI < USize.size / 2

/-- The test of `GetFit` in compiled code: `fitsWord` of the storage of the values and `fits` of the store of the
positions (the constant `true` at run time), and `fitsUSize` of the length (one comparison of scalars). -/
@[inline] def getFit (p : Pattern nI) (vals : Tensor X (Fin p.nnz)) : Bool :=
  fitsUSize nI && fitsWord vals.data && fits p.indices.table

omit [Zero X] in
theorem getFit_spec {p : Pattern nI} {vals : Tensor X (Fin p.nnz)} (h : getFit p vals = true) :
    GetFit nI p.nnz nX := by
  simp only [getFit, Bool.and_eq_true] at h
  have hv := lt_usize_size_half_of_fitsWord h.1.2
  rw [vals.size_data] at hv
  have hx := lt_usize_size_half_of_fits h.2
  exact ⟨Nat.lt_trans hx (Nat.div_lt_self USize.size_pos (by decide)), Nat.lt_of_lt_of_le hv (Nat.div_le_self _ _),
    lt_usize_size_half_of_fitsUSize h.1.1⟩

/-- The entry at the position `v`, on the store `s` of the positions and the values `vals`: `searchSorted`
on `0 ≤ k < nnz` (with the sentinel `nnz`), then `entryAt` of the values. `hnnz`, `hvals`: the sizes fit a
`USize`. The kernel does not mention the length of the vector, so that its compiled copies take no `Nat` but
`nnz`. -/
@[specialize] def getKernel {ι : Type} [IndexInteger ι] {nnz : Nat} (s : Store ι) (hs : size s = nnz)
    (vals : Tensor X (Fin nnz)) (hnnz : nnz < USize.size) (hvals : nnz * nX < USize.size) (v : USize) : X :=
  let nx := nnz.toUSize
  have hnx : nx.toNat = nnz := USize.toNat_toUSize_of_lt _ hnnz
  Tensor.Internal.entryAt vals nx hnx hvals (searchSorted s nx 0 nx (by rw [hnx, hs]) v)

/-- On the store of the positions of `p`, the kernel is the entry found by `findSorted`. -/
theorem getKernel_eq {ι : Type} [IndexInteger ι] (p : Pattern nI) {s : Store ι} {hs : size s = p.nnz}
    (hx : Quot.mk _ (wrap s hs) = p.indices.table) (vals : Tensor X (Fin p.nnz)) (hfit : GetFit nI p.nnz nX)
    (v : USize) :
    getKernel s hs vals hfit.1 hfit.2.1 v =
      Tensor.Internal.entry vals (p.indices.table.findSorted 0 p.nnz v.toNat) := by
  have hnx : p.nnz.toUSize.toNat = p.nnz := USize.toNat_toUSize_of_lt _ hfit.1
  have h := toNat_searchSorted hx (fun i => Nat.lt_trans (p.indices.bounded i) (Nat.lt_of_lt_of_le hfit.2.2 (Nat.div_le_self _ _))) hnx 0 p.nnz.toUSize
    (by rw [hnx, hs]) v
  simp only [USize.toNat_zero, hnx] at h
  have e : p.indices.table.findSorted 0 p.nnz v.toNat = findSortedFn p.nnz 0 p.nnz (entry p.indices.table) v.toNat := by
    unfold IndexArray.findSorted; exact IndexArray.Internal.findSorted_eq _ _ _ _
  refine Tensor.Internal.entryAt_eq vals _ hnx hfit.2.1 _ _ (h.trans ?_)
  simp only [e]
  -- the two `match`es are the statements' own matchers
  rcases findSortedFn p.nnz 0 p.nnz (entry p.indices.table) v.toNat with _ | k <;> rfl

/-- The entry of the sparse vector with the positions `p` and the values `vals` at the `USize` position `v`,
the compiled form of `SparseVector.get`: one match on the storage of the positions, whose branch is one call of
`getKernel`. -/
@[inline] def getUSize (p : Pattern nI) (vals : Tensor X (Fin p.nnz)) (hfit : GetFit nI p.nnz nX)
    (v : USize) : X :=
  matchStorage p.indices.table (fun s hs _ => getKernel s hs vals hfit.1 hfit.2.1 v)
    (matchStorage_wd fun _ _ hx => getKernel_eq p hx vals hfit v)

/-- `getUSize` is the entry found by `findSorted`. -/
theorem getUSize_eq (p : Pattern nI) (vals : Tensor X (Fin p.nnz)) (hfit : GetFit nI p.nnz nX) (v : USize) :
    getUSize p vals hfit v = Tensor.Internal.entry vals (p.indices.table.findSorted 0 p.nnz v.toNat) :=
  matchStorage_eq _ _ (matchStorage_wd fun _ _ hx => getKernel_eq p hx vals hfit v) _
    fun _ _ hx => getKernel_eq p hx vals hfit v

end SparseVector.Internal

end NumLean
