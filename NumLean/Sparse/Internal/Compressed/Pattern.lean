module

public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor
public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Sparse.Internal.SparseVector.Algebra

/-!
# `CompressedPattern`: the layout of CSR and CSC

A compressed matrix with `nOuter` segments (the rows of a CSR matrix, the columns of a CSC matrix) over
inner indices below `nInner` is three flat arrays, as in SuiteSparse: `pointers` (`nOuter + 1`
entries), `indices` (`nnz` entries) and, in `CompressedLayout`, `values` (`nnz` entries). The segment
`o` is the stored positions `pointers[o] ≤ k < pointers[o + 1]`.

The invariant is checked data (`Valid`): the pointers are monotone from `0` to `nnz`, and in every
segment the indices are below `nInner` and strictly increasing (sorted, no duplicate). It is
the same layout for both formats, which differ only in what the outer index means.

A compressed matrix is a ragged array of sparse segments: `Ragged` offsets (`IndexArray.OffsetsValid`
for any storage) together with an inner index array that shares the offsets. `Ragged` is fixed to
`Buffer UInt64` at the pin, so the layout is written here (`NUMLEAN_GAPS.md`).

`find` looks up an inner index in a segment by bisection, `outer` is the segment that holds a stored
position, and `CompressedLayout.get` is the entry at `(o, n)`.
-/

@[expose] public section

namespace NumLean

universe u v

/-- The pointers and indices of a compressed matrix with `nOuter` segments of inner indices below
`nInner`: `nnz` stored entries, the pointers monotone from `0` to `nnz`, and the indices bounded and
strictly increasing within each segment. -/
structure CompressedPattern (nOuter nInner : Nat) where
  /-- The number of stored entries. -/
  nnz : Nat
  /-- The start of every segment, and `nnz` at the end. -/
  pointers : IndexArray (nOuter + 1)
  /-- The inner index of every stored entry. -/
  indices : IndexArray nnz
  pointersValid : pointers.OffsetsValid nnz
  getElem_pointers_last : pointers[nOuter] = nnz
  bounded : indices.Bounded nInner
  sorted : ∀ o : Fin nOuter, indices.Sorted pointers[o.castSucc] pointers[o.succ]

namespace CompressedPattern

section Valid

variable {nOuter nInner k : Nat}

/-- The arrays `pointers` and `indices` are the pointers and indices of a compressed pattern: the four
facts of the fields of `CompressedPattern`. -/
def Valid (nInner : Nat) (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k) : Prop :=
  pointers.OffsetsValid k ∧ pointers[nOuter] = k ∧ indices.Bounded nInner ∧
    ∀ o : Fin nOuter, indices.Sorted pointers[o.castSucc] pointers[o.succ]

/-- `Valid` is decided by the checks of the four facts: `IndexArray.decideOffsetsValid` (one loop), the
last pointer, `IndexArray.decideBounded` (one loop) and `IndexArray.decideSorted` for every segment
(`Nat.decideForallFin`, one loop per segment). A `def` that the instance names, as
`IndexArray.decideBounded`. -/
def decideValid (nInner : Nat) (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k) :
    Decidable (Valid nInner pointers indices) :=
  haveI := IndexArray.decideOffsetsValid k pointers
  haveI : Decidable (pointers[nOuter] = k) := Nat.decEq _ _
  haveI := IndexArray.decideBounded indices nInner
  haveI := Nat.decideForallFin nOuter fun o : Fin nOuter =>
    indices.Sorted pointers[o.castSucc] pointers[o.succ]
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

instance (nInner : Nat) (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k) :
    Decidable (Valid nInner pointers indices) :=
  decideValid nInner pointers indices

/-- The pattern of valid arrays. -/
def ofValid (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k)
    (h : Valid nInner pointers indices) : CompressedPattern nOuter nInner :=
  ⟨k, pointers, indices, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The pattern with the pointers `pointers` and the indices `indices`, if they satisfy the invariant
(`Valid`, checked by `decideValid`). -/
def mk? (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k) :
    Option (CompressedPattern nOuter nInner) :=
  if h : Valid nInner pointers indices then some (ofValid pointers indices h) else none

end Valid

variable {nOuter nInner : Nat}

/-- Equality of patterns: the numbers of entries, then the pointers and the indices, decided by the
loops over the entries. A `def` that the instance names, as `SparseVector.Pattern.decideEq`. -/
def decideEq (p q : CompressedPattern nOuter nInner) : Decidable (p = q) :=
  match p, q with
  | ⟨a, ptr, x, h1, h2, h3, h4⟩, ⟨b, ptr', y, h1', h2', h3', h4'⟩ =>
    if h : a = b then
      match b, h with
      | _, rfl =>
        decidable_of_iff (ptr = ptr' ∧ x = y)
          ⟨fun ⟨e, e'⟩ => by subst e e'; rfl, fun e => by cases e; exact ⟨rfl, rfl⟩⟩
    else
      isFalse fun e => h (by cases e; rfl)

instance : DecidableEq (CompressedPattern nOuter nInner) := decideEq

/-- The pattern with no stored entry: every pointer is `0`. -/
def empty (nOuter nInner : Nat) : CompressedPattern nOuter nInner :=
  let zeros : IndexArray (nOuter + 1) := IndexArray.ofFn 1 (fun _ => 0) (fun _ => Nat.one_pos)
  have hz : ∀ i : Fin (nOuter + 1), zeros[i] = 0 := fun i => IndexArray.getElem_ofFn _ _ _ i
  ⟨0, zeros, IndexArray.ofFn nInner (fun i : Fin 0 => i.elim0) (fun i => i.elim0),
    ⟨Nat.succ_pos _, hz _, fun i hi => Nat.le_of_eq ((hz ⟨i, by omega⟩).trans (hz ⟨i + 1, hi⟩).symm),
      fun i => Nat.le_of_eq (hz i)⟩, hz _, fun i => i.elim0, fun o i => i.elim0⟩

variable (p : CompressedPattern nOuter nInner)

/-- The first stored position of the segment `o`: `pointers[o]`. -/
def start (o : Fin nOuter) : Nat := p.pointers[o.castSucc]

/-- The end of the segment `o`, exclusive: `pointers[o + 1]`. -/
def stop (o : Fin nOuter) : Nat := p.pointers[o.succ]

theorem start_eq (o : Fin nOuter) : p.start o = p.pointers[o.1] := rfl

theorem stop_eq (o : Fin nOuter) : p.stop o = p.pointers[o.1 + 1] := rfl

theorem start_le_stop (o : Fin nOuter) : p.start o ≤ p.stop o :=
  p.pointersValid.le_of_le (Fin.le_def.2 (by simp))

theorem stop_le_nnz (o : Fin nOuter) : p.stop o ≤ p.nnz :=
  p.pointersValid.le_nValues _

theorem start_le_nnz (o : Fin nOuter) : p.start o ≤ p.nnz :=
  (p.start_le_stop o).trans (p.stop_le_nnz o)

/-- The segments follow each other: the end of a segment is at most the start of a later one. -/
theorem stop_le_start {o o' : Fin nOuter} (h : o < o') : p.stop o ≤ p.start o' :=
  p.pointersValid.le_of_le (Fin.le_def.2 (by have := Fin.lt_def.1 h; show o.1 + 1 ≤ o'.1; omega))

theorem start_mono {o o' : Fin nOuter} (h : o ≤ o') : p.start o ≤ p.start o' :=
  p.pointersValid.le_of_le (Fin.le_def.2 (Fin.le_def.1 h))

theorem stop_mono {o o' : Fin nOuter} (h : o ≤ o') : p.stop o ≤ p.stop o' :=
  p.pointersValid.le_of_le (Fin.le_def.2 (Nat.succ_le_succ (Fin.le_def.1 h)))

/-- The position of the inner index `n` among the stored entries of the segment `o`, by binary search
in the sorted indices of the segment. -/
def find (o : Fin nOuter) (n : Nat) : Option (Fin p.nnz) :=
  p.indices.findSorted (p.start o) (p.stop o) n

theorem find_eq_some_iff (o : Fin nOuter) (n : Nat) (k : Fin p.nnz) :
    p.find o n = some k ↔ p.start o ≤ k.1 ∧ k.1 < p.stop o ∧ p.indices[k] = n :=
  IndexArray.findSorted_eq_some_iff (p.sorted o) n k

theorem find_eq_none_iff (o : Fin nOuter) (n : Nat) :
    p.find o n = none ↔ ∀ k : Fin p.nnz, p.start o ≤ k.1 → k.1 < p.stop o → p.indices[k] ≠ n :=
  IndexArray.findSorted_eq_none_iff (p.sorted o) n

/-- Every stored position lies below the end of some segment. -/
theorem exists_lt_stop (k : Fin p.nnz) : ∃ o : Fin nOuter, k.1 < p.stop o := by
  rcases nOuter with _ | m
  · have h0 := p.pointersValid.zero
    have h1 := p.getElem_pointers_last
    exact absurd (h1.symm.trans h0) (by have := k.2; omega)
  · exact ⟨Fin.last m, by
      show k.1 < p.pointers[m + 1]
      rw [p.getElem_pointers_last]
      exact k.2⟩

/-- The segment that holds the stored position `k`: the first segment that ends after `k`. -/
def outer (k : Fin p.nnz) : Fin nOuter :=
  Fin.find (fun o : Fin nOuter => k.1 < p.stop o) (p.exists_lt_stop k)

end CompressedPattern

/-- A compressed matrix: a pattern and the values at its stored entries, `values[k]` at the stored
position `k`. -/
structure CompressedLayout (X : Type u) (nOuter nInner : Nat)
    {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] where
  /-- The pointers and indices. -/
  pattern : CompressedPattern nOuter nInner
  /-- The stored values. -/
  values : Tensor X (Fin pattern.nnz)

namespace CompressedLayout

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- The layout of the pointers, indices and values, if the pointers and indices satisfy the invariant
of `CompressedPattern`. -/
def mk? {k : Nat} (pointers : IndexArray (nOuter + 1)) (indices : IndexArray k)
    (values : Tensor X (Fin k)) : Option (CompressedLayout X nOuter nInner) :=
  if h : CompressedPattern.Valid nInner pointers indices then
    some ⟨CompressedPattern.ofValid pointers indices h, values⟩
  else
    none

/-- The entry at the segment `o` and the inner index `n`: the stored value if `n` is stored in the
segment `o`, found by binary search, and `0` otherwise. -/
def get [Zero X] (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (n : Fin nInner) : X :=
  SparseVector.Internal.entry L.values (L.pattern.find o n.1)

theorem get_of_find_eq_some [Zero X] (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (n : Fin nInner) (k : Fin L.pattern.nnz) (h : L.pattern.find o n.1 = some k) :
    L.get o n = L.values[k] := by
  simp only [get, h, SparseVector.Internal.entry]

theorem get_of_find_eq_none [Zero X] (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (n : Fin nInner) (h : L.pattern.find o n.1 = none) : L.get o n = 0 := by
  simp only [get, h, SparseVector.Internal.entry]

end CompressedLayout

end NumLean
