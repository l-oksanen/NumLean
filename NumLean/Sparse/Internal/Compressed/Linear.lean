/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Compressed
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Tensor.IndirectLemmas
public import NumLean.Sparse.SparseVectorLemmas
public import NumLean.Sparse.Internal.SparseVector.GetEntry

/-!
# Linear positions of the stored entries of a compressed pattern: the proofs

The facts behind `CompressedPattern.toLinear` and `CompressedPattern.ofLinear` (`Sparse/Compressed.lean`), stated
on the arrays so that they do not mention those definitions.

`linearIndices p` is the array of the row-major linear positions `outer k * nInner + indices[k]` of the stored
entries `k` (the indices of `toLinear`), strictly increasing because the segments follow each other and the indices
are sorted within a segment (`sorted_linearIndices`). The search of the linear position `n + nInner * o` among them
is the search of `n` in the segment `o` (`findSorted_linearIndices`). `Internal.linearCompiled p nInner 1 …`, the
expansion `Tensor.Offsets.positions` of the pointers, computes the same array (`linearCompiled_eq_linearIndices`).

`ofLinear q` goes back: the linear position `v` is the inner index `v % nInner` in the segment `v / nInner`, and the
pointers count the positions per segment (`pointersOfLinear`, by `Tensor.countOffsets`). Its arrays are
`outerOfLinear`, `pointersOfLinear` and `indicesOfLinear`, with the pointers as `Tensor.Offsets` (`offsetsOfLinear`) and the
indices as `Tensor.LookupMap` (`mapOfLinear`) that the pattern holds; `sorted_ofLinear` is the invariant, and
`linearIndices_ofLinear` the round trip. `CompressedLayout.Internal.get_ofLinear` says that the layout of a
sparse vector has its entries.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Internal

open Lemmas

variable {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)

/-- The position of every stored entry `k` in the outer and inner index, `outer k * so + indices[k] * si`, all below
`bound`: with `so = nInner`, `si = 1` the row-major linear position, with `so = 1`, `si = nOuter` the position of the
transposed reading, with `so = 1`, `si = 0` the segment of `k`. The storage is chosen from `bound` as in
`IndexArray.ofFn`. It is `Tensor.Offsets.positions` of the pointers, as offsets, and the indices (one pass over the
segments, no search); its law is `getElem_linearCompiled`, after which it is irreducible. -/
def linearCompiled (so si bound : Nat)
    (h : ∀ k : Fin p.nnz, (p.pointers.segmentOf k).1 * so + p.indices.table[k] * si < bound) : IndexArray p.nnz :=
  Tensor.Offsets.positions p.pointers p.indices.table so si bound h

theorem getElem_linearCompiled (so si bound : Nat)
    (h : ∀ k : Fin p.nnz, (p.pointers.segmentOf k).1 * so + p.indices.table[k] * si < bound) (k : Fin p.nnz) :
    (linearCompiled p so si bound h)[k] = (p.pointers.segmentOf k).1 * so + p.indices.table[k] * si := by
  unfold linearCompiled
  rw [Tensor.Lemmas.Offsets.getElem_positions]

/-- The positions are below `bound`. -/
theorem bounded_linearCompiled (so si bound : Nat)
    (h : ∀ k : Fin p.nnz, (p.pointers.segmentOf k).1 * so + p.indices.table[k] * si < bound) :
    (linearCompiled p so si bound h).Bounded bound := fun k => by
  rw [getElem_linearCompiled]
  exact h k

attribute [irreducible] linearCompiled

/-- The row-major linear position of a stored entry is below `nOuter * nInner`. -/
theorem linear_lt (k : Fin p.nnz) : (p.pointers.segmentOf k).1 * nInner + p.indices.table[k] < nOuter * nInner := by
  have hi := p.indices.bounded k
  have ho : (p.pointers.segmentOf k).1 + 1 ≤ nOuter := (p.pointers.segmentOf k).2
  calc (p.pointers.segmentOf k).1 * nInner + p.indices.table[k] < (p.pointers.segmentOf k).1 * nInner + nInner := by omega
    _ = ((p.pointers.segmentOf k).1 + 1) * nInner := (Nat.succ_mul _ _).symm
    _ ≤ nOuter * nInner := Nat.mul_le_mul_right _ ho

/-- `linear_lt` in the form of the bound of `positions nInner 1`. -/
theorem linear_lt_mul_one (k : Fin p.nnz) :
    (p.pointers.segmentOf k).1 * nInner + p.indices.table[k] * 1 < nOuter * nInner := by
  rw [Nat.mul_one]; exact linear_lt p k

/-- The row-major linear positions `outer k * nInner + indices[k]` of the stored entries, in the storage that
the bound `nOuter * nInner` chooses: the indices of `toLinear`. -/
def linearIndices : IndexArray p.nnz :=
  IndexArray.ofFn (nOuter * nInner) (fun k => (p.pointers.segmentOf k).1 * nInner + p.indices.table[k]) (linear_lt p)

theorem getElem_linearIndices (k : Fin p.nnz) :
    (linearIndices p)[k] = (p.pointers.segmentOf k).1 * nInner + p.indices.table[k] :=
  IndexArray.Lemmas.getElem_ofFn _ _ _ k

/-- The row-major linear positions of the stored entries are strictly increasing: the segments
follow each other, and within a segment the indices are sorted and below `nInner`. -/
theorem sorted_linearIndices : (linearIndices p).Sorted 0 p.nnz := by
  intro k k' _ hkk' _
  rw [getElem_linearIndices, getElem_linearIndices]
  rcases Fin.lt_or_eq_of_le (Tensor.Lemmas.Offsets.segmentOf_mono p.pointers (Fin.le_of_lt hkk')) with ho | ho
  · have hi := p.indices.bounded k
    have ho' : (p.pointers.segmentOf k).1 + 1 ≤ (p.pointers.segmentOf k').1 := Fin.lt_def.1 ho
    have : ((p.pointers.segmentOf k).1 + 1) * nInner ≤ (p.pointers.segmentOf k').1 * nInner := Nat.mul_le_mul_right _ ho'
    rw [Nat.succ_mul] at this
    omega
  · have hs := p.sorted (p.pointers.segmentOf k)
    have h1 := Tensor.Lemmas.Offsets.start_segmentOf_le p.pointers k
    have h2 := Tensor.Lemmas.Offsets.lt_finish_segmentOf p.pointers k'
    rw [← ho] at h2
    have := hs k k' h1 hkk' h2
    rw [ho]
    omega

/-- The row-major linear positions are below `nOuter * nInner`. -/
theorem bounded_linearIndices : (linearIndices p).Bounded (nOuter * nInner) :=
  IndexArray.Lemmas.bounded_ofFn _ _ _

/-- The expansion kernel computes the linear positions. -/
theorem linearCompiled_eq_linearIndices :
    linearCompiled p nInner 1 (nOuter * nInner) (linear_lt_mul_one p) = linearIndices p :=
  IndexArray.Lemmas.ext fun k => by
    rw [getElem_linearCompiled, getElem_linearIndices, Nat.mul_one]

theorem sorted_positions :
    (linearCompiled p nInner 1 (nOuter * nInner) (linear_lt_mul_one p)).Sorted 0 p.nnz :=
  (linearCompiled_eq_linearIndices p).symm ▸ sorted_linearIndices p

theorem bounded_positions_linear :
    (linearCompiled p nInner 1 (nOuter * nInner) (linear_lt_mul_one p)).Bounded (nOuter * nInner) :=
  bounded_linearCompiled p _ _ _ _

/-- The search of the linear position `n + nInner * o` among all stored positions is the search of
`n` in the segment `o`. -/
theorem findSorted_linearIndices (o : Fin nOuter) (n : Fin nInner) :
    (linearIndices p).findSorted 0 p.nnz (n.1 + nInner * o.1) = p.find o n.1 := by
  refine Option.ext fun (k : Fin p.nnz) => ?_
  refine (IndexArray.Lemmas.findSorted_eq_some_iff (sorted_linearIndices p) _ k).trans
    (Iff.trans ?_ (CompressedPattern.Lemmas.find_eq_some_iff p o n k).symm)
  rw [getElem_linearIndices, Nat.mul_comm, Nat.add_comm]
  constructor
  · rintro ⟨-, -, h⟩
    -- `n + nInner * o` has the remainder `n` and the quotient `o` by `nInner`.
    have hpos : 0 < nInner := Nat.lt_of_le_of_lt (Nat.zero_le _) n.2
    have e1 := (Nat.div_mod_unique hpos).2 ⟨h, p.indices.bounded k⟩
    have e2 := (Nat.div_mod_unique (d := o.1) hpos).2 ⟨rfl, n.2⟩
    have hn : p.indices.table[k] = n.1 := e1.2.symm.trans e2.2
    have ho : p.pointers.segmentOf k = o := Fin.ext (e1.1.symm.trans e2.1)
    exact ⟨ho ▸ Tensor.Lemmas.Offsets.start_segmentOf_le p.pointers k, ho ▸ Tensor.Lemmas.Offsets.lt_finish_segmentOf p.pointers k, hn⟩
  · rintro ⟨h1, h2, hn⟩
    rw [(Tensor.Lemmas.Offsets.segmentOf_eq_iff p.pointers k o).2 ⟨h1, h2⟩, hn]
    exact ⟨Nat.zero_le _, k.2, rfl⟩

/-! ### From linear positions back to the compressed layout

`ofLinear q` splits every linear position `v` of `q` into the segment `v / nInner` and the inner index
`v % nInner`; the pointers count the positions per segment (`countOffsets`). -/

section OfLinear

variable (q : SparseVector.Pattern (nOuter * nInner))

/-- The segment `v / nInner` of a linear position `v < nOuter * nInner` is below `nOuter`. -/
theorem div_lt_of_linear (i : Fin q.nnz) : q.indices.table[i] / nInner < nOuter :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm nOuter nInner ▸ q.indices.bounded i)

/-- The inner index `v % nInner` of a linear position `v < nOuter * nInner` is below `nInner` (there is
no position when `nInner = 0`). -/
theorem mod_lt_of_linear (i : Fin q.nnz) : q.indices.table[i] % nInner < nInner := by
  have hpos : 0 < nOuter * nInner := Nat.lt_of_le_of_lt (Nat.zero_le _) (q.indices.bounded i)
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hpos)

/-- The segment `v / nInner` of every linear position `v` of `q`. -/
def outerOfLinear : IndexArray q.nnz := q.indices.table.map nOuter (· / nInner) (div_lt_of_linear q)

theorem bounded_outerOfLinear : (outerOfLinear q).Bounded nOuter := fun i => by
  rw [outerOfLinear, IndexArray.Lemmas.getElem_map]
  exact div_lt_of_linear q i

/-- The segments of the linear positions are non-decreasing, since the positions increase. -/
theorem monotone_outerOfLinear : Monotone fun k : Fin q.nnz => (outerOfLinear q)[k] := by
  intro i j hij
  simp only [outerOfLinear, IndexArray.Lemmas.getElem_map]
  rcases Fin.lt_or_eq_of_le hij with h | h
  · exact Nat.div_le_div_right (Nat.le_of_lt (q.sorted i j (Nat.zero_le _) h j.2))
  · rw [h]

/-- The pointers of `ofLinear q`: the number of positions of `q` per segment. -/
def pointersOfLinear : IndexArray (nOuter + 1) :=
  Tensor.countOffsets nOuter (outerOfLinear q) (bounded_outerOfLinear q)

/-- The pointers of `ofLinear q` as offsets: the table `pointersOfLinear q`, valid and ending at `q.nnz`. -/
def offsetsOfLinear : Tensor.Offsets nOuter q.nnz :=
  ⟨pointersOfLinear q, Tensor.Lemmas.offsetsValid_countOffsets _ _ _,
    Tensor.Lemmas.getElem_countOffsets_last _ _ _⟩

/-- The indices of `ofLinear q`: the inner index `v % nInner` of every linear position `v`. -/
def indicesOfLinear : IndexArray q.nnz :=
  q.indices.table.map nInner (· % nInner) (mod_lt_of_linear q)

/-- The indices of `ofLinear q` as a lookup map: they are below `nInner`. -/
def mapOfLinear : Tensor.LookupMap q.nnz nInner :=
  ⟨indicesOfLinear q, fun i => by
    rw [indicesOfLinear, IndexArray.Lemmas.getElem_map]
    exact mod_lt_of_linear q i⟩

/-- The positions of the segment `o` are those of `q` with the quotient `o`. -/
theorem mem_segment_ofLinear (o : Fin nOuter) (k : Fin q.nnz) :
    (pointersOfLinear q)[o.castSucc] ≤ k.1 ∧ k.1 < (pointersOfLinear q)[o.succ] ↔
      q.indices.table[k] / nInner = o.1 := by
  rw [pointersOfLinear, Tensor.Lemmas.countOffsets_le_and_lt_iff _ (monotone_outerOfLinear q), outerOfLinear,
    IndexArray.Lemmas.getElem_map]

/-- The arrays of `ofLinear q` satisfy the invariant: within a segment the positions of `q`
increase and share the quotient by `nInner`, so their remainders increase. -/
theorem sorted_ofLinear :
    CompressedPattern.SortedSegments (offsetsOfLinear q) (mapOfLinear q) := fun o i j hi hij hj => by
  have hdi := (mem_segment_ofLinear q o i).1 ⟨hi, Nat.lt_trans hij hj⟩
  have hdj := (mem_segment_ofLinear q o j).1 ⟨Nat.le_trans hi (Nat.le_of_lt hij), hj⟩
  have hlt := q.sorted i j (Nat.zero_le _) hij j.2
  show (indicesOfLinear q)[i] < (indicesOfLinear q)[j]
  rw [indicesOfLinear, IndexArray.Lemmas.getElem_map, IndexArray.Lemmas.getElem_map]
  have ei := Nat.mod_add_div q.indices.table[i] nInner
  have ej := Nat.mod_add_div q.indices.table[j] nInner
  rw [hdi] at ei
  rw [hdj] at ej
  omega

/-- The compressed pattern of the linear positions `q` of a sparse vector over
`Fin nOuter × Fin nInner`: the position `v` in the segment `v / nInner` at the inner index
`v % nInner`, the pointers by counting the positions per segment. The inverse of `toLinear`
(`toLinear_ofLinear`). -/
def ofLinear : CompressedPattern nOuter nInner :=
  ⟨q.nnz, offsetsOfLinear q, mapOfLinear q, sorted_ofLinear q⟩

theorem nnz_ofLinear : (ofLinear q).nnz = q.nnz := rfl

theorem pointers_ofLinear : (ofLinear q).pointers = offsetsOfLinear q := rfl

theorem getElem_indices_ofLinear (k : Fin (ofLinear q).nnz) :
    (ofLinear q).indices.table[k] = q.indices.table[k.1]'k.2 % nInner :=
  IndexArray.Lemmas.getElem_map nInner (· % nInner) q.indices.table (mod_lt_of_linear q) k

/-- The segment of a stored position of `ofLinear q` is the quotient of its linear position. -/
theorem outer_ofLinear (k : Fin (ofLinear q).nnz) :
    ((ofLinear q).pointers.segmentOf k).1 = q.indices.table[k.1]'k.2 / nInner := by
  have hd := div_lt_of_linear q k
  have hm := (mem_segment_ofLinear q ⟨_, hd⟩ k).2 rfl
  exact congrArg Fin.val
    ((Tensor.Lemmas.Offsets.segmentOf_eq_iff (ofLinear q).pointers k ⟨_, hd⟩).2 hm)

/-- The linear positions of `ofLinear q` are those of `q`. -/
theorem getElem_linearIndices_ofLinear (k : Fin (ofLinear q).nnz) :
    (linearIndices (ofLinear q))[k] = q.indices.table[k.1]'k.2 := by
  rw [getElem_linearIndices, getElem_indices_ofLinear, outer_ofLinear]
  exact Nat.div_add_mod' _ _

theorem linearIndices_ofLinear :
    ((linearIndices (ofLinear q) : IndexArray q.nnz)) = q.indices.table :=
  IndexArray.Lemmas.ext fun k => getElem_linearIndices_ofLinear q k

end OfLinear

end CompressedPattern.Internal

namespace CompressedLayout.Internal

universe u

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- The compressed layout of a sparse vector over `Fin nOuter × Fin nInner` with the linear pattern `q` and the
values `values`: the pattern `CompressedPattern.Internal.ofLinear q`, the values unchanged. -/
def ofLinear (q : SparseVector.Pattern (nOuter * nInner)) (values : Tensor X (Fin q.nnz)) :
    CompressedLayout X nOuter nInner :=
  ⟨CompressedPattern.Internal.ofLinear q, values⟩

/-- The entry of `ofLinear q values` at `(o, n)` is the entry of the sparse vector `⟨q, values⟩` at
`(o, n)`, the linear position `n + nInner * o`. -/
theorem get_ofLinear [Zero X] (q : SparseVector.Pattern (nOuter * nInner))
    (values : Tensor X (Fin q.nnz)) (o : Fin nOuter) (n : Fin nInner) :
    (ofLinear q values).get o n =
      (⟨q, values⟩ : SparseVector X (Fin nOuter × Fin nInner))[(o, n)] := by
  rw [SparseVector.Lemmas.getElem_eq_get, SparseVector.Internal.get_eq_entry, CompressedLayout.Lemmas.get_eq_entry]
  refine congrArg _ ((CompressedPattern.Internal.findSorted_linearIndices
    (CompressedPattern.Internal.ofLinear q) o n).symm.trans ?_)
  exact congrArg (fun x : IndexArray q.nnz => x.findSorted 0 q.nnz (n.1 + nInner * o.1))
    (CompressedPattern.Internal.linearIndices_ofLinear q)

end CompressedLayout.Internal

end NumLean
