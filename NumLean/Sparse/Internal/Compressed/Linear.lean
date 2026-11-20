module

public import NumLean.Tensor.Compressed
public import NumLean.Tensor.CompressedLemmas
public import NumLean.Tensor.IndirectLemmas
public import NumLean.Tensor.Internal.Compressed.Positions
public import NumLean.Sparse.SparseVectorLemmas
public import NumLean.Sparse.Internal.SparseVector.GetEntry

/-!
# Linear positions of the stored entries of a compressed pattern

`positions so si bound` is the array of `outer k * so + indices[k] * si` over the stored positions
`k`, where `outer k` is the segment of `k`. It is one expansion of the pointers for three uses:

* the row-major linear position of an entry (`so = nInner`, `si = 1`), which `toLinear` is;
* the position in `I × J` of an entry of a CSC matrix, whose segments are columns (`so = 1`,
  `si = nOuter`);
* the segment of every entry (`so = 1`, `si = 0`).

`positions` is the code that runs, as every operation of the template of
`Storage/Internal/IndexArray/Dispatch.lean`: one line, a call of `Internal.positions`
(`Tensor/Internal/Compressed/Positions.lean`), which chooses the output storage from `bound` and dispatches on
the storages of the pointers and of the indices to the expansion kernel. Its meaning is
`getElem_positions` (and `bounded_positions`), after which it is irreducible.

`toLinear` reads the compressed pattern as the pattern of a sparse vector over
`Fin nOuter × Fin nInner`, in the row-major order of `IndexType` (`toFin (o, n) = n + nInner * o`). The stored
positions are in the same order: the segments follow each other and the indices are sorted within a
segment (`sorted_toLinear`). The search in a segment is the search of the linear position
(`findSorted_toLinear`), so the entry of a compressed layout at `(o, n)` is the entry of the sparse
vector of its linear pattern and its values (`CompressedLayout.Lemmas.get_eq_getElem_toLinear`).

`ofLinear` goes back: the linear position `v` is the inner index `v % nInner` in the segment
`v / nInner`, and the pointers count the positions per segment (`Tensor.countOffsets`,
`Tensor/Indirect.lean`; the kernel is in `Tensor/Internal/CountOffsets.lean`). `toLinear_ofLinear` is the round trip, and
`CompressedLayout.Lemmas.get_ofLinear` says that the layout of a sparse vector has its entries.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern

open Lemmas

variable {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)

/-- The position of every stored entry `k` in the outer and inner index, `outer k * so + indices[k] *
si`, all below `bound`: with `so = nInner`, `si = 1` the row-major linear position, with `so = 1`,
`si = nOuter` the position of the transposed reading, with `so = 1`, `si = 0` the segment of `k`. The
storage is chosen from `bound` as in `IndexArray.ofFn`. At run time one test of the bound, then one match
on the storage of the pointers and one on the storage of the indices, then one pass over the segments and
their positions, without a search for the segment of `k` (`Tensor/Internal/Compressed/Positions.lean`). -/
def positions (so si bound : Nat)
    (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound) : IndexArray p.nnz :=
  Internal.positions p so si bound h

@[simp] theorem Lemmas.getElem_positions (so si bound : Nat)
    (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound) (k : Fin p.nnz) :
    (p.positions so si bound h)[k] = (p.outer k).1 * so + p.indices[k] * si :=
  Internal.getElem_positions p so si bound h k

/-- The positions are below `bound`. -/
theorem Lemmas.bounded_positions (so si bound : Nat)
    (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound) :
    (p.positions so si bound h).Bounded bound := fun k => by
  rw [getElem_positions]
  exact h k

attribute [irreducible] positions

/-- The row-major linear position of a stored entry is below `nOuter * nInner`. -/
theorem Lemmas.linear_lt (k : Fin p.nnz) : (p.outer k).1 * nInner + p.indices[k] * 1 < nOuter * nInner := by
  have hi := p.bounded k
  have ho : (p.outer k).1 + 1 ≤ nOuter := (p.outer k).2
  calc (p.outer k).1 * nInner + p.indices[k] * 1 < (p.outer k).1 * nInner + nInner := by omega
    _ = ((p.outer k).1 + 1) * nInner := (Nat.succ_mul _ _).symm
    _ ≤ nOuter * nInner := Nat.mul_le_mul_right _ ho

/-- The row-major linear positions of the stored entries are strictly increasing: the segments
follow each other, and within a segment the indices are sorted and below `nInner`. -/
theorem Lemmas.sorted_toLinear : (p.positions nInner 1 (nOuter * nInner) (CompressedPattern.Lemmas.linear_lt p)).Sorted 0 p.nnz := by
  intro k k' _ hkk' _
  rw [getElem_positions, getElem_positions, Nat.mul_one, Nat.mul_one]
  rcases Fin.lt_or_eq_of_le (CompressedPattern.Lemmas.outer_mono p (Fin.le_of_lt hkk')) with ho | ho
  · have hi := p.bounded k
    have ho' : (p.outer k).1 + 1 ≤ (p.outer k').1 := Fin.lt_def.1 ho
    have : ((p.outer k).1 + 1) * nInner ≤ (p.outer k').1 * nInner := Nat.mul_le_mul_right _ ho'
    rw [Nat.succ_mul] at this
    omega
  · have hs := p.sorted (p.outer k)
    have h1 := CompressedPattern.Lemmas.start_outer_le p k
    have h2 := CompressedPattern.Lemmas.lt_stop_outer p k'
    rw [← ho] at h2
    have := hs k k' h1 hkk' h2
    rw [ho]
    omega

/-- The row-major linear positions are below `nOuter * nInner`. -/
theorem Lemmas.bounded_toLinear :
    (p.positions nInner 1 (nOuter * nInner) (CompressedPattern.Lemmas.linear_lt p)).Bounded (nOuter * nInner) :=
  CompressedPattern.Lemmas.bounded_positions p _ _ _ _

/-- The compressed pattern as the pattern of a sparse vector over `Fin nOuter × Fin nInner`: the
stored position `k` at the row-major linear position `indices[k] + nInner * outer k`
(`getElem_toLinear`), the order of `toFin (o, n) = n + nInner * o` of `IndexType`. -/
def toLinear : SparseVector.Pattern (nOuter * nInner) :=
  ⟨p.nnz, p.positions nInner 1 (nOuter * nInner) (CompressedPattern.Lemmas.linear_lt p), (CompressedPattern.Lemmas.sorted_toLinear p), (CompressedPattern.Lemmas.bounded_toLinear p)⟩

theorem Lemmas.nnz_toLinear : p.toLinear.nnz = p.nnz := rfl

theorem Lemmas.getElem_toLinear (k : Fin p.nnz) :
    p.toLinear.indices[k.1]'k.2 = p.indices[k] + nInner * (p.outer k).1 := by
  change (p.positions nInner 1 (nOuter * nInner) (CompressedPattern.Lemmas.linear_lt p))[k] = _
  rw [getElem_positions, Nat.mul_one, Nat.mul_comm, Nat.add_comm]

/-- The search of the linear position `n + nInner * o` among all stored positions is the search of
`n` in the segment `o`. -/
theorem Lemmas.findSorted_toLinear (o : Fin nOuter) (n : Fin nInner) :
    p.toLinear.indices.findSorted 0 p.nnz (n.1 + nInner * o.1) = p.find o n.1 := by
  refine Option.ext fun (k : Fin p.nnz) => ?_
  refine (IndexArray.Lemmas.findSorted_eq_some_iff (CompressedPattern.Lemmas.sorted_toLinear p) _ k).trans
    (Iff.trans ?_ (CompressedPattern.Lemmas.find_eq_some_iff p o n k).symm)
  rw [getElem_positions, Nat.mul_one, Nat.mul_comm, Nat.add_comm]
  constructor
  · rintro ⟨-, -, h⟩
    -- `n + nInner * o` has the remainder `n` and the quotient `o` by `nInner`.
    have hpos : 0 < nInner := Nat.lt_of_le_of_lt (Nat.zero_le _) n.2
    have e1 := (Nat.div_mod_unique hpos).2 ⟨h, p.bounded k⟩
    have e2 := (Nat.div_mod_unique (d := o.1) hpos).2 ⟨rfl, n.2⟩
    have hn : p.indices[k] = n.1 := e1.2.symm.trans e2.2
    have ho : p.outer k = o := Fin.ext (e1.1.symm.trans e2.1)
    exact ⟨ho ▸ CompressedPattern.Lemmas.start_outer_le p k, ho ▸ CompressedPattern.Lemmas.lt_stop_outer p k, hn⟩
  · rintro ⟨h1, h2, hn⟩
    rw [CompressedPattern.Lemmas.outer_eq_of_mem p k o h1 h2, hn]
    exact ⟨Nat.zero_le _, k.2, rfl⟩

/-! ### From linear positions back to the compressed layout

`ofLinear q` splits every linear position `v` of `q` into the segment `v / nInner` and the inner index
`v % nInner`; the pointers count the positions per segment (`countOffsets`). It is the inverse of
`toLinear` (`toLinear_ofLinear`). -/

section OfLinear

variable (q : SparseVector.Pattern (nOuter * nInner))

/-- The segment `v / nInner` of a linear position `v < nOuter * nInner` is below `nOuter`. -/
theorem Lemmas.div_lt_of_linear (i : Fin q.nnz) : q.indices[i] / nInner < nOuter :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm nOuter nInner ▸ q.bounded i)

/-- The inner index `v % nInner` of a linear position `v < nOuter * nInner` is below `nInner` (there is
no position when `nInner = 0`). -/
theorem Lemmas.mod_lt_of_linear (i : Fin q.nnz) : q.indices[i] % nInner < nInner := by
  have hpos : 0 < nOuter * nInner := Nat.lt_of_le_of_lt (Nat.zero_le _) (q.bounded i)
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hpos)

/-- The segment `v / nInner` of every linear position `v` of `q`. -/
def outerOfLinear : IndexArray q.nnz := q.indices.map nOuter (· / nInner) (div_lt_of_linear q)

theorem Lemmas.bounded_outerOfLinear : (outerOfLinear q).Bounded nOuter := fun i => by
  rw [outerOfLinear, IndexArray.Lemmas.getElem_map]
  exact div_lt_of_linear q i

/-- The segments of the linear positions are non-decreasing, since the positions increase. -/
theorem Lemmas.monotone_outerOfLinear : Monotone fun k : Fin q.nnz => (outerOfLinear q)[k] := by
  intro i j hij
  simp only [outerOfLinear, IndexArray.Lemmas.getElem_map]
  rcases Fin.lt_or_eq_of_le hij with h | h
  · exact Nat.div_le_div_right (Nat.le_of_lt (q.sorted i j (Nat.zero_le _) h j.2))
  · rw [h]

/-- The pointers of `ofLinear q`: the number of positions of `q` per segment. -/
def pointersOfLinear : IndexArray (nOuter + 1) :=
  Tensor.countOffsets nOuter (outerOfLinear q) (bounded_outerOfLinear q)

/-- The indices of `ofLinear q`: the inner index `v % nInner` of every linear position `v`. -/
def indicesOfLinear : IndexArray q.nnz := q.indices.map nInner (· % nInner) (mod_lt_of_linear q)

/-- The positions of the segment `o` are those of `q` with the quotient `o`. -/
theorem Lemmas.mem_segment_ofLinear (o : Fin nOuter) (k : Fin q.nnz) :
    (pointersOfLinear q)[o.castSucc] ≤ k.1 ∧ k.1 < (pointersOfLinear q)[o.succ] ↔
      q.indices[k] / nInner = o.1 := by
  rw [pointersOfLinear, Tensor.Lemmas.countOffsets_le_and_lt_iff _ (monotone_outerOfLinear q), outerOfLinear,
    IndexArray.Lemmas.getElem_map]

/-- The arrays of `ofLinear q` satisfy the invariant: within a segment the positions of `q`
increase and share the quotient by `nInner`, so their remainders increase. -/
theorem Lemmas.valid_ofLinear : Valid nInner (pointersOfLinear q) (indicesOfLinear q) := by
  refine ⟨Tensor.Lemmas.offsetsValid_countOffsets _ _ _, Tensor.Lemmas.getElem_countOffsets_last _ _ _, fun i => ?_,
    fun o i j hi hij hj => ?_⟩
  · rw [indicesOfLinear, IndexArray.Lemmas.getElem_map]
    exact mod_lt_of_linear q i
  · have hdi := (mem_segment_ofLinear q o i).1 ⟨hi, Nat.lt_trans hij hj⟩
    have hdj := (mem_segment_ofLinear q o j).1 ⟨Nat.le_trans hi (Nat.le_of_lt hij), hj⟩
    have hlt := q.sorted i j (Nat.zero_le _) hij j.2
    rw [indicesOfLinear, IndexArray.Lemmas.getElem_map, IndexArray.Lemmas.getElem_map]
    have ei := Nat.mod_add_div q.indices[i] nInner
    have ej := Nat.mod_add_div q.indices[j] nInner
    rw [hdi] at ei
    rw [hdj] at ej
    omega

/-- The compressed pattern of the linear positions `q` of a sparse vector over
`Fin nOuter × Fin nInner`: the position `v` in the segment `v / nInner` at the inner index
`v % nInner`, the pointers by counting the positions per segment. The inverse of `toLinear`
(`toLinear_ofLinear`). -/
def ofLinear : CompressedPattern nOuter nInner :=
  ofValid (pointersOfLinear q) (indicesOfLinear q) (valid_ofLinear q)

theorem Lemmas.nnz_ofLinear : (ofLinear q).nnz = q.nnz := rfl

theorem Lemmas.pointers_ofLinear : (ofLinear q).pointers = pointersOfLinear q := rfl

theorem Lemmas.getElem_indices_ofLinear (k : Fin (ofLinear q).nnz) :
    (ofLinear q).indices[k] = q.indices[k.1]'k.2 % nInner :=
  IndexArray.Lemmas.getElem_map nInner (· % nInner) q.indices (mod_lt_of_linear q) k

/-- The segment of a stored position of `ofLinear q` is the quotient of its linear position. -/
theorem Lemmas.outer_ofLinear (k : Fin (ofLinear q).nnz) :
    ((ofLinear q).outer k).1 = q.indices[k.1]'k.2 / nInner := by
  have hd := div_lt_of_linear q k
  have hm := (mem_segment_ofLinear q ⟨_, hd⟩ k).2 rfl
  exact congrArg Fin.val (CompressedPattern.Lemmas.outer_eq_of_mem (ofLinear q) k ⟨_, hd⟩ hm.1 hm.2)

/-- The linear positions of `ofLinear q` are those of `q`. -/
theorem Lemmas.getElem_toLinear_ofLinear (k : Fin (ofLinear q).nnz) :
    (ofLinear q).toLinear.indices[k.1]'k.2 = q.indices[k.1]'k.2 := by
  rw [getElem_toLinear (ofLinear q) k, getElem_indices_ofLinear, outer_ofLinear]
  exact Nat.mod_add_div _ _

theorem Lemmas.indices_toLinear_ofLinear :
    ((ofLinear q).toLinear.indices : IndexArray q.nnz) = q.indices :=
  IndexArray.Lemmas.ext fun k => getElem_toLinear_ofLinear q k

/-- `toLinear` undoes `ofLinear`. -/
theorem Lemmas.toLinear_ofLinear : (ofLinear q).toLinear = q :=
  SparseVector.Lemmas.Pattern.ext_of_mem fun _ =>
    ⟨fun ⟨k, hk⟩ => ⟨k, (getElem_toLinear_ofLinear q k).symm.trans hk⟩,
      fun ⟨k, hk⟩ => ⟨k, (getElem_toLinear_ofLinear q k).trans hk⟩⟩

end OfLinear

end CompressedPattern

namespace CompressedLayout

universe u

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- The entry of the layout at `(o, n)` is the entry at `(o, n)` of the sparse vector over
`Fin nOuter × Fin nInner` with the linear pattern and the same values. -/
theorem Lemmas.get_eq_getElem_toLinear [Zero X] (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (n : Fin nInner) :
    L.get o n =
      (⟨L.pattern.toLinear, L.values⟩ : SparseVector X (Fin nOuter × Fin nInner))[(o, n)] := by
  rw [SparseVector.Lemmas.getElem_eq_get, SparseVector.Internal.get_eq_entry, CompressedLayout.Lemmas.get_eq_entry]
  exact congrArg _ (CompressedPattern.Lemmas.findSorted_toLinear L.pattern o n).symm

/-- The compressed layout of a sparse vector over `Fin nOuter × Fin nInner` with the linear pattern
`q` and the values `values`: the pattern `CompressedPattern.ofLinear q`, the values unchanged. -/
def ofLinear (q : SparseVector.Pattern (nOuter * nInner)) (values : Tensor X (Fin q.nnz)) :
    CompressedLayout X nOuter nInner :=
  ⟨CompressedPattern.ofLinear q, values⟩

/-- The entry of `ofLinear q values` at `(o, n)` is the entry of the sparse vector `⟨q, values⟩` at
`(o, n)`, the linear position `n + nInner * o`. -/
theorem Lemmas.get_ofLinear [Zero X] (q : SparseVector.Pattern (nOuter * nInner))
    (values : Tensor X (Fin q.nnz)) (o : Fin nOuter) (n : Fin nInner) :
    (ofLinear q values).get o n =
      (⟨q, values⟩ : SparseVector X (Fin nOuter × Fin nInner))[(o, n)] := by
  rw [SparseVector.Lemmas.getElem_eq_get, SparseVector.Internal.get_eq_entry, CompressedLayout.Lemmas.get_eq_entry]
  refine congrArg _ ((CompressedPattern.Lemmas.findSorted_toLinear (CompressedPattern.ofLinear q) o n).symm.trans ?_)
  exact congrArg (fun x : IndexArray q.nnz => x.findSorted 0 q.nnz (n.1 + nInner * o.1))
    (CompressedPattern.Lemmas.indices_toLinear_ofLinear q)

end CompressedLayout

end NumLean
