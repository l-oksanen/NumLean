module

public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Sparse.Internal.SparseVector.Kernels
public import NumLean.Sparse.Internal.SparseVector.ToDense
public import NumLean.Sparse.Internal.SparseVector.OfDense
public import NumLean.Sparse.Internal.SparseVector.OfDenseSpec
public import NumLean.Sparse.SparseVectorPattern
public import NumLean.Sparse.SparseVectorPatternLemmas
public import NumLean.Sparse.Internal.SparseVector.Add
public import NumLean.Sparse.Internal.SparseVector.MergeDispatch
public import NumLean.Storage.HasFlatRepr.Lawful
public import NumLean.Sparse.Internal.SparseVector.AxpySpec
public import NumLean.Sparse.Internal.SparseVector.Dot
public import NumLean.Tensor.IndirectLemmas
public import NumLean.Sparse.Internal.SparseVector.Get

/-!
# `SparseVector X I`: a vector with stored entries at some of its positions

A sparse vector of the index type `I` (with `nI` positions) stores the positions of its nonzero
entries and their values, in the layout of SuiteSparse's sparse vectors: the indices are sorted and
duplicate-free, and `values[k]` is the entry at the position `indices[k]`. The positions that are not
stored are `0`.

## The pattern is checked data

The positions are a `SparseVector.Pattern nI` (`SparseVectorPattern.lean`): sorted, duplicate-free
and bounded by `nI`. The vector owns it, so no type mentions the pattern: there is one type
`SparseVector X I`, and `x.pattern = y.pattern` is decided by comparing the arrays. `mk?` decides the
two facts, `mk pattern values` takes them as proofs. `values` is a flat `Tensor X (Fin nnz)`. The
statements speak `Nat` positions and no signature mentions the width of the index words.

## `x[i]`, `toDense` and `ofDense`

`x[i]` is the stored value if `i` is a stored position and `0` otherwise, found by binary search
(`IndexArray.findSorted`). Compiled code reads through `getImpl` (`@[csimp]`): the index as a machine word
(`IndexType.toUSize`), the bisection on `USize` positions over the unboxed index words, no allocation.
`toDense x : Tensor X I` is `Tensor.ofFn fun i => x[i]`, the meaning that every operation speaks of;
`getElem_toDense_index` and `getElem_toDense_of_forall_ne` characterize it without the search. `ofDense x` is the
pattern `Pattern.filter` of the entries that are not `0`, with the values there. Compiled code runs the scatter
kernel `toDenseImpl` and the compaction kernel `ofDenseImpl` (both `@[csimp]`).

## The algebraic instances

`Zero` (the empty pattern), `SMul K`, `Neg` (both keep the pattern) and `Add` (the merge, on the
sorted union of the two patterns) are instances, because each has its `toDense` theorem
(`toDense_zero`, `toDense_smul`, `toDense_neg`, `toDense_add`). `AddMonoidOps`, `AddGroupOps`,
`LawfulModuleOps` and Mathlib's `Module` are not: their laws fail on the stored pattern, since
`(0 : K) • x` and `-x + x` keep explicit zeros, and two vectors are equal only if their patterns are
equal, so `toDense` of two vectors can agree where the vectors differ. Where the patterns agree,
`addSamePattern` is the sum on the values (`addSamePattern_eq_add`).
-/

@[expose] public section

namespace NumLean

universe u v

/-- A vector of the index type `I`: a pattern (the positions of the stored entries) and the values
at them. Positions outside the pattern are `0`. Two vectors with `x.pattern = y.pattern` store the
same positions. -/
structure SparseVector (X : Type u) (I : Type v)
    {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [IndexType I nI] where
  /-- The positions of the stored entries. -/
  pattern : SparseVector.Pattern nI
  /-- The stored values, `values[k]` at the position `indices[k]`. -/
  values : Tensor X (Fin pattern.nnz)

namespace SparseVector

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

/-- The number of stored entries. -/
abbrev nnz (x : SparseVector X I) : Nat := x.pattern.nnz

/-- The positions of the stored entries. -/
abbrev indices (x : SparseVector X I) : IndexArray x.nnz := x.pattern.indices

/-- The vector with the positions `indices` and the values `values`, if the positions are sorted
without duplicates and below `nI`. -/
def mk? {k : Nat} (indices : IndexArray k) (values : Tensor X (Fin k)) :
    Option (SparseVector X I) :=
  if h : indices.Sorted 0 k ∧ indices.Bounded nI then
    some ⟨⟨k, indices, h.1, h.2⟩, values⟩
  else
    none

section Get

variable [Zero X]

/-- The entry at `i`: the stored value if `i` is a stored position, found by binary search, and `0`
otherwise. -/
def get (x : SparseVector X I) (i : I) : X :=
  match x.indices.findSorted 0 x.nnz (toFin i).1 with
  | some k => x.values[k]
  | none => 0

/-- `x.get i` taking its arguments borrowed: the branch of `getImpl` where the size test fails. It is the body
of `get` written out (more than one call), so that its specialisation stays a call: a specialisation that is
one call is inlined into the caller, and `findSorted` takes the positions owned, so a caller's loop would count
references to the vector. The index conversion `toFin` is in it, out of the caller. -/
@[noinline] def Internal.getCold (x : @& SparseVector X I) (i : @& I) : X :=
  match x.indices.findSorted 0 x.nnz (toFin i).1 with
  | some k => x.values[k]
  | none => 0

/-- The run-time body of `get` (`get_eq_getImpl`): the index goes through `IndexType.toUSize`, and the search
and the value read run on machine words (`SparseVector.Internal.getUSize`: one match on the storage of the
positions, a bisection on `USize` positions over unboxed entries, `HasFlatRepr.uget` of the value, no
allocation). The sizes are tested by `getFit`: `fitsWord` of the storages of the values and of the positions
(the constant `true` in compiled code) and one comparison of scalars on the length `nI`; where that
test fails, the `Nat` search of `get` (`Internal.getCold`) runs. Every argument is read, none consumed. -/
@[inline] def getImpl (x : SparseVector X I) (i : I) : X :=
  if h : Internal.getFit x.pattern x.values then
    Internal.getUSize x.pattern x.values (Internal.getFit_spec h) (IndexType.toUSize i)
  else Internal.getCold x i

/-- `get` is the read `Tensor.Internal.entry` of the value found by the search, the form in which the kernels
state their results. -/
theorem Internal.get_eq_entry (x : SparseVector X I) (i : I) :
    x.get i = Tensor.Internal.entry x.values (x.indices.findSorted 0 x.nnz (toFin i).1) := by
  unfold get Tensor.Internal.entry
  cases x.indices.findSorted 0 x.nnz (toFin i).1 <;> rfl

/-- Compiled code reads `x[i]` through `getImpl`. -/
@[csimp] theorem get_eq_getImpl : @get = @getImpl := by
  funext X I Ks K nX nI _ _ _ _ _ x i
  unfold getImpl
  split
  · rename_i h
    rw [Internal.getUSize_eq, IndexType.toNat_toUSize_of_lt i (Internal.getFit_spec h).2.2,
      Internal.get_eq_entry]
  · rfl

instance : GetElem (SparseVector X I) I X (fun _ _ => True) where
  getElem x i _ := x.get i

theorem getElem_eq_get (x : SparseVector X I) (i : I) : x[i] = x.get i := rfl

/-- The dense vector with the entries `x[i]` (`getElem_toDense`). Compiled code runs `toDenseImpl`
(`Lemmas.toDense_eq_toDenseImpl`), the scatter kernel, `O(nI + nnz)` instead of `nI` searches. -/
def toDense (x : SparseVector X I) : Tensor X I :=
  Tensor.ofFn fun i => x[i]

/-- The run-time body of `toDense` (`Lemmas.toDense_eq_toDenseImpl`): the size rule and one match on the storage
of the indices, which runs the scatter kernel (`Internal/SparseVector/Kernels.lean`) at the entry type of the
storage; where a size does not fit a `USize` the entries are the searches. It is `@[inline]` and generic in `X`,
so that a caller specialises it. -/
@[inline] def toDenseImpl (x : SparseVector X I) : Tensor X I :=
  Internal.toDense x.pattern x.values

/-! ### Proof obligations

The kernel of `toDense` is its formula. -/

/-- Compiled code runs `toDense` as `toDenseImpl`. -/
@[csimp] theorem Lemmas.toDense_eq_toDenseImpl : @toDense = @toDenseImpl := by
  funext X I Ks K nX nI _ _ _ _ _ x
  refine Tensor.Lemmas.ext fun i => ?_
  rw [toDense, toDenseImpl, Tensor.Lemmas.getElem_ofFn, Internal.getElem_toDense, getElem_eq_get,
    Internal.get_eq_entry]

/-- The dense vector has the entries of the sparse one. -/
@[simp] theorem getElem_toDense (x : SparseVector X I) (i : I) : (toDense x)[i] = x[i] :=
  Tensor.Lemmas.getElem_ofFn _ i

/-- The entry of the dense vector at the position `indices[k]` is `values[k]`. -/
theorem getElem_toDense_index (x : SparseVector X I) (k : Fin x.nnz) :
    (toDense x)[(fromFin ⟨x.indices[k], x.pattern.bounded k⟩ : I)] = x.values[k] := by
  rw [getElem_toDense, getElem_eq_get, get, IndexType.toFin_fromFin,
    IndexArray.Lemmas.findSorted_getElem x.pattern.sorted k (Nat.zero_le _) k.2]

/-- A position that is no stored position holds `0`. -/
theorem getElem_toDense_of_forall_ne (x : SparseVector X I) (i : I)
    (h : ∀ k : Fin x.nnz, x.indices[k] ≠ (toFin i).1) : (toDense x)[i] = 0 := by
  rw [getElem_toDense, getElem_eq_get, get,
    IndexArray.Lemmas.findSorted_eq_none_of_forall_ne x.pattern.sorted _ fun k _ _ => h k]

attribute [irreducible] toDense

/-- The sparse vector of the entries of `x` that are not `0` (`!(x[i] == 0)`): the pattern is
`Pattern.filter` of them, the positions in increasing order of `toFin i`, and the values are the entries there.
`toDense_ofDense` says that it stores `x` when `==` is lawful. For `Float64` it is not: `-0.0 == 0.0`, so `-0.0`
is dropped (and `toDense` gives back `0.0`), and `NaN == 0.0` is false, so NaN is kept. Compiled code runs
`ofDenseImpl` (`Lemmas.ofDense_eq_ofDenseImpl`), one pass over the entries. -/
def ofDense [BEq X] (x : Tensor X I) : SparseVector X I :=
  let p := Pattern.filter nI fun k => !(x[(fromFin k : I)] == 0)
  ⟨p, Tensor.ofFn fun j => x[(fromFin p[j] : I)]⟩

/-- The run-time body of `ofDense` (`Lemmas.ofDense_eq_ofDenseImpl`): one pass over the entries pushes the kept
positions, in the entry type that `nI` chooses (`IndexArray.ofFn`'s rule), and the kept values
(`Internal/SparseVector/Kernels.lean`); sortedness and boundedness of the indices are proved from the kernel's
spec (`Internal/SparseVector/OfDenseSpec.lean`), not checked. Where `nI`, `nX` or `nI * nX` does not fit a `USize`
the result is the formula. It is `@[inline]` and generic in `X`, so that a caller specialises it. -/
@[inline] def ofDenseImpl [BEq X] (x : Tensor X I) : SparseVector X I :=
  ⟨(Internal.ofDense x).1, (Internal.ofDense x).2⟩

/-! ### Proof obligations

The kernel of `ofDense` is its formula. -/

/-- Compiled code runs `ofDense` as `ofDenseImpl`. -/
@[csimp] theorem Lemmas.ofDense_eq_ofDenseImpl : @ofDense = @ofDenseImpl := by
  funext X I Ks K nX nI _ _ _ _ _ _ x
  unfold ofDense ofDenseImpl
  rw [Internal.ofDense_eq]
  unfold Internal.ofDenseFormula
  dsimp only
  refine congrArg (SparseVector.mk _) (Tensor.Lemmas.ext fun j => ?_)
  rw [Tensor.Lemmas.getElem_ofFn]
  refine Eq.trans ?_ (Tensor.Lemmas.getElem_ofFn (fun j : Fin (Internal.keptOfDense x).length =>
    x[(fromFin (Internal.keptOfDense x)[j] : I)]) j).symm
  exact congrArg (fun k => x[(fromFin k : I)]) (Fin.ext (Lemmas.Pattern.val_getElem_filter _ j))

/-- Storing the entries of `x` that are not `0` and reading them back gives `x`. -/
theorem toDense_ofDense [BEq X] [LawfulBEq X] (x : Tensor X I) : toDense (ofDense x) = x := by
  let keep : Fin nI → Bool := fun k => !(x[(fromFin k : I)] == 0)
  let p := Pattern.filter nI keep
  let v : SparseVector X I := ⟨p, Tensor.ofFn fun j => x[(fromFin p[j] : I)]⟩
  show toDense v = x
  exact Internal.eq_of_kept_indices x (toDense v) ((List.finRange nI).filter keep) p.indices
    (Lemmas.Pattern.val_getElem_filter keep) p.bounded
    (fun k => by simp [keep])
    (fun j => (getElem_toDense_index v j).trans ((Tensor.Lemmas.getElem_ofFn _ j).trans
      (congrArg (fun k => x[(fromFin k : I)]) (Fin.ext (Lemmas.Pattern.val_getElem_filter keep j)))))
    (fun i h => getElem_toDense_of_forall_ne v i h)

attribute [irreducible] ofDense

/-- The sum of two vectors by a merge: the pattern is the sorted union of the two patterns, and the
value at a union position is `x[k] + y[l]` if it is stored on both sides, and the one stored entry if
it is on one side only (`add_eq`). At run time the output entry type is chosen from `nI`, then one match on
the storage of each index array runs one two-pointer pass over both, which pushes the union positions and the
values together, `O(nnz x + nnz y)`; a one-sided entry is copied, a two-sided one is `X`'s `+` of the two
entries (`Internal/SparseVector/MergeDispatch.lean`). Sortedness and boundedness of the result are proved from
the kernel's specification, not checked. It is `@[inline]` and generic in `X`, so that a caller specialises
it; where a size does not fit a `USize` the result is the formula of `add_eq`. -/
@[inline] def add [Add X] (x y : SparseVector X I) : SparseVector X I :=
  let r := Internal.add x.pattern y.pattern x.values y.values; ⟨r.1, r.2⟩

omit [Zero X] in
/-- `add` stores the sorted union of the patterns, with the values of the merge `mergeList` of the entries of
`x` and `y` (`Internal.addValues`). -/
theorem add_eq [Add X] (x y : SparseVector X I) :
    x.add y = ⟨x.pattern.union y.pattern, Internal.addValues x.pattern y.pattern x.values y.values⟩ :=
  congrArg (fun s : (p : Pattern nI) × Tensor X (Fin p.nnz) => (⟨s.1, s.2⟩ : SparseVector X I))
    (Internal.add_eq x.pattern y.pattern x.values y.values)

instance [Add X] : Add (SparseVector X I) := ⟨add⟩

omit [Zero X] in
/-- `x + y` is `x.add y`. -/
theorem add_def [Add X] (x y : SparseVector X I) : x + y = x.add y := rfl

end Get

/-! ### Operations that keep the pattern

`0` (the empty pattern), `a • x`, `-x` and `addSamePattern` act on the values with the tensor
operations of NumLean and keep the pattern, so they are `O(nnz)` and move no index. `add` (the merge)
changes the pattern. For the missing `AddMonoidOps`, `AddGroupOps` and `LawfulModuleOps` instances see
the module docstring. -/

instance : Zero (SparseVector X I) := ⟨⟨Pattern.empty nI, Tensor.ofFn fun i => i.elim0⟩⟩

/-- `y + a • x` on the pattern of `x`, componentwise: the flat component `q * nX + c` of the result is
`a * x.values.data[k * nX + c] + y.data[q * nX + c]` if the position `q` is the stored position `k`, and
`y.data[q * nX + c]` otherwise (no `a * 0` is added), with the `*` and `+` of the scalar type `K`. The size rule and
one match on the storage of the indices run a scatter-add into `y`'s flat data, in place when `y` is exclusive,
`O(nnz)` (`Internal/SparseVector/Kernels.lean`); where a size does not fit a `USize` the components are the
searches. It is `@[inline]` and generic in `X`, so that a caller specialises it. Its law is `axpy_eq`. -/
@[inline] def axpy [RingOps K] (a : K) (x : SparseVector X I) (y : Tensor X I) : Tensor X I :=
  Internal.axpy a x.pattern x.values y

section Ops

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

/-- `a • x` has the pattern of `x` and the values `a • x.values`. -/
instance : SMul K (SparseVector X I) := ⟨fun a x => ⟨x.pattern, a • x.values⟩⟩

/-- `-x` has the pattern of `x` and the values `-x.values`. -/
instance : Neg (SparseVector X I) := ⟨fun x => ⟨x.pattern, -x.values⟩⟩

/-- The sum of two vectors with the same pattern: the pattern of `x` and the sum of the values
(`Tensor.reindex` moves no data). -/
def addSamePattern (x y : SparseVector X I) (h : x.pattern = y.pattern) : SparseVector X I :=
  ⟨x.pattern, x.values + y.values.reindex (congrArg Pattern.nnz h).symm⟩

omit [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K] in
theorem toDense_zero [Zero X] [Zero K] [HasFlatRepr.LawfulZero X Ks] :
    toDense (0 : SparseVector X I) = 0 :=
  Tensor.Lemmas.ext fun i => (getElem_toDense_of_forall_ne _ i fun k => k.elim0).trans
    (Tensor.Lemmas.getElem_zero i).symm

variable [Zero X] [LawfulRingOps K] [LawfulTensorRingOps Ks K] [HasFlatRepr.LawfulZero X Ks]

theorem toDense_smul [SMul K X] [HasFlatRepr.LawfulSMul K X Ks] (a : K) (x : SparseVector X I) :
    toDense (a • x) = a • toDense x :=
  Tensor.Lemmas.ext fun i => by
    rw [getElem_toDense, Tensor.Lemmas.getElem_smul, getElem_toDense, getElem_eq_get, getElem_eq_get,
      Internal.get_eq_entry, Internal.get_eq_entry]
    exact Tensor.Internal.entry_map x.values (x.indices.findSorted 0 x.nnz (toFin i).1) _ (a • ·)
      (HasFlatRepr.smul_zero_of_flat a) fun k => Tensor.Lemmas.getElem_smul a x.values k

theorem toDense_neg [Neg X] [HasFlatRepr.LawfulNeg X Ks] (x : SparseVector X I) :
    toDense (-x) = -toDense x :=
  Tensor.Lemmas.ext fun i => by
    rw [getElem_toDense, Tensor.Lemmas.getElem_neg, getElem_toDense, getElem_eq_get, getElem_eq_get,
      Internal.get_eq_entry, Internal.get_eq_entry]
    exact Tensor.Internal.entry_map x.values (x.indices.findSorted 0 x.nnz (toFin i).1) _ Neg.neg
      HasFlatRepr.neg_zero_of_flat fun k => Tensor.Lemmas.getElem_neg x.values k

theorem toDense_addSamePattern [Add X] [HasFlatRepr.LawfulAdd X Ks] (x y : SparseVector X I)
    (h : x.pattern = y.pattern) : toDense (x.addSamePattern y h) = toDense x + toDense y := by
  obtain ⟨px, vx⟩ := x
  obtain ⟨py, vy⟩ := y
  cases h
  refine Tensor.Lemmas.ext fun i => ?_
  rw [getElem_toDense, Tensor.Lemmas.getElem_add, getElem_toDense, getElem_toDense, getElem_eq_get,
    getElem_eq_get, getElem_eq_get, Internal.get_eq_entry, Internal.get_eq_entry, Internal.get_eq_entry]
  exact Tensor.Internal.entry_add vx (px.indices.findSorted 0 px.nnz (toFin i).1) vy _
    HasFlatRepr.add_zero_of_flat fun k => Tensor.Lemmas.getElem_add _ _ k

/-- `axpy` is the dense `a • toDense x + y`. -/
theorem axpy_eq [Add X] [SMul K X] [HasFlatRepr.LawfulAdd X Ks] [HasFlatRepr.LawfulSMul K X Ks]
    (a : K) (x : SparseVector X I) (y : Tensor X I) : x.axpy a y = a • toDense x + y :=
  Tensor.Lemmas.ext fun i => by
    have h := congrArg (fun t => t[i]) (Internal.axpy_eq a x.pattern x.values y)
    simp only [Tensor.Lemmas.getElem_add, Tensor.Lemmas.getElem_smul, Internal.toDenseFormula,
      Tensor.Lemmas.getElem_ofFn] at h
    rw [Tensor.Lemmas.getElem_add, Tensor.Lemmas.getElem_smul, getElem_toDense, getElem_eq_get,
      Internal.get_eq_entry]
    exact h

attribute [irreducible] axpy

theorem toDense_add [Add X] [HasFlatRepr.LawfulAdd X Ks] (x y : SparseVector X I) :
    toDense (x + y) = toDense x + toDense y := by
  rw [add_def, add_eq]
  refine Tensor.Lemmas.ext fun i => ?_
  rw [Tensor.Lemmas.getElem_add]
  by_cases hv : (toFin i).1 ∈ x.pattern.union y.pattern
  · rw [getElem_toDense, getElem_toDense, getElem_toDense, getElem_eq_get, getElem_eq_get, getElem_eq_get,
      Internal.get_eq_entry, Internal.get_eq_entry, Internal.get_eq_entry]
    exact Internal.entry_addValues x.pattern y.pattern x.values y.values _ hv
      HasFlatRepr.add_zero_right_of_flat HasFlatRepr.zero_add_of_flat
  · rw [getElem_toDense_of_forall_ne _ i fun k hk => hv ⟨k, hk⟩,
      getElem_toDense_of_forall_ne x i fun k hk => hv (Lemmas.Pattern.mem_union.2 (Or.inl ⟨k, hk⟩)),
      getElem_toDense_of_forall_ne y i fun k hk => hv (Lemmas.Pattern.mem_union.2 (Or.inr ⟨k, hk⟩)),
      HasFlatRepr.add_zero_of_flat]

attribute [irreducible] add

end Ops

end SparseVector

/-! ### Dot product with a dense vector

`x.dot y` gathers the entries of `y` at the stored positions and takes `Tensor.dot` of the
stored values with them. The entry type is in `Type`, as for `Tensor.gather`. -/

namespace SparseVector

variable {X : Type} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [HasDefaultFlatRepr K Ks]

/-- The sesquilinear dot product `∑ star xᵢ * yᵢ` of the sparse vector `x` with the dense vector `y`,
conjugating `x` as `Tensor.dot` conjugates its left argument. Two kernels and no search: the entries of
`y` at the stored positions are gathered (`Tensor.gatherAt`), then `tensorDot` takes the dot
product of the stored values with them, `O(nnz)`. At floats the value is that of `tensorDot` over the
stored entries in increasing order of their positions, each entry's components in their flat order;
the exact law is `dot_eq_dot_toDense`. -/
def dot [RingOps K] [Star K] [TensorRingOps Ks K] (x : SparseVector X I) (y : Tensor X I) : K :=
  x.values.dot ((y.reindex (J := Fin nI) rfl).gatherAt x.indices x.pattern.bounded)

/-- The dot product with a dense vector is the dense dot product of `toDense x` and `y`. -/
theorem dot_eq_dot_toDense [CommRing K] [StarAddMonoid K] [TensorRingOps Ks K]
    [LawfulTensorRingOps Ks K] [Zero X] [HasFlatRepr.LawfulZero X Ks] (x : SparseVector X I)
    (y : Tensor X I) : x.dot y = (toDense x).dot y :=
  Internal.dot_gatherAt_eq_dot (star_zero K) x.values x.indices x.pattern.sorted x.pattern.bounded y
    (toDense x) (getElem_toDense_index x) (getElem_toDense_of_forall_ne x)

end SparseVector

end NumLean
