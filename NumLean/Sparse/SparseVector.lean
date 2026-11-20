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

`Zero` (the empty pattern), `SMul K`, `Neg` (both keep the pattern) and `Add` (on the sorted union of the
two patterns, compiled as the merge `addImpl`) are instances, because each has its `toDense` theorem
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

/-- Compiled code reads `x[i]` through `getImpl`. -/
@[csimp] theorem get_eq_getImpl : @get = @getImpl := by
  funext X I Ks K nX nI _ _ _ _ _ x i
  unfold getImpl
  split
  · rename_i h
    rw [Internal.getUSize_eq, IndexType.toNat_toUSize_of_lt i (Internal.getFit_spec h).2.2]
    unfold get Tensor.Internal.entry
    cases x.indices.findSorted 0 x.nnz (toFin i).1 <;> rfl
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
  rw [toDense, toDenseImpl, Tensor.Lemmas.getElem_ofFn, Internal.getElem_toDense, getElem_eq_get]
  unfold get Tensor.Internal.entry
  cases x.indices.findSorted 0 x.nnz (toFin i).1 <;> rfl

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

/-- The sum of two vectors: the pattern is the sorted union of the two patterns, and the value at a union
position `i` is `x[i] + y[i]` if `i` is stored on both sides and the one stored entry if it is stored on one side
(no `+ 0`). Compiled code runs `addImpl` (`Lemmas.add_eq_addImpl`), the merge, which computes the same values bit
for bit. -/
def add [Add X] (x y : SparseVector X I) : SparseVector X I :=
  let p := x.pattern.union y.pattern
  ⟨p, Tensor.ofFn fun k =>
    let i : I := fromFin p[k]
    if p[k].1 ∈ x.pattern then (if p[k].1 ∈ y.pattern then x[i] + y[i] else x[i]) else y[i]⟩

end Get

/-- The run-time body of `add` (`Lemmas.add_eq_addImpl`): the output entry type is chosen from `nI`, then one
match on the storage of each index array runs one two-pointer pass over both, which pushes the union positions
and the values together, `O(nnz x + nnz y)`; a one-sided entry is copied, a two-sided one is `X`'s `+` of the two
entries (`Internal/SparseVector/MergeDispatch.lean`). Sortedness and boundedness of the result are proved from the
kernel's specification, not checked. Where a size does not fit a `USize` the result is the formula. It is
`@[inline]` and generic in `X`, so that a caller specialises it. -/
@[inline] def addImpl [Zero X] [Add X] (x y : SparseVector X I) : SparseVector X I :=
  let r := Internal.add x.pattern y.pattern x.values y.values; ⟨r.1, r.2⟩

section Get

variable [Zero X]

/-! ### Proof obligations

The merge computes the formula of `add`. -/

/-- Compiled code runs `add` as `addImpl`. -/
@[csimp] theorem Lemmas.add_eq_addImpl : @add = @addImpl := by
  funext X I Ks K nX nI _ _ _ _ _ _ x y
  unfold add addImpl
  rw [Internal.add_eq]
  unfold Internal.addFormula
  dsimp only
  refine congrArg (SparseVector.mk _) (Tensor.Lemmas.ext fun k => ?_)
  rw [Tensor.Lemmas.getElem_ofFn, Internal.getElem_addValues_eq_ite]
  have e : ∀ (z : SparseVector X I) (j : I),
      z[j] = Tensor.Internal.entry z.values (z.indices.findSorted 0 z.nnz (toFin j).1) := fun z j => by
    show z.get j = _
    unfold get Tensor.Internal.entry
    cases z.indices.findSorted 0 z.nnz (toFin j).1 <;> rfl
  simp only [e, IndexType.toFin_fromFin]
  rfl

instance [Add X] : Add (SparseVector X I) := ⟨add⟩

/-- `x + y` is `x.add y`. -/
theorem add_def [Add X] (x y : SparseVector X I) : x + y = x.add y := rfl

/-- At a position of the union of the patterns, the sum is the sum of the entries if the position is stored on
both sides, and the one stored entry otherwise. -/
theorem getElem_add_of_mem [Add X] (x y : SparseVector X I) (i : I)
    (h : (toFin i).1 ∈ x.pattern.union y.pattern) :
    (x + y)[i] =
      if (toFin i).1 ∈ x.pattern then (if (toFin i).1 ∈ y.pattern then x[i] + y[i] else x[i]) else y[i] := by
  obtain ⟨k, hk⟩ := h
  have hi : (fromFin (x.pattern.union y.pattern)[k] : I) = i := by
    rw [show (x.pattern.union y.pattern)[k] = toFin i from Fin.ext hk, IndexType.fromFin_toFin]
  have hv : (x.pattern.union y.pattern)[k].1 = (toFin i).1 := hk
  rw [add_def]
  unfold add
  dsimp only
  conv_lhs => rw [getElem_eq_get, get, ← hk,
    IndexArray.Lemmas.findSorted_getElem (x.pattern.union y.pattern).sorted k (Nat.zero_le _) k.2]
  dsimp only
  rw [Tensor.Lemmas.getElem_ofFn]
  simp only [hi, hv]

end Get

/-! ### Operations that keep the pattern

`0` (the empty pattern), `a • x`, `-x` and `addSamePattern` act on the values with the tensor
operations of NumLean and keep the pattern, so they are `O(nnz)` and move no index. `add` (the merge)
changes the pattern. For the missing `AddMonoidOps`, `AddGroupOps` and `LawfulModuleOps` instances see
the module docstring. -/

instance : Zero (SparseVector X I) := ⟨⟨Pattern.empty nI, Tensor.ofFn fun i => i.elim0⟩⟩

/-! ### Proof obligations

The side condition of the reads of `axpy`. -/

/-- The component `q % nX` of the block `k` is a component of the values. -/
theorem Lemmas.blockComp_lt_size_data {n : Nat} (v : Tensor X (Fin n)) (q : Fin (nI * nX)) (k : Fin n) :
    k.1 * nX + q.1 % nX < ArrayType.size v.data :=
  Tensor.Lemmas.lt_size_data v (Internal.block_comp_lt n q k)

/-- `y + a • x` on the pattern of `x`, componentwise: the flat component `q` of the result is
`a * x.values.data[k * nX + q % nX] + y.data[q]` if the position `q / nX` is the stored position `k`, and
`y.data[q]` otherwise (no `a * 0` is added), with the `*` and `+` of the scalar type `K`. Its law is `axpy_eq`.
Compiled code runs `axpyImpl` (`Lemmas.axpy_eq_axpyImpl`), a scatter-add into `y`'s flat data, in place when `y`
is exclusive, `O(nnz)`. -/
def axpy [RingOps K] (a : K) (x : SparseVector X I) (y : Tensor X I) : Tensor X I :=
  ⟨ArrayType.ofFn (nI * nX) fun q =>
      match x.indices.findSorted 0 x.nnz (q.1 / nX) with
      | some k =>
        a * ArrayType.get x.values.data (k.1 * nX + q.1 % nX) (Lemmas.blockComp_lt_size_data x.values q k) +
          ArrayType.get y.data q.1 (Tensor.Lemmas.lt_size_data y q.2)
      | none => ArrayType.get y.data q.1 (Tensor.Lemmas.lt_size_data y q.2),
    ArrayType.size_ofFn ..⟩

/-- The run-time body of `axpy` (`Lemmas.axpy_eq_axpyImpl`): the size rule and one match on the storage of the
indices run the scatter-add kernel (`Internal/SparseVector/Kernels.lean`); where a size does not fit a `USize`
the components are the searches. It is `@[inline]` and generic in `X`, so that a caller specialises it. -/
@[inline] def axpyImpl [RingOps K] (a : K) (x : SparseVector X I) (y : Tensor X I) : Tensor X I :=
  Internal.axpy a x.pattern x.values y

/-! ### Proof obligations

The scatter-add computes the formula of `axpy`: the formula `Internal.axpyFormula` of the kernel is the body of
`axpy` at the pattern and the values of `x`. -/

/-- Compiled code runs `axpy` as `axpyImpl`. -/
@[csimp] theorem Lemmas.axpy_eq_axpyImpl : @axpy = @axpyImpl := by
  funext X I Ks K nX nI _ _ _ _ _ a x y
  rw [axpyImpl, Internal.axpy_eq_formula]
  unfold SparseVector.axpy Internal.axpyFormula
  congr 2
  funext q
  rcases x.indices.findSorted 0 x.nnz (q.1 / nX) with _ | k <;> rfl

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

attribute [irreducible] axpy

theorem toDense_add [Add X] [HasFlatRepr.LawfulAdd X Ks] (x y : SparseVector X I) :
    toDense (x + y) = toDense x + toDense y := by
  refine Tensor.Lemmas.ext fun i => ?_
  rw [Tensor.Lemmas.getElem_add, getElem_toDense, getElem_toDense, getElem_toDense]
  have h0 : ∀ z : SparseVector X I, (toFin i).1 ∉ z.pattern → z[i] = 0 := fun z h =>
    (getElem_toDense z i).symm.trans (getElem_toDense_of_forall_ne z i fun k hk => h ⟨k, hk⟩)
  by_cases hv : (toFin i).1 ∈ x.pattern.union y.pattern
  · rw [getElem_add_of_mem x y i hv]
    split_ifs with hx hy
    · rfl
    · rw [h0 y hy, HasFlatRepr.add_zero_right_of_flat]
    · rw [h0 x hx, HasFlatRepr.zero_add_of_flat]
  · rw [h0 (x + y) hv, h0 x fun h => hv (Lemmas.Pattern.mem_union_left h),
      h0 y fun h => hv (Lemmas.Pattern.mem_union_right h), HasFlatRepr.add_zero_of_flat]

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
