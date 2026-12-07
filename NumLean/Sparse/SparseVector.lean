/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Sparse.Internal.SparseVector.Kernels
public import NumLean.Sparse.Internal.SparseVector.ToDenseDispatch
public import NumLean.Sparse.Internal.SparseVector.OfDenseFormula
public import NumLean.Sparse.Internal.SparseVector.OfDenseDispatch
public import NumLean.Sparse.SparseVector.Pattern
public import NumLean.Sparse.SparseVector.PatternLemmas
public import NumLean.Sparse.Internal.SparseVector.MergeFormula
public import NumLean.Sparse.Internal.SparseVector.MergeDispatch
public import NumLean.Storage.HasFlatRepr.Lawful
public import NumLean.Sparse.Internal.SparseVector.AxpyDispatch
public import NumLean.Sparse.Internal.SparseVector.Dot
public import NumLean.Tensor.IndirectLemmas
public import NumLean.Sparse.Internal.SparseVector.Get

/-!
# `SparseVector X I`: a vector with stored entries at some of its positions

A sparse vector of the index type `I` stores the positions of its stored entries (a `SparseVector.Pattern`:
sorted, duplicate-free, below `nI`, `SparseVector/Pattern.lean`) and their values, in the layout of SuiteSparse's
sparse vectors; the positions that are not stored are `0`.

* `SparseVector`, `nnz`, `indices`, `mk?` (checks the pattern), `x[i]` (`get`), `toDense`, `ofDense`.
* `Zero`, `SMul K`, `Neg` and `Add` (on the sorted union of the patterns) are instances, with `addSamePattern`
  for equal patterns; `axpy a x y = a • x + y` for a dense `y`; `dot` with a dense vector. `AddMonoidOps`,
  `AddGroupOps`, `LawfulModuleOps` and Mathlib's `Module` are not: their laws fail on the stored pattern.
* Each operation is its formula; compiled code runs the kernel `getImpl`, `toDenseImpl`, `ofDenseImpl`,
  `addImpl`, `axpyImpl` by `@[csimp]` (the proof obligations, `Lemmas.…_eq_…Impl`).

The laws are in `Sparse/SparseVectorLemmas.lean`, in `SparseVector.Lemmas`: `getElem_toDense` (`toDense x` has the
entries `x[i]`), `getElem_index` and `getElem_of_not_mem` (the stored positions hold the stored values, every
other position `0`), `toDense_ofDense`, `toDense_add`, `toDense_smul`, `toDense_neg`, `toDense_zero`,
`axpy_eq` and `dot_eq_dot_toDense`, `addSamePattern_eq_add`. The kernels are in `Sparse/Internal/SparseVector/`.

The proof obligations kept here are the `@[csimp]` lemmas `Lemmas.get_eq_getImpl`, `Lemmas.toDense_eq_toDenseImpl`,
`Lemmas.ofDense_eq_ofDenseImpl`, `Lemmas.add_eq_addImpl` and `Lemmas.axpy_eq_axpyImpl`, and the side condition
`Lemmas.blockComp_lt_size_data` of `axpy`.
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
  /-- The stored values, `values[k]` at the position `indices.table[k]`. -/
  values : X^[pattern.nnz]

namespace SparseVector

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

/-- The number of stored entries. -/
abbrev nnz (x : SparseVector X I) : Nat := x.pattern.nnz

/-- The positions of the stored entries, as a lookup map into the positions of the vector. -/
abbrev indices (x : SparseVector X I) : Tensor.LookupMap x.nnz nI := x.pattern.indices

/-- The vector with the positions `indices` and the values `values`, if the positions are below `nI`
(`Tensor.LookupMap.mk?`) and sorted without duplicates. -/
def mk? {k : Nat} (indices : IndexArray k) (values : X^[k]) :
    Option (SparseVector X I) :=
  match Tensor.LookupMap.mk? nI indices with
  | some m => if h : m.table.Sorted 0 k then some ⟨⟨k, m, h⟩, values⟩ else none
  | none => none

section Get

variable [Zero X]

/-- The entry at `i`: the stored value if `i` is a stored position, found by binary search, and `0`
otherwise (`Lemmas.getElem_index`, `Lemmas.getElem_of_not_mem`). -/
def get (x : SparseVector X I) (i : I) : X :=
  match x.indices.table.findSorted 0 x.nnz (toFin i).1 with
  | some k => x.values[k]
  | none => 0

/-- `get` with its arguments borrowed: the cold branch of `getImpl`. -/
@[noinline] def Internal.getCold (x : @& SparseVector X I) (i : @& I) : X :=
  match x.indices.table.findSorted 0 x.nnz (toFin i).1 with
  | some k => x.values[k]
  | none => 0

/-- The run-time body of `get` (`Lemmas.get_eq_getImpl`): the search on machine words (`Internal/SparseVector/Get.lean`). -/
@[inline] def getImpl (x : SparseVector X I) (i : I) : X :=
  if h : Internal.getFit x.pattern x.values then
    Internal.getUSize x.pattern x.values (Internal.getFit_spec h) (IndexType.toUSize i)
  else Internal.getCold x i

/-! ### Proof obligations

The kernel of `get` is its formula. -/

/-- Compiled code reads `x[i]` through `getImpl`. -/
@[csimp] theorem Lemmas.get_eq_getImpl : @get = @getImpl := by
  funext X I Ks K nX nI _ _ _ _ _ x i
  unfold getImpl
  split
  · rename_i h
    rw [Internal.getUSize_eq, IndexType.toNat_toUSize_of_lt i (Internal.getFit_spec h).2.2]
    unfold get Tensor.Internal.entry
    cases x.indices.table.findSorted 0 x.nnz (toFin i).1 <;> rfl
  · rfl

instance : GetElem (SparseVector X I) I X (fun _ _ => True) where
  getElem x i _ := x.get i

/-- The dense vector with the entries `x[i]` (`Lemmas.getElem_toDense`), `O(nI + nnz)` at run time
(`toDenseImpl`, a scatter) instead of `nI` searches. -/
def toDense (x : SparseVector X I) : Tensor X I :=
  Tensor.ofFn fun i => x[i]

/-- The run-time body of `toDense` (`Lemmas.toDense_eq_toDenseImpl`): the scatter kernel (`Internal/SparseVector/ToDenseDispatch.lean`). -/
@[inline] def toDenseImpl (x : SparseVector X I) : Tensor X I :=
  Internal.toDense x.pattern x.values

/-! ### Proof obligations

The kernel of `toDense` is its formula. -/

/-- Compiled code runs `toDense` as `toDenseImpl`. -/
@[csimp] theorem Lemmas.toDense_eq_toDenseImpl : @toDense = @toDenseImpl := by
  funext X I Ks K nX nI _ _ _ _ _ x
  refine Tensor.Lemmas.ext fun i => ?_
  rw [toDense, toDenseImpl, Tensor.Lemmas.getElem_ofFn, Internal.getElem_toDense]
  show x.get i = _
  unfold get Tensor.Internal.entry
  cases x.indices.table.findSorted 0 x.nnz (toFin i).1 <;> rfl

attribute [irreducible] toDense

/-- The sparse vector of the entries of `x` that are not `0` (`!(x[i] == 0)`): the pattern is `Pattern.filter` of
them, and the values are the entries there. `Lemmas.toDense_ofDense` says that it stores `x` when `==` is lawful (at
`Float64` `-0.0` is dropped and NaN is kept). `O(nI)` at run time (`ofDenseImpl`). -/
def ofDense [BEq X] (x : Tensor X I) : SparseVector X I :=
  let p := Pattern.filter nI fun k => !(x[(fromFin k : I)] == 0)
  ⟨p, Tensor.ofFn fun j => x[(fromFin p[j] : I)]⟩

/-- The run-time body of `ofDense` (`Lemmas.ofDense_eq_ofDenseImpl`): the compaction kernel (`Internal/SparseVector/Kernels.lean`). -/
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

attribute [irreducible] ofDense

/-- The sum of two vectors: the pattern is the sorted union of the two patterns, and the value at a union position
`i` is `x[i] + y[i]` if `i` is stored on both sides and the one stored entry otherwise (no `+ 0`;
`Lemmas.toDense_add`). `O(nnz x + nnz y)` at run time (`addImpl`, a merge). -/
def add [Add X] (x y : SparseVector X I) : SparseVector X I :=
  let p := x.pattern.union y.pattern
  ⟨p, Tensor.ofFn fun k =>
    let i : I := fromFin p[k]
    if p[k].1 ∈ x.pattern then (if p[k].1 ∈ y.pattern then x[i] + y[i] else x[i]) else y[i]⟩

end Get

/-- The run-time body of `add` (`Lemmas.add_eq_addImpl`): the two-pointer merge (`Internal/SparseVector/MergeDispatch.lean`). -/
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
      z[j] = Tensor.Internal.entry z.values (z.indices.table.findSorted 0 z.nnz (toFin j).1) := fun z j => by
    show z.get j = _
    unfold get Tensor.Internal.entry
    cases z.indices.table.findSorted 0 z.nnz (toFin j).1 <;> rfl
  simp only [e, IndexType.toFin_fromFin]
  rfl

instance [Add X] : Add (SparseVector X I) := ⟨add⟩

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
theorem Lemmas.blockComp_lt_size_data {n : Nat} (v : X^[n]) (q : Fin (nI * nX)) (k : Fin n) :
    k.1 * nX + q.1 % nX < ArrayType.size v.data :=
  Tensor.Lemmas.lt_size_data v (Internal.block_comp_lt n q k)

/-- `y + a • x` on the pattern of `x`, componentwise: the flat component `q` of the result is
`a * x.values.data[k * nX + q % nX] + y.data[q]` if the position `q / nX` is the stored position `k`, and
`y.data[q]` otherwise (no `a * 0` is added), with the `*` and `+` of `K` (`Lemmas.axpy_eq`). `O(nnz)` at run time
(`axpyImpl`, a scatter-add, in place when `y` is exclusive). -/
def axpy [RingOps K] (a : K) (x : SparseVector X I) (y : Tensor X I) : Tensor X I :=
  ⟨ArrayType.ofFn (nI * nX) fun q =>
      match x.indices.table.findSorted 0 x.nnz (q.1 / nX) with
      | some k =>
        a * ArrayType.get x.values.data (k.1 * nX + q.1 % nX) (Lemmas.blockComp_lt_size_data x.values q k) +
          ArrayType.get y.data q.1 (Tensor.Lemmas.lt_size_data y q.2)
      | none => ArrayType.get y.data q.1 (Tensor.Lemmas.lt_size_data y q.2),
    ArrayType.size_ofFn ..⟩

/-- The run-time body of `axpy` (`Lemmas.axpy_eq_axpyImpl`): the scatter-add kernel (`Internal/SparseVector/Kernels.lean`). -/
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
  rcases x.indices.table.findSorted 0 x.nnz (q.1 / nX) with _ | k <;> rfl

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

attribute [irreducible] axpy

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
`y` at the stored positions are gathered (`Tensor.gather` through the lookup map of the stored positions), then `tensorDot` takes the dot
product of the stored values with them, `O(nnz)`. At floats the value is that of `tensorDot` over the
stored entries in increasing order of their positions, each entry's components in their flat order;
the exact law is `Lemmas.dot_eq_dot_toDense`. -/
def dot [RingOps K] [Star K] [TensorRingOps Ks K] (x : SparseVector X I) (y : Tensor X I) : K :=
  x.values.dot ((y.reindex (J := Fin nI) rfl).gather x.pattern.indices)

end SparseVector

end NumLean
