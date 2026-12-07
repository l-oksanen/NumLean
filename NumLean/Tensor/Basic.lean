/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.Internal.Pretty
public import NumLean.Loop
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Loop.FoldLemmas
public import NumLean.Index.IndexType
public import NumLean.Index.IndexTypeLemmas
public import NumLean.Storage.SetElem
public import NumLean.Index.Shape
public import NumLean.Index.ShapeLemmas
public import NumLean.Index.TensorIndexTypeLemmas
public import NumLean.Index.UntypedIndex
public import NumLean.Interface.ArrayType
public import NumLean.Interface.ArrayTypeLemmas
public import NumLean.Interface.Host.Array
public import NumLean.Loop.ForAll
public import NumLean.Loop.Range.RcoLoops
public import Mathlib.Tactic.Ring
public import NumLean.Scalar.ScalarOf

/-!
# Tensors

`Tensor X I` stores one `X` value for every index in `I` in a packed array, and reads and writes
them by index: `xs[i]`, `xs.set i x`.

* `Tensor` (the structure), `offset`, `shape`, `rank`;
* access: `get`/`xs[i]`, `head`, `last`; `set`/`xs[i] := x`;
* construction: `replicate`, `ofFn`;
* conversion: `ofVector`/`toVector` (the entries in the order of `toFin`), `ofArray`/`toArray`
  (tensors of scalars and `Array`), `atLayout` (the entry at the image of an index tuple under a
  layout, the reading that the kernel and rounding laws are stated with);
* reinterpretation of the storage: `reindex` (to an index type of the same cardinality) and
  `reshape` (to the index type of a `Shape`).

The other operations are in `Tensor/Operations.lean` (tensors of tensors, growing, transpose, maps
and reductions), `Tensor/Indirect.lean` (gathers, scatters, bucketing, ragged tensors) and
`Tensor/LinAlg.lean` (products). The theorems about this file are in `Tensor/BasicLemmas.lean`, in
the namespace `Tensor.Lemmas` (`Tensor.Lemmas.getElem_ofFn`, `Tensor.Lemmas.ext`, …), so that `x.`
completion offers the functions only. The flat view of the storage (`flat`, `uget`, `uset`) is in
`Tensor/Internal/Flat.lean`.

Instances (here): `GetElem` and `SetElem` of a `Tensor` at its own index type `I` and, at low
priority, at an untyped index (`UntypedIndex`): on `Fin n` the raw types `Nat`, `Int`, `Int64`, `Int32`, `USize`;
on `Idx lo hi` `Int`, `Nat`, `Int64`, `Int32`; and an `Idx` or `IdxOf` of other bounds. `Inhabited` (the
tensor of `default`), `ToString`, and `RealScalarOf`/`ComplexScalarOf` (the scalar of the storage).
Instances elsewhere:
* `Tensor/BasicLemmas.lean`: `LawfulSetElem (Tensor X I) I`, a law, next to the lemmas it rests on;
* `Tensor/HasFlatRepr.lean`: `HasDefaultFlatRepr` and `HasFlatRepr` of `Tensor X I`, so that a
  tensor is an element of a tensor;
* `Tensor/Algebra/`: the algebraic operations (`+`, `•`, …) and the Mathlib structures;
* `Tensor/Operations.lean`: `CopyInto (Tensor X I)`.
-/

@[expose] public section

namespace NumLean

/-- A length-indexed tensor storing one `X` value for every index in `I`.

The underlying storage `Ks` is unsized; the tensor remembers that it holds the scalar components
of `nI` values of width `nX`: `size_data : ArrayType.size data = nI * nX`. -/
structure Tensor (X : Type u) (I : Type v)
    {Ks K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [IndexType I nI] where
  data : Ks
  size_data : ArrayType.size data = nI * nX

namespace Tensor

variable {X : Type u} {I : Type v}
    {Ks K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

/-- The offset in the storage of the components of entry `i`. -/
@[inline]
def offset (i : I) : Nat := (IndexType.toFin i).1 * nX

/-- The shape of a tensor whose index type has a `TensorIndexType` shape. -/
def shape {r shape} [TensorIndexType I nI r shape] (_xs : Tensor X I) : Shape r := shape

/-- The rank of a tensor whose index type has a `TensorIndexType` shape. -/
def rank {r shape} [TensorIndexType I nI r shape] (_xs : Tensor X I) : Rank := r

/-! ### Proof obligations of the accessors

The bounds that `get` and `set` need, and the `USize` offset of their run-time bodies. -/

namespace Lemmas

/-- An index below `nI * nX` is in bounds of the storage of a tensor. -/
theorem lt_size_data (x : Tensor X I) {k : Nat} (hk : k < nI * nX) : k < ArrayType.size x.data :=
  x.size_data ▸ hk

theorem offset_add_width_le_size (xs : Tensor X I) (i : I) :
    offset (nX := nX) i + nX ≤ ArrayType.size xs.data := by
  rw [xs.size_data]; exact Nat.mul_add_le_mul_of_lt nX (toFin i).2

/-- Under `fitsWord` of the storage, the machine-word offset `toUSize i * nXUSize` is `offset i`. -/
theorem uoffset_toNat (xs : Tensor X I) (i : I) (h : fitsWord xs.data = true) :
    (IndexType.toUSize i * HasFlatRepr.nXUSize X Ks).toNat = offset (nX := nX) i := by
  have h := lt_usize_size_half_of_fitsWord h
  rw [xs.size_data] at h
  have hi : (toFin i).1 * nX < USize.size :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right nX (Nat.le_of_lt (toFin i).2)) (by omega)
  rcases Nat.eq_zero_or_pos nX with h0 | h0
  · subst h0
    rw [HasFlatRepr.nXUSize_eq]
    simp [offset]
  rw [IndexType.toUSize_eq (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right nI h0) h),
    HasFlatRepr.nXUSize_eq]
  show (USize.ofNat (toFin i).1 * USize.ofNat nX).toNat = (toFin i).1 * nX
  rw [← USize.ofNat_mul, USize.toNat_ofNat', Nat.mod_eq_of_lt (by simpa [USize.size] using hi)]

end Lemmas

/-! ### Reading -/

/-- The entry at `i`; written `xs[i]`. -/
@[inline]
def get (xs : Tensor X I) (i : I) : X :=
  HasFlatRepr.get xs.data (offset (nX := nX) i) (Lemmas.offset_add_width_le_size xs i)

/-- The run-time body of `get` (`Lemmas.get_eq_getImpl`): the offset is computed in `USize`
(`IndexType.toUSize`) and the block is read with `HasFlatRepr.uget`, with no `Nat` arithmetic. The
branch on `fitsWord` is the constant `true` in compiled code. -/
@[inline]
def getImpl (xs : Tensor X I) (i : I) : X :=
  if h : fitsWord xs.data then
    HasFlatRepr.uget xs.data (IndexType.toUSize i * HasFlatRepr.nXUSize X Ks)
      (by rw [Lemmas.uoffset_toNat xs i h]; exact Lemmas.offset_add_width_le_size xs i)
  else get xs i

/-- Compiled code reads through `getImpl`. -/
@[csimp] theorem Lemmas.get_eq_getImpl : @get = @getImpl := by
  funext X I Ks K nX nI _ _ _ _ xs i
  unfold getImpl; split
  · rename_i h; rw [HasFlatRepr.uget_eq]; simp only [Lemmas.uoffset_toNat xs i h]; rfl
  · rfl

instance : GetElem (Tensor X I) I X (fun _ _ => True) where
  getElem xs i _ := get xs i

/-- `xs[i']` for an untyped index `i'` of `UntypedIndex I I' dom`, converted to an `I` index.

Low priority: a fully typed index must resolve to the direct instance above, not to this one
through the reflexive `UntypedIndex I I`. -/
instance (priority := low) [UntypedIndex I I' dom] : GetElem (Tensor X I) I' X (fun _ i' => dom i') where
  getElem xs i' h := getElem xs (UntypedIndex.ofRaw (idx := I) i' h) .intro

/-- The first entry of a tensor of length `n + 1`, without a bound hypothesis: for generic code
over a length `n + 1`. -/
def head {n : Nat} (x : Tensor X (Fin (n + 1))) : X := x[0]

/-- The last entry of a tensor of length `n + 1`, without a bound hypothesis: for generic code
over a length `n + 1`. -/
def last {n : Nat} (x : Tensor X (Fin (n + 1))) : X := x[n]

/-! ### Writing -/

/-- The tensor with entry `i` replaced by `x`; written `xs[i] := x` in `do` notation. -/
@[inline]
def set (xs : Tensor X I) (i : I) (x : X) : Tensor X I :=
  { data := HasFlatRepr.set xs.data (offset (nX := nX) i) x (Lemmas.offset_add_width_le_size xs i)
    size_data := by rw [HasFlatRepr.size_set]; exact xs.size_data }

/-- The run-time body of `set` (`Lemmas.set_eq_setImpl`): the offset is computed in `USize`
(`IndexType.toUSize`) and the block is written with `HasFlatRepr.uset`, with no `Nat` arithmetic. The
branch on `fitsWord` is the constant `true` in compiled code. -/
@[inline]
def setImpl (xs : Tensor X I) (i : I) (x : X) : Tensor X I :=
  if h : fitsWord xs.data then
    { data := HasFlatRepr.uset xs.data (IndexType.toUSize i * HasFlatRepr.nXUSize X Ks) x
        (by rw [Lemmas.uoffset_toNat xs i h]; exact Lemmas.offset_add_width_le_size xs i)
      size_data := by rw [HasFlatRepr.uset_eq, HasFlatRepr.size_set]; exact xs.size_data }
  else set xs i x

/-- Compiled code writes through `setImpl`. -/
@[csimp] theorem Lemmas.set_eq_setImpl : @set = @setImpl := by
  funext X I Ks K nX nI _ _ _ _ xs i x
  unfold setImpl; split
  · rename_i h
    simp only [set, HasFlatRepr.uset_eq, Lemmas.uoffset_toNat xs i h]
  · rfl

instance : SetElem (Tensor X I) I X (fun _ _ => True) where
  setElem xs i x _ := set xs i x
  setElem_valid := by intros; simp

/-- `setElem` at an untyped index of `UntypedIndex I I' dom`, converted to an `I` index.

Low priority: a fully typed index must resolve to the direct instance above (see the `GetElem`
instance for untyped indices). -/
instance (priority := low) {I' dom} [ui : UntypedIndex I I' dom] : SetElem (Tensor X I) I' X (fun _ i' => dom i') where
  setElem xs i x h := setElem xs (UntypedIndex.ofRaw (idx := I) i h) x .intro
  setElem_valid := by intros; simp

/-! ### Construction -/

/-- The tensor with every entry equal to `x`. -/
def replicate (x : X) : Tensor X I :=
  { data := HasFlatRepr.replicate (Ks := Ks) nI x, size_data := HasFlatRepr.size_replicate nI x }

/-- The tensor with entry `f i` at `i`: one `HasFlatRepr.ofFn`, nothing is filled first. -/
@[inline]
def ofFn (f : I → X) : Tensor X I :=
  { data := HasFlatRepr.ofFn (Ks := Ks) nI fun k => f (fromFin k)
    size_data := HasFlatRepr.size_ofFn nI _ }

instance [Inhabited X] : Inhabited (Tensor X I) where
  default := replicate default

open TensorIndexType in
instance {I nI r shape} [IndexType I nI] [TensorIndexType I nI r shape] [ToString X] :
    ToString (Tensor X I) where
  toString x := FinHTuple.printTensor shape (fun i => x[fromFinHTuple (I:=I) i])

/-- The real scalar of a tensor is the real scalar of its storage scalar. Nested tensors
`Tensor (Complex64^[2]) (Fin 3)` read the same storage scalar. -/
instance instRealScalarOf {R : Type} [RealScalarOf K R] : RealScalarOf (Tensor X I) R := ⟨⟩

/-- The complex scalar of a tensor is the complex scalar of its storage scalar. -/
instance instComplexScalarOf {C : Type} [ComplexScalarOf K C] : ComplexScalarOf (Tensor X I) C :=
  ⟨⟩

/-! ### Conversion -/

/-- The tensor whose entry `i` is `xs[toFin i]`. -/
def ofVector (xs : Vector X nI) : Tensor X I :=
  ofFn fun i => xs[IndexType.toFin i]

/-- The values of the tensor, in the order of `toFin`. -/
def toVector (xs : Tensor X I) : Vector X nI :=
  Vector.ofFn fun k => xs[(fromFin k : I)]

/-- The entry of `xs` at the image `m i` of the index tuple `i` under a layout `m` into `h(n)`:
`xs[(m i : Nat)]`, with the bound from the layout. The kernel laws address their operands with it.
(`Tensor.at` is not possible: `at` is a keyword.) -/
def atLayout {n : Nat} {r : Rank} {shape : Shape r} (xs : Tensor X (Fin n)) (m : Layout shape h(n))
    (i : FinHTuple shape) : X :=
  xs[(m i : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _)

section ScalarFlat

variable {R Rs : Type _} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] {I' : Type _} {n : Nat}
  [IndexType I' n]

/-- The tensor of scalars whose storage is the array `a` (`ArrayType.ofArray`; at `Buffer` this is
`Buffer.ofArray`). The entries are taken in the order of `IndexType.toFin`, i.e. row-major for
products: entry `i` is `a[toFin i]` (`Lemmas.getElem_ofArray`). -/
@[inline]
def ofArray (a : Array R) (h : a.size = n) : Tensor R I' :=
  { data := ArrayType.ofArray a
    size_data := by rw [ArrayType.size_eq, ArrayType.toArray_ofArray, h, Nat.mul_one] }

/-- The scalars of a tensor in storage order (`ArrayType.toArray`); the inverse of `ofArray`. -/
@[inline]
def toArray (x : Tensor R I') : Array R := ArrayType.toArray x.data

end ScalarFlat

/-! ### Reindexing and reshaping

`reindex` and `reshape` reinterpret the storage under another index type of the same cardinality,
with no copy. `reshape` finds the index type of the target shape with the class `IndexTypeOfShape`
(`Index/Shape.lean`). -/

/-- Tactic used to prove that reshaping a tensor is valid. -/
macro "valid_reshape_tactic" : tactic =>
  `(tactic| (first | simp | decide | ring | (simp; ring) | (cbv; ring)))

section Reindex

variable {J : Type w} {nJ : Nat}

/-- Reinterpret tensor storage with a directly supplied new index type of the same cardinality. -/
def reindex [IndexType J nJ] (x : Tensor X I)
    (matching_size : nI = nJ := by valid_reshape_tactic) : Tensor X J :=
  { data := x.data, size_data := by rw [x.size_data, matching_size] }

/-- Reshape tensor given `shape : Shape r` which is usually given as `h(n₁, ..., nᵣ)` where
`n₁, ..., nᵣ` are the dimension sizes of the new shape.

Examples:
  - `x.reshape h(3,5) : Float64^[3,5]` for `x : Float64^[15]`
  - `A.reshape h(12) : Float64^[12]` for `A : Float64^[4,3]`
  - `A.reshape h(3,2,2) : Float64^[3,2,2]` for `A : Float64^[4,3]`
  - `y.reshape h(m + 1, n) : Float64^[m + 1, n]` for `y : Float64^[m * n + n]`

This function requires a proof `matching_size` that the new shape has the same number of elements
as the old shape. Use `reindex` when the target index type `J` is already known. -/
def reshape {r : Rank} (x : Tensor X I) (shape : Shape r)
    {J} [IndexTypeOfShape shape J] [IndexType J nJ]
    (matching_size : nI = nJ := by valid_reshape_tactic) : Tensor X J :=
  x.reindex (J := J) matching_size

end Reindex

end Tensor

end NumLean
