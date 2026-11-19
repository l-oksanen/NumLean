module

public import NumLean.Index.Internal.Pretty
public import NumLean.Loop
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas
public import NumLean.Loop.FoldLemmas
public import NumLean.Index.IndexType
public import NumLean.Index.Instances.IndexType
public import NumLean.Storage.SetElem
public import NumLean.Index.Shape
public import NumLean.Index.ShapeLemmas
public import NumLean.Index.Instances.TensorIndexType
public import NumLean.Index.UntypedIndex
public import NumLean.Interface.ArrayType
public import NumLean.Interface.ArrayTypeLemmas
public import NumLean.Interface.Host.Internal.Array
public import NumLean.Loop.ForAll
public import NumLean.Loop.Internal.ForAllRcoNative

/-!
# Tensors

`Tensor X I` stores one `X` value for every index in `I` in a packed array, and reads and writes
them by index: `xs[i]`, `xs.set i x`.

* `Tensor` (the structure), `offset`, `shape`, `rank`;
* `get`/`getElem`, `head`, `last`; `set`/`setElem`;
* `ext`: two tensors with the same entries are equal;
* `replicate` and `ofFn`, with their defining laws `getElem_replicate` and `getElem_ofFn`.

Conversions are in `Tensor/Convert.lean` (`ofVector`/`toVector`, `ofArray`/`toArray`, `atLayout`,
the equivalences `equivFun` and `flatEquiv`), the routine lemmas and instances in
`Tensor/BasicLemmas.lean`, the flat view of the storage (`flat`, `uget`, `uset`) in
`Tensor/Internal/Flat.lean`.

`getElem_eq_get`, `getElem_mk`, `getComp_getElem_eq_get` and `setElem_eq_set` are lemmas that the
proofs below need; they stay here.

Instances (here): `GetElem` and `SetElem` of a `Tensor` at its own index type `I` and, at low
priority, at an untyped index (`UntypedIndex`): on `Fin n` the raw types `Nat`, `Int`, `Int64`, `Int32`, `USize`;
on `Idx lo hi` `Int`, `Nat`, `Int64`, `Int32`; and an `Idx` or `IdxOf` of other bounds. The normal-form simp
lemmas (`getElem_int_eq_getElem_nat`, `getElem_nat_eq_getElem_int`, `Idx.getElem_eq_getElem_val`,
`IdxOf.getElem_eq_getElem_val`) are in `Tensor/BasicLemmas.lean`. Instances elsewhere:
* `Tensor/BasicLemmas.lean`: `LawfulSetElem (Tensor X I) I`, `Inhabited (Tensor X I)` (the tensor
  of `default`) and `ToString (Tensor X I)`;
* `Tensor/HasFlatRepr.lean`: `HasDefaultFlatRepr` and `HasFlatRepr` of `Tensor X I`, so that a
  tensor is an element of a tensor;
* `Tensor/Instances/CopyInto.lean`: `CopyInto (Tensor X I)`;
* `Tensor/Instances/ScalarOf.lean`: `RealScalarOf` and `ComplexScalarOf` of `Tensor X I`.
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

/-! ### Preliminary definitions and theorems -/

@[inline]
def offset (i : I) : Nat := (IndexType.toFin i).1 * nX

def shape {r shape} [TensorIndexType I nI r shape] (_xs : Tensor X I) : Shape r := shape

def rank {r shape} [TensorIndexType I nI r shape] (_xs : Tensor X I) : Rank := r

/-- An index below `nI * nX` is in bounds of the storage of a tensor. -/
theorem lt_size_data (x : Tensor X I) {k : Nat} (hk : k < nI * nX) : k < ArrayType.size x.data :=
  x.size_data ▸ hk

theorem offset_add_width_le_size (xs : Tensor X I) (i : I) :
    offset (nX := nX) i + nX ≤ ArrayType.size xs.data := by
  rw [xs.size_data]; exact Nat.mul_add_le_mul_of_lt nX (toFin i).2

/-! ### Indexing -/

@[inline]
def get (xs : Tensor X I) (i : I) : X :=
  HasFlatRepr.get xs.data (offset (nX := nX) i) (xs.offset_add_width_le_size i)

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

/-- The run-time body of `get` (`get_eq_getImpl`): the offset is computed in `USize`
(`IndexType.toUSize`) and the block is read with `HasFlatRepr.uget`, with no `Nat` arithmetic. The
branch on `fitsWord` is the constant `true` in compiled code. -/
@[inline]
def getImpl (xs : Tensor X I) (i : I) : X :=
  if h : fitsWord xs.data then
    HasFlatRepr.uget xs.data (IndexType.toUSize i * HasFlatRepr.nXUSize X Ks)
      (by rw [uoffset_toNat xs i h]; exact xs.offset_add_width_le_size i)
  else get xs i

/-- Compiled code reads through `getImpl`. -/
@[csimp] theorem get_eq_getImpl : @get = @getImpl := by
  funext X I Ks K nX nI _ _ _ _ xs i
  unfold getImpl; split
  · rename_i h; rw [HasFlatRepr.uget_eq]; simp only [uoffset_toNat xs i h]; rfl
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

theorem getElem_eq_get (xs : Tensor X I) (i : I) :
    xs[i] = get xs i := by
  rfl

@[simp]
theorem getElem_mk (xs : Ks) (hxs : ArrayType.size xs = nI * nX) (i : I) :
    (Tensor.mk (X:=X) (I:=I) xs hxs)[i]
    =
    HasFlatRepr.get xs (offset (nX := nX) i) ((Nat.mul_add_le_mul_of_lt nX (toFin i).2).trans_eq hxs.symm) :=
  rfl

@[simp]
theorem getComp_getElem_eq_get (xs : Tensor X I) (i : I) (j : Nat) (hj : j < nX) :
    HasFlatRepr.getComp (Ks := Ks) xs[i] j hj
    =
    ArrayType.get xs.data ((toFin i).1 * nX + j) (xs.lt_size_data (Nat.mul_add_lt_mul_of_lt_of_lt_right (toFin i).2 hj)) := by
  rw [getElem_eq_get]
  simp [get, HasFlatRepr.getComp_get_eq_array_get, offset]

/-! ### Setting -/

@[inline]
def set (xs : Tensor X I) (i : I) (x : X) : Tensor X I :=
  { data := HasFlatRepr.set xs.data (offset (nX := nX) i) x (xs.offset_add_width_le_size i)
    size_data := by rw [HasFlatRepr.size_set]; exact xs.size_data }

/-- The run-time body of `set` (`set_eq_setImpl`): the offset is computed in `USize`
(`IndexType.toUSize`) and the block is written with `HasFlatRepr.uset`, with no `Nat` arithmetic. The
branch on `fitsWord` is the constant `true` in compiled code. -/
@[inline]
def setImpl (xs : Tensor X I) (i : I) (x : X) : Tensor X I :=
  if h : fitsWord xs.data then
    { data := HasFlatRepr.uset xs.data (IndexType.toUSize i * HasFlatRepr.nXUSize X Ks) x
        (by rw [uoffset_toNat xs i h]; exact xs.offset_add_width_le_size i)
      size_data := by rw [HasFlatRepr.uset_eq, HasFlatRepr.size_set]; exact xs.size_data }
  else set xs i x

/-- Compiled code writes through `setImpl`. -/
@[csimp] theorem set_eq_setImpl : @set = @setImpl := by
  funext X I Ks K nX nI _ _ _ _ xs i x
  unfold setImpl; split
  · rename_i h
    simp only [set, HasFlatRepr.uset_eq, uoffset_toNat xs i h]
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

theorem setElem_eq_set (xs : Tensor X I) (i : I) (x : X) (h : True) :
    setElem xs i x h = set xs i x := by
  rfl

@[simp]
theorem getElem_set_eq (xs : Tensor X I) (i : I) (x : X) (h : True) :
    (setElem xs i x h)[i] = x := by
  simp [setElem_eq_set, set, offset]

@[simp]
theorem getElem_set_ne (xs : Tensor X I) (i j : I) (x : X)
    (hi : True) (hj : True) (h : i ≠ j) :
    (setElem xs i x hi)[j] = xs[j] := by
  have hne : (IndexType.toFin j).1 ≠ (IndexType.toFin i).1 := fun heq =>
    h ((IndexType.equivFin (I := I)).injective (Fin.ext heq.symm))
  have hsep : offset (nX := nX) j + nX ≤ offset (nX := nX) i ∨
      offset (nX := nX) i + nX ≤ offset (nX := nX) j :=
    Nat.mul_add_le_or_mul_add_le_of_ne nX hne
  simpa [setElem_eq_set, getElem_eq_get, get, set, offset] using
    (HasFlatRepr.get_set_ne xs.data (offset (nX := nX) i) (offset (nX := nX) j) x
      (xs.offset_add_width_le_size i) hsep (xs.offset_add_width_le_size j))

/-! ### Extensionality -/

@[ext]
theorem ext {xs ys : Tensor X I} (h : (i : I) → xs[i] = ys[i]) : xs = ys := by
  rcases xs with ⟨xs, hxs⟩
  rcases ys with ⟨ys, hys⟩
  simp only [mk.injEq]
  apply HasFlatRepr.array_ext (nX := nX) xs ys hxs hys
  intro k j hk hj
  have hi : k < nI := Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt hj)) hk)
  have hcomp := congrArg (fun x => HasFlatRepr.getComp (Ks := Ks) x j hj)
    (h (IndexType.fromFin ⟨k, hi⟩))
  simpa [IndexType.toFin_fromFin, offset] using hcomp

/-! ### Construction -/

def replicate (x : X) : Tensor X I :=
  { data := HasFlatRepr.replicate (Ks := Ks) nI x, size_data := HasFlatRepr.size_replicate nI x }

@[simp]
theorem getElem_replicate (x : X) (i : I) :
    (replicate (X := X) (I := I) x)[i] = x := by
  simp only [getElem_eq_get, get, replicate, offset]
  exact HasFlatRepr.get_replicate_eq nI x _ (toFin i).2

/-- The tensor with entry `f i` at `i`: one `HasFlatRepr.ofFn`, nothing is filled first. -/
@[inline]
def ofFn (f : I → X) : Tensor X I :=
  { data := HasFlatRepr.ofFn (Ks := Ks) nI fun k => f (fromFin k)
    size_data := HasFlatRepr.size_ofFn nI _ }

@[simp]
theorem getElem_ofFn (f : I → X) (i : I) : (ofFn f)[i] = f i := by
  simp only [getElem_eq_get, get, ofFn, offset]
  rw [HasFlatRepr.get_ofFn nI _ _ (toFin i).2]
  simp [IndexType.fromFin_toFin]

end Tensor

end NumLean
