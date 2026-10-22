module

public import NumLean.Data.FinHTuple
public import NumLean.Interfaces.HasFlatRepr.Basic
public import NumLean.Interfaces.Fold.Lemmas
public import NumLean.Interfaces.IndexType
public import NumLean.Interfaces.SetElem
public import NumLean.Interfaces.TensorIndexType
public import NumLean.Interfaces.UntypedIndex
public import NumLean.Interfaces.ArrayType
public import NumLean.Meta.ForAll.Notation
public import NumLean.Tactic.TBounds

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

def size (_xs : Tensor X I) : Nat := nI

theorem size_eq_card (xs : Tensor X I) : xs.size = nI := rfl

def shape {r shape} [TensorIndexType I nI r shape] (_xs : Tensor X I) := shape

def rank {r shape} [TensorIndexType I nI r shape] (_xs : Tensor X I) := r

theorem offset_add_width_le_nI_mul (i : I) : offset (nX := nX) i + nX ≤ nI * nX := by
  have hi := (toFin i).2
  simp [offset]
  tbounds

theorem offset_add_width_le_size (xs : Tensor X I) (i : I) :
    offset (nX := nX) i + nX ≤ ArrayType.size xs.data := by
  rw [xs.size_data]; exact offset_add_width_le_nI_mul i

theorem index_lt_size (xs : Tensor X I) (i : I) (j : Nat) (hj : j < nX) :
    (toFin i).1 * nX + j < ArrayType.size xs.data := by
  rw [xs.size_data]
  have hi := (toFin i).2
  tbounds

/-! ### Indexing -/

@[inline]
def get (xs : Tensor X I) (i : I) : X :=
  HasFlatRepr.get xs.data (offset (nX := nX) i) (xs.offset_add_width_le_size i)

instance : GetElem (Tensor X I) I X (fun _ _ => True) where
  getElem xs i _ := get xs i

instance [UntypedIndex I I' dom] : GetElem (Tensor X I) I' X (fun _ i' => dom i') where
  getElem xs i' h := getElem xs ((UntypedIndex.equiv (idx := I)).invFun ⟨i',h⟩) .intro

theorem getElem_eq_get (xs : Tensor X I) (i : I) :
    xs[i] = get xs i := by
  rfl

@[simp]
theorem getElem_mk (xs : Ks) (hxs : ArrayType.size xs = nI * nX) (i : I) :
    (Tensor.mk (X:=X) (I:=I) xs hxs)[i]
    =
    HasFlatRepr.get xs ((toFin i).1 * nX) (by
      have hi := (toFin i).2
      rw [hxs]
      tbounds) := by
  rfl

def getComp (xs : Tensor X I) (i : I) (j : Nat) (hj : j < nX) : K :=
  ArrayType.get xs.data ((toFin i).1 * nX + j) (xs.index_lt_size i j hj)

@[simp]
theorem getComp_getElem_eq_get (xs : Tensor X I) (i : I) (j : Nat) (hj : j < nX) :
    HasFlatRepr.getComp (Ks := Ks) xs[i] j hj
    =
    ArrayType.get xs.data ((toFin i).1 * nX + j) (xs.index_lt_size i j hj) := by
  rw [getElem_eq_get]
  simp [get, HasFlatRepr.getComp_get_eq_array_get, offset]

/-! ### Setting -/

@[inline]
def set (xs : Tensor X I) (i : I) (x : X) : Tensor X I :=
  { data := HasFlatRepr.set xs.data (offset (nX := nX) i) x (xs.offset_add_width_le_size i)
    size_data := by rw [HasFlatRepr.size_set]; exact xs.size_data }

instance : SetElem (Tensor X I) I X (fun _ _ => True) where
  setElem xs i x _ := set xs i x
  setElem_valid := by intros; simp

instance {I' dom} [ui : UntypedIndex I I' dom] : SetElem (Tensor X I) I' X (fun _ i' => dom i') where
  setElem xs i x h := setElem xs (ui.equiv.invFun ⟨i,h⟩) x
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
  -- todo: this proof should be seriously simplified
  have hfin : (IndexType.toFin i).1 ≠ (IndexType.toFin j).1 := by
    intro heq
    apply h
    exact (IndexType.equivFin (I := I)).injective (Fin.ext heq)
  have hsep : offset (nX := nX) j + nX ≤ offset (nX := nX) i ∨
      offset (nX := nX) i + nX ≤ offset (nX := nX) j := by
    simp[offset]
    by_cases hij : (IndexType.toFin i).1 < (IndexType.toFin j).1
    · right;
      calc
        offset (nX := nX) i + nX = ((IndexType.toFin i).1 + 1) * nX := by
          simp [offset, Nat.succ_mul]
        _ ≤ (IndexType.toFin j).1 * nX :=
          Nat.mul_le_mul_right nX (Nat.succ_le_of_lt hij)
        _ = offset (nX := nX) j := by simp [offset]
    · have hji : (IndexType.toFin j).1 < (IndexType.toFin i).1 := by
        exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt hij) (Ne.symm hfin)
      left
      calc
        offset (nX := nX) j + nX = ((IndexType.toFin j).1 + 1) * nX := by
          simp [offset, Nat.succ_mul]
        _ ≤ (IndexType.toFin i).1 * nX :=
          Nat.mul_le_mul_right nX (Nat.succ_le_of_lt hji)
        _ = offset (nX := nX) i := by simp [offset]
  simpa [setElem_eq_set, getElem_eq_get, get, set, offset] using
    (HasFlatRepr.get_set_ne xs.data (offset (nX := nX) i) (offset (nX := nX) j) x
      (xs.offset_add_width_le_size i) hsep (xs.offset_add_width_le_size j))

set_option linter.unnecessarySimpa false in
instance : LawfulSetElem (Tensor X I) I where
  getElem_setElem_eq xs i v h := by
    simpa using getElem_set_eq xs i v h
  getElem_setElem_neq xs i j v hi hj hne := by
    simpa using getElem_set_ne xs i j v hi hj hne

/-! ### Extensionality -/

@[ext]
theorem ext {xs ys : Tensor X I} (h : (i : I) → xs[i] = ys[i]) : xs = ys := by
  rcases xs with ⟨xs, hxs⟩
  rcases ys with ⟨ys, hys⟩
  simp only [mk.injEq]
  apply HasFlatRepr.array_ext (nX := nX) xs ys hxs hys
  intro k j hk hj
  have hnX : 0 < nX := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  have hi : k < nI := by
    have : (k + 1) * nX ≤ nI * nX := by rw [Nat.succ_mul]; exact hk
    exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right this hnX)
  have hcomp := congrArg (fun x => HasFlatRepr.getComp (Ks := Ks) x j hj)
    (h (IndexType.fromFin ⟨k, hi⟩))
  simpa [IndexType.toFin_fromFin] using hcomp

theorem extComp {xs ys : Tensor X I}
    (h : (i : I) → (j : Nat) → (hj : j < nX) →
      xs.getComp i j hj = ys.getComp i j hj) : xs = ys := by
  apply ext
  intro i
  apply HasFlatRepr.ext (Ks := Ks)
  intro j hj
  simpa [Tensor.getComp] using h i j hj


/-! ### Construction -/

def replicate (x : X) : Tensor X I :=
  { data := HasFlatRepr.replicate (Ks := Ks) nI x, size_data := HasFlatRepr.size_replicate nI x }

@[simp]
theorem getElem_replicate (x : X) (i : I) :
    (replicate (X := X) (I := I) x)[i] = x := by
  simp only [getElem_eq_get, get, replicate, offset]
  exact HasFlatRepr.get_replicate_eq nI x _ (toFin i).2

instance [Inhabited X] : Inhabited (Tensor X I) where
  default := replicate default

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

def ofVector (xs : Vector X nI) : Tensor X I :=
  ofFn fun i => xs[IndexType.toFin i]

@[simp]
theorem get_ofVector (xs : Vector X nI) (i : I) :
    get (ofVector xs) i = xs[(IndexType.toFin i).1]'(IndexType.toFin i).2 := by
  rw [← getElem_eq_get]
  rw [ofVector, getElem_ofFn]
  rfl

@[simp]
theorem getElem_ofVector (xs : Vector X nI) (i : I) :
    (ofVector (I := I) xs)[i] = xs[(IndexType.toFin i).1]'(IndexType.toFin i).2 := by
  rw [getElem_eq_get]; exact get_ofVector xs i

/-! ### The specification view -/

/-- The values of the tensor, in the order of `toFin`. -/
def toVector (xs : Tensor X I) : Vector X nI :=
  Vector.ofFn fun k => xs[(fromFin k : I)]

@[simp]
theorem getElem_toVector (xs : Tensor X I) (k : Nat) (hk : k < nI) :
    (toVector xs)[k] = xs[(fromFin ⟨k, hk⟩ : I)] := by
  simp [toVector]

@[simp]
theorem toVector_ofVector (xs : Vector X nI) : toVector (ofVector (I := I) xs) = xs := by
  ext k hk
  simp [IndexType.toFin_fromFin]

@[simp]
theorem ofVector_toVector (xs : Tensor X I) : ofVector (toVector xs) = xs := by
  ext i
  simp [IndexType.fromFin_toFin]

theorem toVector_injective : Function.Injective (toVector (X := X) (I := I)) := fun a b h => by
  rw [← ofVector_toVector a, ← ofVector_toVector b, h]

/-- A `Nat` index into a tensor over `Fin n` reads the specification vector. -/
theorem getElem_nat_eq_getElem_toVector {n : Nat} (xs : Tensor X (Fin n)) (idx : Nat) (hidx : idx < n) :
    xs[idx]'hidx = xs.toVector[idx] := by
  rw [getElem_toVector]; rfl

/-- A `Fin` index into a tensor over `Fin n` is the `Nat` index. -/
theorem getElem_fin_eq_getElem_nat {n : Nat} (xs : Tensor X (Fin n)) (k : Fin n) :
    xs[k] = xs[(k.val : Nat)]'k.isLt := by
  rw [getElem_nat_eq_getElem_toVector, getElem_toVector]
  rfl

theorem getElem_nat_congr {n : Nat} (xs : Tensor X (Fin n)) {a b : Nat} (h : a = b)
    (ha : a < n) (hb : b < n) : xs[a]'ha = xs[b]'hb := by
  subst h; rfl

/-- The entry of `xs` at the image `m i` of the index tuple `i` under a layout `m` into `h(n)`:
`xs[(m i : Nat)]`, with the bound from the layout. The kernel laws address their operands with it.
(`Tensor.at` is not possible: `at` is a keyword.) -/
def atLayout {n : Nat} {r : Rank} {shape : Shape r} (xs : Tensor X (Fin n)) (m : Layout shape h(n))
    (i : FinHTuple shape) : X :=
  xs[(m i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)

theorem atLayout_def {n : Nat} {r : Rank} {shape : Shape r} (xs : Tensor X (Fin n))
    (m : Layout shape h(n)) (i : FinHTuple shape) :
    xs.atLayout m i = xs[(m i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := rfl

theorem atLayout_eq_getElem_toVector {n : Nat} {r : Rank} {shape : Shape r}
    (xs : Tensor X (Fin n)) (m : Layout shape h(n)) (i : FinHTuple shape) :
    xs.atLayout m i = xs.toVector[(m i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) :=
  getElem_nat_eq_getElem_toVector xs _ _

/-- At the identity layout, the entry at `fromFin j` is the entry `k` whenever `j = k`. -/
theorem atLayout_id_fromFin {n : Nat} (xs : Tensor X (Fin n))
    (j : Fin (HTuple.numel (h(n) : HTuple Nat _))) (k : Fin n) (hk : j.val = k.val) :
    xs.atLayout (Layout.id h(n)) (fromFin (I := FinHTuple h(n)) j) = xs[k] :=
  (getElem_nat_congr xs ((layout_id_fromFin n j).trans hk) _ k.isLt).trans
    (getElem_fin_eq_getElem_nat xs k).symm

/-- **Reindexing at the identity layout.** A sum over `Fin shape.numel` of entries read at the
identity layout `Layout.id h(n)` through `fromFin` is the sum over `Fin n` of the entries. It is
the step that turns the kernel laws of `TensorRingOps` at `Layout.id` into sums over `Fin n`. -/
theorem sum_id_atLayout {M : Type*} [AddCommMonoid M] {n : Nat} (xs ys : Tensor X (Fin n))
    (f : X → X → M) :
    ∑ j : Fin (HTuple.numel (h(n) : HTuple Nat _)),
        f (xs.atLayout (Layout.id h(n)) (fromFin (I := FinHTuple h(n)) j))
          (ys.atLayout (Layout.id h(n)) (fromFin (I := FinHTuple h(n)) j)) =
      ∑ k : Fin n, f xs[k] ys[k] :=
  Fintype.sum_equiv (finCongr (by simp)) _ _ fun j => by
    rw [atLayout_id_fromFin xs j (Fin.cast (by simp) j) rfl,
      atLayout_id_fromFin ys j (Fin.cast (by simp) j) rfl]
    rfl

/-! ### Flat views and flat access

The scalar components of a tensor are a tensor of scalars: `flat` and `ofFlat` reinterpret the same
storage, only the size proof changes. `uget` and `uset` read and write a component by its flat
`USize` index. -/

section Flat

variable [HasDefaultFlatRepr K Ks]

/-- The scalar components of `xs`, in storage order, as a tensor of scalars. -/
@[inline]
def flat (xs : Tensor X I) : Tensor K (Fin (nI * nX)) :=
  { data := xs.data, size_data := by rw [xs.size_data, Nat.mul_one] }

/-- Group a tensor of scalars into values of `X`. -/
@[inline]
def ofFlat (xs : Tensor K (Fin (nI * nX))) : Tensor X I :=
  { data := xs.data, size_data := by have := xs.size_data; rwa [Nat.mul_one] at this }

@[simp] theorem data_flat (xs : Tensor X I) : (flat xs).data = xs.data := rfl

@[simp] theorem data_ofFlat (xs : Tensor K (Fin (nI * nX))) :
    (ofFlat (X := X) (I := I) xs).data = xs.data := rfl

@[simp]
theorem flat_ofFlat (xs : Tensor K (Fin (nI * nX))) : flat (ofFlat (X := X) (I := I) xs) = xs :=
  rfl

@[simp]
theorem ofFlat_flat (xs : Tensor X I) : ofFlat (flat xs) = xs := rfl

/-- Component `k` of `xs` is element `k` of its storage. -/
theorem getElem_flat (xs : Tensor X I) (k : Fin (nI * nX)) :
    (flat xs)[(k : Fin (nI * nX))] = ArrayType.get xs.data k.1 (by rw [xs.size_data]; exact k.2) := by
  simp [getElem_eq_get, get, flat, offset, IndexType.toFin]
  rfl

end Flat

/-- Component `i` of the storage, by a `USize` index. -/
@[inline]
def uget (xs : Tensor X I) (i : USize) (h : i.toNat < nI * nX) : K :=
  ArrayType.uget xs.data i (by rw [xs.size_data]; exact h)

/-- Replace component `i` of the storage, by a `USize` index. -/
@[inline]
def uset (xs : Tensor X I) (i : USize) (x : K) (h : i.toNat < nI * nX) : Tensor X I :=
  { data := ArrayType.uset xs.data i x (by rw [xs.size_data]; exact h)
    size_data := by rw [ArrayType.size_uset]; exact xs.size_data }

theorem uget_eq (xs : Tensor X I) (i : USize) (h : i.toNat < nI * nX) :
    xs.uget i h = ArrayType.get xs.data i.toNat (by rw [xs.size_data]; exact h) := by
  simp [uget]

theorem data_uset (xs : Tensor X I) (i : USize) (x : K) (h : i.toNat < nI * nX) :
    (xs.uset i x h).data = ArrayType.set xs.data i.toNat x (by rw [xs.size_data]; exact h) := by
  simp [uset]

theorem size_uset_data (xs : Tensor X I) (i : USize) (x : K) (h : i.toNat < nI * nX) :
    ArrayType.size (xs.uset i x h).data = nI * nX := (xs.uset i x h).size_data

theorem uget_uset_eq (xs : Tensor X I) (i : USize) (x : K) (h : i.toNat < nI * nX) :
    (xs.uset i x h).uget i h = x := by
  simp [uget, uset]

theorem uget_uset_ne (xs : Tensor X I) (i j : USize) (x : K) (hi : i.toNat < nI * nX)
    (hj : j.toNat < nI * nX) (hij : i ≠ j) :
    (xs.uset i x hi).uget j hj = xs.uget j hj := by
  simp only [uget, uset]
  exact ArrayType.uget_uset_ne _ _ _ _ _ hij _

section Flat

variable [HasDefaultFlatRepr K Ks]

theorem uget_eq_getElem_flat (xs : Tensor X I) (i : USize) (h : i.toNat < nI * nX) :
    xs.uget i h = (flat xs)[(⟨i.toNat, h⟩ : Fin (nI * nX))] := by
  rw [getElem_flat, uget_eq]

theorem flat_uset (xs : Tensor X I) (i : USize) (x : K) (h : i.toNat < nI * nX) :
    flat (xs.uset i x h) = set (flat xs) (⟨i.toNat, h⟩ : Fin (nI * nX)) x := by
  have hoff : offset (nX := 1) (⟨i.toNat, h⟩ : Fin (nI * nX)) = i.toNat := by
    simp [offset, IndexType.toFin]
  simp only [flat, set, uset, Tensor.mk.injEq, hoff]
  exact ArrayType.uset_eq (Ks := Ks) xs.data i x _

end Flat

open TensorIndexType in
instance {I nI r shape} [IndexType I nI] [TensorIndexType I nI r shape] [ToString X] :
    ToString (Tensor X I) where
  toString x := FinHTuple.printTensor shape (fun i => x[fromFinHTuple (I:=I) i])

end Tensor

end NumLean
