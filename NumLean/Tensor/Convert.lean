module

public import NumLean.Tensor.Basic

/-!
# Converting tensors

`Tensor X I` and its specification: `ofVector`/`toVector` (the `Vector` of its entries in the order
of `toFin`), `ofArray`/`toArray` (tensors of scalars and `Array`), `atLayout` (the entry at the
image of an index tuple under a layout, the reading that the kernel and rounding laws are stated
with), and the equivalences `equivFun` (with the function of the entries) and `flatEquiv` (with the
scalar coordinates of the storage).
-/

@[expose] public section

namespace NumLean

namespace Tensor

variable {X : Type u} {I : Type v}
    {Ks K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

def ofVector (xs : Vector X nI) : Tensor X I :=
  ofFn fun i => xs[IndexType.toFin i]

@[simp]
theorem getElem_ofVector (xs : Vector X nI) (i : I) :
    (ofVector (I := I) xs)[i] = xs[(IndexType.toFin i).1]'(IndexType.toFin i).2 := by
  rw [ofVector, getElem_ofFn]
  rfl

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

/-- The entry of `xs` at the image `m i` of the index tuple `i` under a layout `m` into `h(n)`:
`xs[(m i : Nat)]`, with the bound from the layout. The kernel laws address their operands with it.
(`Tensor.at` is not possible: `at` is a keyword.) -/
def atLayout {n : Nat} {r : Rank} {shape : Shape r} (xs : Tensor X (Fin n)) (m : Layout shape h(n))
    (i : FinHTuple shape) : X :=
  xs[(m i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)

theorem atLayout_def {n : Nat} {r : Rank} {shape : Shape r} (xs : Tensor X (Fin n))
    (m : Layout shape h(n)) (i : FinHTuple shape) :
    xs.atLayout m i = xs[(m i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := rfl

section ScalarFlat

variable {R Rs : Type _} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] {I' : Type _} {n : Nat}
  [IndexType I' n]

/-- The tensor of scalars whose storage is the array `a` (`ArrayType.ofArray`; at `Buffer` this is
`Buffer.ofArray`). The entries are taken in the order of `IndexType.toFin`, i.e. row-major for
products: entry `i` is `a[toFin i]` (`getElem_ofArray`). -/
@[inline]
def ofArray (a : Array R) (h : a.size = n) : Tensor R I' :=
  { data := ArrayType.ofArray a
    size_data := by rw [ArrayType.size_eq, ArrayType.toArray_ofArray, h, Nat.mul_one] }

/-- The scalars of a tensor in storage order (`ArrayType.toArray`); the inverse of `ofArray`. -/
@[inline]
def toArray (x : Tensor R I') : Array R := ArrayType.toArray x.data

@[simp]
theorem size_toArray (x : Tensor R I') : x.toArray.size = n := by
  have := x.size_data
  rw [ArrayType.size_eq, Nat.mul_one] at this
  exact this

@[simp]
theorem toArray_ofArray (a : Array R) (h : a.size = n) :
    (ofArray a h : Tensor R I').toArray = a :=
  ArrayType.toArray_ofArray a

@[simp]
theorem ofArray_toArray (x : Tensor R I') : ofArray x.toArray (size_toArray x) = x := by
  cases x
  simp [ofArray, toArray, ArrayType.ofArray_toArray]

@[simp]
theorem getElem_ofArray (a : Array R) (h : a.size = n) (i : I') :
    (ofArray a h : Tensor R I')[i] = a[(toFin i : ℕ)] := by
  simp only [getElem_eq_get, get]
  refine (ArrayType.get_eq (ArrayType.ofArray a) (offset (nX := 1) i) _).trans ?_
  simp [ArrayType.toArray_ofArray, offset]

end ScalarFlat

/-- Two tensors are equal when their storages agree at every flat index. -/
theorem data_ext {xs ys : Tensor X I}
    (h : ∀ (k : Nat) (hk : k < nI * nX),
      ArrayType.get xs.data k (xs.lt_size_data hk) = ArrayType.get ys.data k (ys.lt_size_data hk)) :
    xs = ys := by
  rcases xs with ⟨xs, hxs⟩
  rcases ys with ⟨ys, hys⟩
  simp only [mk.injEq]
  exact ArrayType.ext (hxs.trans hys.symm) fun k hk => h k (hxs ▸ hk)

/-- The canonical equivalence of a tensor with the function of its entries. -/
def equivFun : Tensor X I ≃ (I → X) where
  toFun x := fun i => x[i]
  invFun := Tensor.ofFn
  left_inv x := by ext i; simp
  right_inv f := by funext i; simp

@[simp]
theorem equivFun_apply (x : Tensor X I) (i : I) : equivFun x i = x[i] := rfl

@[simp]
theorem equivFun_symm_apply (f : I → X) : equivFun.symm f = Tensor.ofFn f := rfl

/-- The canonical equivalence of a tensor with its flat scalar coordinates. -/
def flatEquiv : Tensor X I ≃ (Fin (nI * nX) → K) where
  toFun x k := ArrayType.get x.data k.1 (x.lt_size_data k.2)
  invFun f := ⟨ArrayType.ofFn (nI * nX) f, ArrayType.size_ofFn ..⟩
  left_inv x := by
    apply data_ext
    intro k hk
    simp
  right_inv f := by
    funext k
    simp

@[simp]
theorem flatEquiv_apply_get (x : Tensor X I) (k : Fin (nI * nX)) :
    flatEquiv x k = ArrayType.get x.data k.1 (x.lt_size_data k.2) := rfl

@[simp]
theorem flatEquiv_symm_apply_data (f : Fin (nI * nX) → K) :
    (flatEquiv.symm f : Tensor X I).data = ArrayType.ofFn (nI * nX) f := rfl

end Tensor

end NumLean
