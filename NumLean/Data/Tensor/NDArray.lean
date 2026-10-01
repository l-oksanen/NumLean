module

public import NumLean.Data.Tensor.Reshape

@[expose] public section

namespace NumLean
namespace Tensor

/-- A densely packed tensor whose rank and shape are stored at runtime.

Unlike `Tensor X I`, an `NDArray X` does not require its index type to be known until a caller
checks its runtime shape.  Its payload remains a `Ks` vector indexed by the exact packed scalar
length, so constructing an `NDArray` never entails conversion through `Array`. -/
structure NDArray (X : Type u)
    {Ks : Nat → Type v} {K : Type w} {nX : Nat}
    [HasDefaultFlatRepr X Ks] [VectorType Ks K] [HasFlatRepr X Ks nX] where
  rank : Rank
  shape : Shape rank
  data : Ks (shape.numel * nX)

namespace NDArray

variable {X : Type u} {Ks : Nat → Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [VectorType Ks K] [HasFlatRepr X Ks nX]

/-- Check raw packed storage against a runtime shape before constructing an `NDArray`. -/
def mk? (rank : Rank) (shape : Shape rank) {n : Nat} (data : Ks n) : Option (NDArray X) :=
  if h : n = shape.numel * nX then
    some { rank, shape, data := h ▸ data }
  else
    none

@[simp]
theorem mk?_eq_some (rank : Rank) (shape : Shape rank) (data : Ks (shape.numel * nX)) :
    mk? rank shape data = some ({ rank, shape, data } : NDArray X) := by
  simp [mk?]

@[simp]
theorem mk?_eq_none {rank : Rank} {shape : Shape rank} {n : Nat} (data : Ks n)
    (h : n ≠ shape.numel * nX) : mk? (X := X) rank shape data = none := by
  simp [mk?, h]

end NDArray

variable {X : Type u} {I : Type v} {Ks : Nat → Type w} {K : Type z} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [VectorType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

theorem tensorShapeSize {r : Rank} {shape : Shape r} [TensorIndexType I nI r shape] :
    nI = shape.numel :=
  let inst : TensorIndexTypeOfRank I nI r shape := inferInstance
  inst.size_eq_shape_size

theorem cast_tensorShapeSize_roundtrip {n m : Nat} (h : n = m) (data : Ks (n * nX)) :
    h.symm ▸ (h ▸ data) = data := by
  cases h
  rfl

theorem cast_tensorShapeSize_roundtrip_symm {n m : Nat} (h : n = m) (data : Ks (m * nX)) :
    h ▸ (h.symm ▸ data) = data := by
  cases h
  rfl

/-- Forget a statically known tensor index while retaining its packed storage unchanged. -/
def toNDArray {r : Rank} {shape : Shape r} [TensorIndexType I nI r shape]
    (xs : Tensor X I) : NDArray X :=
  { rank := r
    shape := shape
    data := tensorShapeSize (I := I) ▸ xs.data }

/-- Check whether runtime tensor metadata matches a requested statically indexed tensor. -/
def NDArray.toTensor? {r : Rank} {targetShape : Shape r} [TensorIndexType I nI r targetShape]
    : (xs : NDArray X) → Option (Tensor X I)
  | ⟨runtimeRank, runtimeShape, data⟩ =>
  if hr : runtimeRank = r then
    let runtimeShape' : Shape r := hr ▸ runtimeShape
    let runtimeData : Ks (runtimeShape'.numel * nX) := by
      cases hr
      exact data
    letI : DecidableEq (Shape r) := fun x y => HTuple.decEq x y
    if hs : runtimeShape' = targetShape then
      let packed : Ks (targetShape.numel * nX) := hs ▸ runtimeData
      let hsize : nI = targetShape.numel := tensorShapeSize (I := I)
      some { data := hsize.symm ▸ packed }
    else none
  else none

/-- Run a statically indexed continuation when an `NDArray` has the requested shape. -/
def NDArray.withTensor {r : Rank} (xs : NDArray X) (shape : Shape r)
    (k : Tensor X (indexTypeOfShape shape) → α) : Option α :=
  Option.map k (xs.toTensor? (I := indexTypeOfShape shape))

@[simp]
theorem toTensor?_toNDArray {r : Rank} {shape : Shape r} [TensorIndexType I nI r shape]
    (xs : Tensor X I) : (xs.toNDArray).toTensor? (I := I) = some xs := by
  unfold NDArray.toTensor? toNDArray
  dsimp
  simp only [↓reduceDIte, ↓reduceIte]
  apply congrArg some
  cases xs with
  | mk data =>
      simp only [Tensor.mk.injEq]
      exact cast_tensorShapeSize_roundtrip (tensorShapeSize (I := I)) data

theorem NDArray.toTensor?_eq_none_of_rank_ne {r : Rank} {shape : Shape r}
    [TensorIndexType I nI r shape] (xs : NDArray X) (h : xs.rank ≠ r) :
    xs.toTensor? (I := I) = none := by
  simp [NDArray.toTensor?, h]

theorem NDArray.toTensor?_eq_none_of_shape_ne {r : Rank} {shape shape' : Shape r}
    [TensorIndexType I nI r shape] (data : Ks (shape'.numel * nX)) (h : shape' ≠ shape) :
    ({ rank := r, shape := shape', data } : NDArray X).toTensor? (I := I) = none := by
  simp [NDArray.toTensor?, h]

/-- Converting runtime metadata which exactly matches a tensor shape succeeds, without changing
the packed payload. -/
theorem NDArray.toTensor?_mk_self {r : Rank} {shape : Shape r}
    [TensorIndexType I nI r shape] (data : Ks (shape.numel * nX)) :
    ({ rank := r, shape, data } : NDArray X).toTensor? (I := I) =
      some { data := (tensorShapeSize (I := I)).symm ▸ data } := by
  unfold NDArray.toTensor?
  simp only [↓reduceDIte]

/-- A successful checked conversion preserves both the runtime metadata and packed payload. -/
theorem NDArray.toNDArray_of_toTensor?_eq_some {r : Rank} {shape : Shape r}
    [TensorIndexType I nI r shape] (xs : NDArray X) (t : Tensor X I)
    (h : xs.toTensor? (I := I) = some t) :
    t.toNDArray = xs := by
  rcases xs with ⟨runtimeRank, runtimeShape, data⟩
  ·
    unfold NDArray.toTensor? at h
    dsimp at h
    by_cases hr : runtimeRank = r
    · rename_i hr
      rw [dite_eq_left hr] at h
      cases hr
      dsimp at h
      by_cases hs : runtimeShape = shape
      ·
        rw [dite_eq_left hs] at h
        cases hs
        dsimp at h
        have ht := Option.some.inj h
        subst t
        unfold toNDArray
        simp only [NDArray.mk.injEq]
        constructor
        · trivial
        constructor
        · rfl
        · exact heq_of_eq
            (cast_tensorShapeSize_roundtrip_symm (tensorShapeSize (I := I)) data)
      · rw [dite_eq_right hs] at h
        cases h
    · rw [dite_eq_right hr] at h
      cases h

theorem NDArray.withTensor_eq_some {r : Rank} (xs : NDArray X) (shape : Shape r)
    (k : Tensor X (indexTypeOfShape shape) → α) (tensor : Tensor X (indexTypeOfShape shape))
    (h : xs.toTensor? (I := indexTypeOfShape shape) = some tensor) :
    xs.withTensor shape k = some (k tensor) := by
  simp [NDArray.withTensor, h]

/-- A successful runtime-shape continuation receives a tensor with exactly the `NDArray`'s
metadata and packed payload. -/
theorem NDArray.withTensor_eq_some_data {r : Rank} (xs : NDArray X) (shape : Shape r)
    (k : Tensor X (indexTypeOfShape shape) → α) (y : α)
    (h : xs.withTensor shape k = some y) :
    ∃ t, t.toNDArray = xs ∧ y = k t := by
  unfold NDArray.withTensor at h
  cases ht : xs.toTensor? (I := indexTypeOfShape shape) with
  | none => simp [ht] at h
  | some t =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      exact ⟨t, NDArray.toNDArray_of_toTensor?_eq_some xs t ht, h.symm⟩

/-- A runtime-shape continuation is present precisely when the checked conversion succeeds. -/
theorem NDArray.withTensor_isSome_iff {r : Rank} (xs : NDArray X) (shape : Shape r)
    (k : Tensor X (indexTypeOfShape shape) → α) :
    (xs.withTensor shape k).isSome ↔
      ∃ t : Tensor X (indexTypeOfShape shape), t.toNDArray = xs := by
  constructor
  · intro h
    unfold NDArray.withTensor at h
    cases ht : xs.toTensor? (I := indexTypeOfShape shape) with
    | none => simp [ht] at h
    | some t =>
        exact ⟨t, NDArray.toNDArray_of_toTensor?_eq_some xs t ht⟩
  · rintro ⟨t, ht⟩
    simp [NDArray.withTensor, ← ht, toTensor?_toNDArray]

theorem NDArray.withTensor_toNDArray {r : Rank} {shape : Shape r}
    (xs : Tensor X (indexTypeOfShape shape))
    (k : Tensor X (indexTypeOfShape shape) → α) :
    xs.toNDArray.withTensor shape k = some (k xs) := by
  simp [NDArray.withTensor, toTensor?_toNDArray]

end Tensor
end NumLean
