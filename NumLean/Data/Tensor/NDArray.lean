module

public import NumLean.Data.Tensor.Append
public import NumLean.Data.Tensor.Reshape

@[expose] public section

namespace NumLean
namespace Tensor

/-- A densely packed tensor whose rank and shape are stored at runtime.

Unlike `Tensor X I`, an `NDArray X` does not require its index type to be known until a caller
checks its runtime shape.  Its payload is a `Ks` storage whose size is the packed scalar length,
so constructing an `NDArray` never entails conversion through `Array`.

An `NDArray` grows along its leading axis through the storage's own `push` and `append`
(`NDArray.push`, `NDArray.append`): amortised, nothing is copied beyond the storage's growth. -/
structure NDArray (X : Type u)
    {Ks : Type v} {K : Type w} {nX : Nat}
    [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] where
  rank : Rank
  shape : Shape rank
  data : Ks
  size_data : ArrayType.size data = shape.numel * nX

namespace NDArray

variable {X : Type u} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- Check raw packed storage against a runtime shape before constructing an `NDArray`. -/
def mk? (rank : Rank) (shape : Shape rank) (data : Ks) : Option (NDArray X) :=
  if h : ArrayType.size data = shape.numel * nX then
    some { rank, shape, data, size_data := h }
  else
    none

@[simp]
theorem mk?_eq_some (rank : Rank) (shape : Shape rank) (data : Ks)
    (h : ArrayType.size data = shape.numel * nX) :
    mk? rank shape data = some ({ rank, shape, data, size_data := h } : NDArray X) := by
  simp [mk?, h]

@[simp]
theorem mk?_eq_none {rank : Rank} {shape : Shape rank} (data : Ks)
    (h : ArrayType.size data ≠ shape.numel * nX) : mk? (X := X) rank shape data = none := by
  simp [mk?, h]

/-! ### Growing along the leading axis -/

/-- The empty rank-1 array, with room for `c` elements. -/
@[inline]
def emptyWithCapacity (c : Nat) : NDArray X :=
  { rank := hp(•)
    shape := h(0)
    data := ArrayType.emptyWithCapacity (c * nX)
    size_data := by simp [HTuple.numel] }

instance : Inhabited (NDArray X) := ⟨emptyWithCapacity 0⟩

/-- The shape `h(s.numel + 1)` of an array of shape `s` after a push. A rank-1 shape is updated in
place (without walking the shape), which keeps the compiled `push` loop free of allocations. -/
@[inline]
def pushShape : {r : Rank} → Shape r → Shape hp(•)
  | _, .leaf n => .leaf (n + 1)
  | _, s => .leaf (s.numel + 1)

theorem pushShape_eq {r : Rank} (s : Shape r) : pushShape s = h(s.numel + 1) := by
  cases s <;> rfl

/-- Add one element at the end. On a rank-1 array this is the push of the storage; any other
array is first read as its flattened rank-1 storage (like NumPy's `append` without an axis), so
`push` is total and needs no proof in a build loop. The result has rank 1 and shape
`h(xs.shape.numel + 1)`. -/
@[inline]
def push (xs : NDArray X) (x : X) : NDArray X :=
  match xs with
  | { shape, data, size_data, .. } =>
    { rank := hp(•)
      shape := pushShape shape
      data := HasFlatRepr.push data x
      size_data := by
        rw [HasFlatRepr.size_push, size_data, pushShape_eq]
        simp [HTuple.numel, Nat.add_mul] }

/-- Concatenate two arrays along the leading axis. The shapes must agree except in the size of
that axis; the rank and the other axes are those of `xs`. -/
@[inline]
def append (xs ys : NDArray X) (h : xs.shape.SameExceptLeading ys.shape) : NDArray X :=
  { rank := xs.rank
    shape := xs.shape.withLeading (xs.shape.leading + ys.shape.leading)
    data := ArrayType.append xs.data ys.data
    size_data := by
      rw [ArrayType.size_append, xs.size_data, ys.size_data,
        Shape.numel_withLeading_leading_add h, Nat.add_mul] }

@[simp] theorem rank_emptyWithCapacity (c : Nat) :
    (emptyWithCapacity (X := X) c).rank = hp(•) := rfl

@[simp] theorem shape_emptyWithCapacity (c : Nat) :
    (emptyWithCapacity (X := X) c).shape = h(0) := rfl

@[simp] theorem rank_push (xs : NDArray X) (x : X) : (xs.push x).rank = hp(•) := rfl

@[simp] theorem shape_push (xs : NDArray X) (x : X) :
    (xs.push x).shape = h(xs.shape.numel + 1) := pushShape_eq xs.shape

@[simp] theorem data_push (xs : NDArray X) (x : X) :
    (xs.push x).data = HasFlatRepr.push xs.data x := rfl

@[simp] theorem rank_append (xs ys : NDArray X) (h : xs.shape.SameExceptLeading ys.shape) :
    (xs.append ys h).rank = xs.rank := rfl

@[simp] theorem shape_append (xs ys : NDArray X) (h : xs.shape.SameExceptLeading ys.shape) :
    (xs.append ys h).shape = xs.shape.withLeading (xs.shape.leading + ys.shape.leading) := rfl

@[simp] theorem data_append (xs ys : NDArray X) (h : xs.shape.SameExceptLeading ys.shape) :
    (xs.append ys h).data = ArrayType.append xs.data ys.data := rfl

end NDArray

variable {X : Type u} {I : Type v} {Ks : Type w} {K : Type z} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

theorem tensorShapeSize {r : Rank} {shape : Shape r} [TensorIndexType I nI r shape] :
    nI = shape.numel :=
  let inst : TensorIndexTypeOfRank I nI r shape := inferInstance
  inst.size_eq_shape_size

/-- Forget a statically known tensor index while retaining its packed storage unchanged. -/
def toNDArray {r : Rank} {shape : Shape r} [TensorIndexType I nI r shape]
    (xs : Tensor X I) : NDArray X :=
  { rank := r
    shape := shape
    data := xs.data
    size_data := by rw [xs.size_data, tensorShapeSize (I := I) (shape := shape)] }

theorem size_data_of_shape_eq {r r' : Rank} {shape : Shape r} [TensorIndexType I nI r shape]
    {runtimeShape : Shape r'} (data : Ks) (hdata : ArrayType.size data = runtimeShape.numel * nX)
    (hr : r' = r) (hs : (hr ▸ runtimeShape : Shape r) = shape) :
    ArrayType.size data = nI * nX := by
  subst hr
  subst hs
  rw [hdata, tensorShapeSize (I := I) (shape := runtimeShape)]

/-- Check whether runtime tensor metadata matches a requested statically indexed tensor. -/
def NDArray.toTensor? {r : Rank} {targetShape : Shape r} [TensorIndexType I nI r targetShape]
    : (xs : NDArray X) → Option (Tensor X I)
  | ⟨runtimeRank, runtimeShape, data, hdata⟩ =>
  if hr : runtimeRank = r then
    letI : DecidableEq (Shape r) := fun x y => HTuple.decEq x y
    if hs : (hr ▸ runtimeShape : Shape r) = targetShape then
      some { data, size_data := size_data_of_shape_eq (I := I) data hdata hr hs }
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
  simp only [↓reduceDIte]

theorem NDArray.toTensor?_eq_none_of_rank_ne {r : Rank} {shape : Shape r}
    [TensorIndexType I nI r shape] (xs : NDArray X) (h : xs.rank ≠ r) :
    xs.toTensor? (I := I) = none := by
  simp [NDArray.toTensor?, h]

theorem NDArray.toTensor?_eq_none_of_shape_ne {r : Rank} {shape shape' : Shape r}
    [TensorIndexType I nI r shape] (data : Ks) (hdata : ArrayType.size data = shape'.numel * nX)
    (h : shape' ≠ shape) :
    ({ rank := r, shape := shape', data, size_data := hdata } : NDArray X).toTensor? (I := I) =
      none := by
  simp [NDArray.toTensor?, h]

/-- Converting runtime metadata which exactly matches a tensor shape succeeds, without changing
the packed payload. -/
theorem NDArray.toTensor?_mk_self {r : Rank} {shape : Shape r}
    [TensorIndexType I nI r shape] (data : Ks) (hdata : ArrayType.size data = shape.numel * nX) :
    ({ rank := r, shape, data, size_data := hdata } : NDArray X).toTensor? (I := I) =
      some { data, size_data := by rw [hdata, tensorShapeSize (I := I) (shape := shape)] } := by
  unfold NDArray.toTensor?
  simp only [↓reduceDIte]

/-- A successful checked conversion preserves both the runtime metadata and packed payload. -/
theorem NDArray.toNDArray_of_toTensor?_eq_some {r : Rank} {shape : Shape r}
    [TensorIndexType I nI r shape] (xs : NDArray X) (t : Tensor X I)
    (h : xs.toTensor? (I := I) = some t) :
    t.toNDArray = xs := by
  rcases xs with ⟨runtimeRank, runtimeShape, data, hdata⟩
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
        have ht := Option.some.inj h
        subst t
        unfold toNDArray
        rfl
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

/-! ### Growth and the checked conversion

If an `NDArray` converts to a tensor `t`, then pushing onto it (or appending to it) converts to the
tensor `t.push x` (`t.append u`, `t.appendRows u`) of `Tensor/Append.lean`: the old elements keep
their indices and the new ones come after them, as `Tensor.getElem_push_castSucc`, `getElem_push_last`,
`getElem_append_castAdd`, `getElem_append_natAdd` and the `appendRows` versions state. -/

section Growth

variable {n m : Nat}

theorem NDArray.toTensor?_emptyWithCapacity (c : Nat) :
    (NDArray.emptyWithCapacity (X := X) c).toTensor? (I := Fin 0) =
      some (Tensor.mk (X := X) (I := Fin 0) (ArrayType.emptyWithCapacity (c * nX))
        (by simp)) := by
  exact NDArray.toTensor?_mk_self (I := Fin 0) (X := X) _ (by simp [HTuple.numel])

theorem NDArray.toTensor?_push {xs : NDArray X} {t : Tensor X (Fin n)}
    (h : xs.toTensor? (I := Fin n) = some t) (x : X) :
    (xs.push x).toTensor? (I := Fin (n + 1)) = some (t.push x) := by
  have hx := NDArray.toNDArray_of_toTensor?_eq_some xs t h
  subst hx
  exact toTensor?_toNDArray (t.push x)

theorem NDArray.withTensor_push {xs : NDArray X} {t : Tensor X (Fin n)}
    (h : xs.toTensor? (I := Fin n) = some t) (x : X)
    (k : Tensor X (Fin (n + 1)) → α) :
    (xs.push x).withTensor h(n + 1) k = some (k (t.push x)) :=
  congrArg (Option.map k) (NDArray.toTensor?_push h x)

theorem NDArray.toTensor?_append {xs ys : NDArray X} {t : Tensor X (Fin m)}
    {u : Tensor X (Fin n)} (ht : xs.toTensor? (I := Fin m) = some t)
    (hu : ys.toTensor? (I := Fin n) = some u) (hxy : xs.shape.SameExceptLeading ys.shape) :
    (xs.append ys hxy).toTensor? (I := Fin (m + n)) = some (t.append u) := by
  have hx := NDArray.toNDArray_of_toTensor?_eq_some xs t ht
  have hy := NDArray.toNDArray_of_toTensor?_eq_some ys u hu
  subst hx hy
  exact toTensor?_toNDArray (t.append u)

theorem NDArray.withTensor_append {xs ys : NDArray X} {t : Tensor X (Fin m)}
    {u : Tensor X (Fin n)} (ht : xs.toTensor? (I := Fin m) = some t)
    (hu : ys.toTensor? (I := Fin n) = some u) (hxy : xs.shape.SameExceptLeading ys.shape)
    (k : Tensor X (Fin (m + n)) → α) :
    (xs.append ys hxy).withTensor h(m + n) k = some (k (t.append u)) :=
  congrArg (Option.map k) (NDArray.toTensor?_append ht hu hxy)

theorem NDArray.toTensor?_appendRows {J : Type v} {nJ : Nat} {q : Rank} {sJ : Shape q}
    [IndexType J nJ] [TensorIndexType J nJ q sJ] {xs ys : NDArray X} {t : Tensor X (Fin m × J)}
    {u : Tensor X (Fin n × J)} (ht : xs.toTensor? (I := Fin m × J) = some t)
    (hu : ys.toTensor? (I := Fin n × J) = some u) (hxy : xs.shape.SameExceptLeading ys.shape) :
    (xs.append ys hxy).toTensor? (I := Fin (m + n) × J) = some (t.appendRows u) := by
  have hx := NDArray.toNDArray_of_toTensor?_eq_some xs t ht
  have hy := NDArray.toNDArray_of_toTensor?_eq_some ys u hu
  subst hx hy
  exact toTensor?_toNDArray (t.appendRows u)

end Growth

end Tensor
end NumLean
