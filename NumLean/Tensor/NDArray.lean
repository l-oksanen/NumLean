module

public import NumLean.Tensor.Append
public import NumLean.Tensor.Reshape

/-!
# Tensors of runtime rank and shape

`NDArray X` stores a rank, a shape and a packed payload whose size is the packed length of that
shape, for data whose shape is known only at run time. `NDArray.mk?` checks raw storage against a
shape, `push` and `append` grow it along the leading axis, and `toTensor?`, `withTensor` and
`toNDArray` convert to and from `Tensor X I` when the shape matches. The `@[simp]` equations and the
conversion lemmas are in `Tensor/NDArrayLemmas.lean`.
-/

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

end NDArray

variable {X : Type u} {I : Type v} {Ks : Type w} {K : Type z} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

/-- Forget a statically known tensor index while retaining its packed storage unchanged. -/
def toNDArray {r : Rank} {shape : Shape r} [TensorIndexType I nI r shape]
    (xs : Tensor X I) : NDArray X :=
  { rank := r
    shape := shape
    data := xs.data
    size_data := by
      rw [xs.size_data,
        TensorIndexTypeOfRank.card_eq_numel (I := I) (rank := r) (shape := shape)] }

/-- Check whether runtime tensor metadata matches a requested statically indexed tensor. -/
def NDArray.toTensor? {r : Rank} {targetShape : Shape r} [TensorIndexType I nI r targetShape]
    : (xs : NDArray X) → Option (Tensor X I)
  | ⟨runtimeRank, runtimeShape, data, hdata⟩ =>
  if hr : runtimeRank = r then
    letI : DecidableEq (Shape r) := fun x y => HTuple.decEq x y
    if hs : (hr ▸ runtimeShape : Shape r) = targetShape then
      have hsize : ArrayType.size data = nI * nX := by
        subst hr
        subst hs
        rw [hdata, TensorIndexTypeOfRank.card_eq_numel (I := I) (shape := runtimeShape)]
      some { data, size_data := hsize }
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

theorem NDArray.withTensor_eq_some {r : Rank} (xs : NDArray X) (shape : Shape r)
    (k : Tensor X (indexTypeOfShape shape) → α) (tensor : Tensor X (indexTypeOfShape shape))
    (h : xs.toTensor? (I := indexTypeOfShape shape) = some tensor) :
    xs.withTensor shape k = some (k tensor) := by
  simp [NDArray.withTensor, h]

end Tensor
end NumLean
