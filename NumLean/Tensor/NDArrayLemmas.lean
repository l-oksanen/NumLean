/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.NDArray
public import NumLean.Tensor.OperationsLemmas

/-!
# `NDArray` lemmas

The `@[simp]` equations of `emptyWithCapacity`, `push` and `append`, the failure cases and the
round trip of the checked conversion `NDArray.toTensor?`, the lemmas about `NDArray.withTensor`, and
the compatibility of the conversion with `push` and `append` (`Growth`). The definitions are in `Tensor/NDArray.lean`. Everything here is in the namespace
`NumLean.Tensor.Lemmas`.
-/

@[expose] public section

namespace NumLean.Tensor.Lemmas

namespace NDArray

open NumLean.Tensor.NDArray

variable {X : Type u} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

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

end NDArray

variable {X : Type u} {I : Type v} {Ks : Type w} {K : Type z} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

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

namespace NDArray

open NumLean.Tensor.NDArray

variable {X : Type u} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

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
      some { data
             size_data := by
               rw [hdata, TensorIndexTypeOfRank.card_eq_numel
                 (I := I) (rank := r) (shape := shape)] } := by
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
tensor `t.push x` (`t.append u`, `t.appendRows u`) of `Tensor/Operations.lean`: the old elements keep
their indices and the new ones come after them, as `Tensor.Lemmas.getElem_push_castSucc`, `getElem_push_last`,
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

end NumLean.Tensor.Lemmas
