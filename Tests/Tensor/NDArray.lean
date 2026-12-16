/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.NDArray
public import NumLean.Tensor.NDArrayLemmas
public import NumLean.Scalar.Real
public import NumLean.Scalar.Real.Storage
public import NumLean.Kernel.Host.Model
public import NumLean.Scalar.Float64
public import NumLean.Scalar.Float64.Storage
public import NumLean.Tensor.OperationsLemmas
public meta import NumLean.Scalar.Float64
public meta import NumLean.Scalar.Float64.Storage
public meta import NumLean.Kernel.Host.Model
public meta import NumLean.Tensor.OperationsLemmas
public meta import NumLean.Tensor.NDArray
public meta import NumLean.Tensor.NDArrayLemmas

@[expose] public section

open NumLean.Tensor.Lemmas

open NumLean
open NumLean.Tensor

namespace Tests.NDArray

def vector (n : Nat) : Tensor Real (Fin n) := Tensor.replicate 4

/-- The shape is supplied at runtime, while the packed vector remains in its native representation. -/
def runtimeVector (n : Nat) : Option (Tensor.NDArray Real) :=
  Tensor.NDArray.mk? hp(•) h(n) (vector n).data

/-- The packed storage of `vector n` has the size of the runtime shape `h(n)`. -/
theorem size_vector (n : Nat) : ArrayType.size (vector n).data = h(n).numel * 1 := by
  rw [(vector n).size_data]
  simp [HTuple.numel]

example (n : Nat) : runtimeVector n ≠ none := by
  unfold runtimeVector
  rw [Tensor.Lemmas.NDArray.mk?_eq_some _ _ _ (size_vector n)]
  exact Option.some_ne_none _

example : (runtimeVector 2).bind (fun xs => xs.toTensor? (I := Fin 2)) = some (vector 2) := by
  unfold runtimeVector
  rw [Tensor.Lemmas.NDArray.mk?_eq_some _ _ _ (size_vector 2)]
  simp [Tensor.NDArray.toTensor?, vector]

/-- The data law also applies to arrays constructed from runtime packed storage, rather than
only to arrays originating from a `Tensor`. -/
example (n : Nat) (xs : Tensor.NDArray Real) (hxs : runtimeVector n = some xs) :
    (∃ t : Tensor Real (Fin n), t.toNDArray = xs ∧ n = ArrayType.size t.data) ∧
      (xs.withTensor h(n) (fun t => ArrayType.size t.data)).isSome := by
  unfold runtimeVector at hxs
  rw [Tensor.Lemmas.NDArray.mk?_eq_some _ _ _ (size_vector n)] at hxs
  have hxs := Option.some.inj hxs
  have hkernel : xs.withTensor h(n) (fun t => ArrayType.size t.data) = some n := by
    rw [← hxs]
    let ys : Tensor.NDArray Real :=
      { rank := hp(•), shape := h(n), data := (vector n).data, size_data := size_vector n }
    have ht :
        ys.toTensor? (I := Fin n) = some (vector n) :=
      Tensor.Lemmas.NDArray.toTensor?_mk_self (X := Real) (I := Fin n) (vector n).data (size_vector n)
    calc
      ys.withTensor h(n) (fun t => ArrayType.size t.data) =
          some ((fun t => ArrayType.size t.data) (vector n)) :=
        Tensor.Lemmas.NDArray.withTensor_eq_some _ h(n) (fun t => ArrayType.size t.data) (vector n) ht
      _ = some n := by simp [(vector n).size_data]
  have hdata :=
    Tensor.Lemmas.NDArray.withTensor_eq_some_data xs h(n) (fun t => ArrayType.size t.data) n hkernel
  constructor
  · exact hdata
  · rw [Tensor.Lemmas.NDArray.withTensor_isSome_iff]
    exact ⟨hdata.choose, hdata.choose_spec.1⟩

example : Tensor.NDArray.mk? (X := Real) hp(•) h(2) (vector 1).data = none := by
  apply Tensor.Lemmas.NDArray.mk?_eq_none
  decide

example (n : Nat) : (vector n).toNDArray.toTensor? (I := Fin n) = some (vector n) := by
  exact Tensor.Lemmas.toTensor?_toNDArray (vector n)

example : (vector 1).toNDArray.toTensor? (I := Fin 2) = none := by
  exact Tensor.Lemmas.NDArray.toTensor?_eq_none_of_shape_ne (X := Real) (I := Fin 2)
    (shape := h(2)) (shape' := h(1)) (vector 1).data (size_vector 1) (by
      intro h
      have h' := congrArg HTuple.toScalar h
      norm_num at h')

def vectorKernel (xs : Tensor Real (Fin 2)) : Real := xs[(0 : Fin 2)] + xs[(1 : Fin 2)]

theorem vector_withTensor : (vector 2).toNDArray.withTensor h(2) vectorKernel = some 8 := by
  calc
    (vector 2).toNDArray.withTensor h(2) vectorKernel =
        some (vectorKernel (vector 2)) :=
      Tensor.Lemmas.NDArray.withTensor_toNDArray (X := Real) (shape := h(2)) (vector 2) vectorKernel
    _ = some 8 := by
      congr 1
      change (Tensor.replicate (I := Fin 2) (4 : Real))[(0 : Fin 2)] +
        (Tensor.replicate (I := Fin 2) (4 : Real))[(1 : Fin 2)] = 8
      rw [Tensor.Lemmas.getElem_replicate, Tensor.Lemmas.getElem_replicate]
      norm_num

def scalar : Tensor Real Unit := Tensor.replicate 9

def selectedShape (scalarCase : Bool) : Tensor.NDArray Real :=
  match scalarCase with
  | true => scalar.toNDArray
  | false => (vector 2).toNDArray

example : scalar.toNDArray.toTensor? (I := Fin 1) = none := by
  exact Tensor.Lemmas.NDArray.toTensor?_eq_none_of_rank_ne (X := Real) (I := Fin 1)
    scalar.toNDArray (by decide)

example : scalar.toNDArray.withTensor h() (fun xs : Tensor Real Unit => xs[()]) = some 9 := by
  set_option backward.isDefEq.respectTransparency false in
    simpa [scalar] using
      (Tensor.Lemmas.NDArray.withTensor_toNDArray (X := Real) (shape := h()) scalar
        (fun xs : Tensor Real Unit => xs[()]))

example : (selectedShape false).withTensor h(2) vectorKernel = some 8 := by
  simpa [selectedShape] using vector_withTensor

def empty : Tensor Real (Tensor.indexTypeOfShape h(0)) := Tensor.replicate 1

example : empty.toNDArray.withTensor h(0) (fun xs => ArrayType.size xs.data) = some 0 := by
  let k : Tensor Real (Tensor.indexTypeOfShape h(0)) → Nat := fun xs => ArrayType.size xs.data
  change empty.toNDArray.withTensor h(0) k = some 0
  unfold Tensor.NDArray.withTensor
  rw [Tensor.Lemmas.toTensor?_toNDArray]
  rfl

/-! ### Growing a tensor: `push`, `append`, `appendRows` at `Float` -/

def v3 : Tensor Float (Fin 3) := Tensor.ofFn fun i => i.val.toFloat + 1.0

def v2 : Tensor Float (Fin 2) := Tensor.ofFn fun i => 10.0 * (i.val.toFloat + 1.0)

-- The vector `[1, 2, 3]` with `7` pushed.
#guard
  let ys := v3.push 7.0
  ArrayType.size ys.data == 4 && ys[(0 : Fin 4)] == 1.0 && ys[(1 : Fin 4)] == 2.0
    && ys[(2 : Fin 4)] == 3.0 && ys[(3 : Fin 4)] == 7.0

-- Pushing onto the empty vector.
#guard
  let ys := (Tensor.ofFn (X := Float) (I := Fin 0) fun i => i.elim0).push 5.0
  ArrayType.size ys.data == 1 && ys[(0 : Fin 1)] == 5.0

-- `[1, 2, 3]` followed by `[10, 20]`.
#guard
  let ys := v3.append v2
  ArrayType.size ys.data == 5 && ys[(0 : Fin 5)] == 1.0 && ys[(2 : Fin 5)] == 3.0
    && ys[(3 : Fin 5)] == 10.0 && ys[(4 : Fin 5)] == 20.0

def m22 : Tensor Float (Fin 2 × Fin 2) := Tensor.ofFn fun (i, j) => 2.0 * i.val.toFloat + j.val.toFloat

def m12 : Tensor Float (Fin 1 × Fin 2) := Tensor.ofFn fun (_, j) => 100.0 + j.val.toFloat

-- A `2×2` matrix with a `1×2` row below it.
#guard
  let a := m22.appendRows m12
  ArrayType.size a.data == 6 && (List.finRange 2).all fun i => (List.finRange 2).all fun j =>
    a[(i.castAdd 1, j)] == m22[(i, j)] && a[((0 : Fin 1).natAdd 2, j)] == m12[((0 : Fin 1), j)]
  && a[((2 : Fin 3), (1 : Fin 2))] == 101.0

/-! ### Growing an `NDArray` along the leading axis -/

section Growth

open Tensor

-- `push` onto the empty array.
#guard
  let a := ((NDArray.emptyWithCapacity 4 : NDArray Float).push 1.0).push 2.0
  a.rank == hp(•) && a.shape.leading == 2 && a.shape.numel == 2 && ArrayType.size a.data == 2

-- `Inhabited` is the empty array.
#guard (default : NDArray Float).shape.numel == 0

def m23 : Tensor Float (Fin 2 × Fin 3) := Tensor.ofFn fun (i, j) => 3.0 * i.val.toFloat + j.val.toFloat

def m43 : Tensor Float (Fin 4 × Fin 3) := Tensor.ofFn fun (i, j) => 100.0 + 3.0 * i.val.toFloat + j.val.toFloat

-- `append` of a `2×3` and a `4×3` array is `6×3`.
#guard
  let a := m23.toNDArray.append m43.toNDArray (by decide)
  a.shape.leading == 6 && a.shape.numel == 18 && ArrayType.size a.data == 18
    && (a.toTensor? (I := Fin 6 × Fin 3)).isSome

-- `SameExceptLeading` is decidable.
example : Shape.SameExceptLeading (h(2, 3) : Shape hp(•,•)) h(4, 3) := by decide

example : ¬ Shape.SameExceptLeading (h(2, 3) : Shape hp(•,•)) h(2, 4) := by decide

example : ¬ Shape.SameExceptLeading (h(2, 3) : Shape hp(•,•)) h(2) := by decide

/-! ### Building by `push` and reading back -/

/-- `[0, 1, …, n - 1]` as an `NDArray`, built by `n` pushes from the empty array. -/
def buildByPush (n : Nat) : NDArray Float := Id.run do
  let mut xs : NDArray Float := NDArray.emptyWithCapacity 0
  for i in [0:n] do
    xs := xs.push i.toFloat
  return xs

-- Every one of the 10⁶ entries, read back through `withTensor`, is its index.
#guard ((buildByPush 1000000).withTensor h(1000000) fun (t : Tensor Float (Fin 1000000)) =>
  Nat.all 1000000 fun i hi => t[(⟨i, hi⟩ : Fin 1000000)] == i.toFloat) == some true

/-- Three pushes from the empty array are the tensor `((e.push a).push b).push c`. -/
example (a b c : Float) :
    let e : Tensor Float (Fin 0) :=
      ⟨ArrayType.emptyWithCapacity (0 * 1), by simp⟩
    ((((NDArray.emptyWithCapacity 0 : NDArray Float).push a).push b).push c).toTensor?
        (I := Fin 3) = some (((e.push a).push b).push c) :=
  NDArray.toTensor?_push (NDArray.toTensor?_push (NDArray.toTensor?_push
    (NDArray.toTensor?_emptyWithCapacity 0) a) b) c

/-- … and its entries are `a`, `b`, `c`. -/
example (a b c : Float) (e : Tensor Float (Fin 0)) :
    let t := ((e.push a).push b).push c
    t[(0 : Fin 3)] = a ∧ t[(1 : Fin 3)] = b ∧ t[(2 : Fin 3)] = c := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Tensor.Lemmas.getElem_push_castSucc _ c (Fin.castSucc (0 : Fin 1))).trans
      ((Tensor.Lemmas.getElem_push_castSucc _ b (0 : Fin 1)).trans (Tensor.Lemmas.getElem_push_last e a))
  · exact (Tensor.Lemmas.getElem_push_castSucc _ c (Fin.last 1)).trans (Tensor.Lemmas.getElem_push_last _ b)
  · exact Tensor.Lemmas.getElem_push_last _ c

-- Appending a `1×3` to a `2×3` array is the tensor `appendRows`.
example (t : Tensor Float (Fin 2 × Fin 3)) (u : Tensor Float (Fin 1 × Fin 3)) :
    (t.toNDArray.append u.toNDArray (show Shape.SameExceptLeading (h(2, 3) : Shape hp(•,•)) h(1, 3) by decide)).toTensor? (I := Fin 3 × Fin 3) =
      some (t.appendRows u) :=
  NDArray.toTensor?_appendRows (Tensor.Lemmas.toTensor?_toNDArray _) (Tensor.Lemmas.toTensor?_toNDArray _) _

end Growth

end Tests.NDArray
