module

public import NumLean.Data.Tensor.NDArray
public import NumLean.Data.Scalars.Real

@[expose] public section

open NumLean
open NumLean.Tensor

namespace Tests.NDArray

def vector (n : Nat) : Tensor Real (Fin n) := Tensor.replicate 4

/-- The shape is supplied at runtime, while the packed vector remains in its native representation. -/
def runtimeVector (n : Nat) : Option (Tensor.NDArray Real) :=
  Tensor.NDArray.mk? hp(•) h(n) (vector n).data

example (n : Nat) : runtimeVector n ≠ none := by
  unfold runtimeVector
  unfold Tensor.NDArray.mk?
  split
  · exact Option.some_ne_none _
  · rename_i h
    exfalso
    apply h
    rfl

example : (runtimeVector 2).bind (fun xs => xs.toTensor? (I := Fin 2)) = some (vector 2) := by
  unfold runtimeVector
  simp [Tensor.NDArray.mk?, Tensor.NDArray.toTensor?, vector]

example : Tensor.NDArray.mk? (X := Real) hp(•) h(2) (vector 1).data = none := by
  apply Tensor.NDArray.mk?_eq_none
  decide

example (n : Nat) : (vector n).toNDArray.toTensor? (I := Fin n) = some (vector n) := by
  exact Tensor.toTensor?_toNDArray (vector n)

example : (vector 1).toNDArray.toTensor? (I := Fin 2) = none := by
  exact Tensor.NDArray.toTensor?_eq_none_of_shape_ne (X := Real) (I := Fin 2)
    (shape := h(2)) (shape' := h(1)) (vector 1).data (by
      intro h
      have h' := congrArg HTuple.toScalar h
      norm_num at h')

def vectorKernel (xs : Tensor Real (Fin 2)) : Real := xs[(0 : Fin 2)] + xs[(1 : Fin 2)]

theorem vector_withTensor : (vector 2).toNDArray.withTensor h(2) vectorKernel = some 8 := by
  calc
    (vector 2).toNDArray.withTensor h(2) vectorKernel =
        some (vectorKernel (vector 2)) :=
      Tensor.NDArray.withTensor_toNDArray (X := Real) (shape := h(2)) (vector 2) vectorKernel
    _ = some 8 := by
      congr 1
      change (Tensor.replicate (I := Fin 2) (4 : Real))[(0 : Fin 2)] +
        (Tensor.replicate (I := Fin 2) (4 : Real))[(1 : Fin 2)] = 8
      rw [Tensor.getElem_replicate, Tensor.getElem_replicate]
      norm_num

def scalar : Tensor Real Unit := Tensor.replicate 9

def selectedShape (scalarCase : Bool) : Tensor.NDArray Real :=
  match scalarCase with
  | true => scalar.toNDArray
  | false => (vector 2).toNDArray

example : scalar.toNDArray.toTensor? (I := Fin 1) = none := by
  exact Tensor.NDArray.toTensor?_eq_none_of_rank_ne (X := Real) (I := Fin 1)
    scalar.toNDArray (by decide)

example : scalar.toNDArray.withTensor h() (fun xs : Tensor Real Unit => xs[()]) = some 9 := by
  simpa [scalar] using
    (Tensor.NDArray.withTensor_toNDArray (X := Real) (shape := h()) scalar
      (fun xs : Tensor Real Unit => xs[()]))

example : (selectedShape false).withTensor h(2) vectorKernel = some 8 := by
  simpa [selectedShape] using vector_withTensor

def empty : Tensor Real (Fin 0) := Tensor.replicate 1

example : empty.toNDArray.withTensor h(0) (fun xs => xs.size) = some 0 := by
  simpa [empty, Tensor.size] using
    (Tensor.NDArray.withTensor_toNDArray (X := Real) (shape := h(0)) empty
      (fun xs : Tensor Real (Fin 0) => xs.size))

end Tests.NDArray
