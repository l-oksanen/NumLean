module

public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor

/-!
# The layout of a tensor of small matrices

`Tensor (SmallTensor R h(m, n)) I` is one storage of `nI * (m * n)` scalars: the block stored at `i` occupies
the positions `toFin i * (m * n) + a * n + b`, row-major in the block (the block sparse row layout).
`SmallTensor.getElem_getElem_eq_getElem_flat` is the rank-2 form of `SmallTensor.get_getElem_eq_array_get`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [HasDefaultFlatRepr R Ks] {I : Type} {nI : Nat} [IndexType I nI] {m n : Nat}

/-- The scalar count of a tensor of small matrices: `nI * (m * n)`, in the type of `flat`. -/
theorem size_flat_blocks (t : Tensor (SmallTensor R h(m, n)) I) :
    ArrayType.size t.flat.data = nI * (m * n) := by
  rw [t.flat.size_data]; simp

/-- The position of entry `(a, b)` of block `k` is below the scalar count (the NumLean bound
`Nat.mul_add_lt_mul_of_lt_of_lt_right`, twice, with the sum associated as in the
statements below). -/
theorem blockIndex_lt {nI m n k a b : Nat} (hk : k < nI) (ha : a < m) (hb : b < n) :
    k * (m * n) + a * n + b < nI * (m * n) := by
  rw [Nat.add_assoc]
  exact Nat.mul_add_lt_mul_of_lt_of_lt_right hk (Nat.mul_add_lt_mul_of_lt_of_lt_right ha hb)

/-- Entry `(a, b)` of the block stored at `i` is the flat scalar at `toFin i * (m * n) + a * n + b`. -/
theorem getElem_getElem_eq_getElem_flat (t : Tensor (SmallTensor R h(m, n)) I) (i : I) (a b : Nat)
    (ha : a < m) (hb : b < n) :
    t[i][a, b] = t.flat[(toFin i).1 * (m * n) + a * n + b]'(blockIndex_lt (toFin i).2 ha hb) := by
  have h := get_getElem_eq_array_get (Ks := Ks) t i (flatIndex (ix2 ⟨a, ha⟩ ⟨b, hb⟩))
  rw [unflatten_flatIndex] at h
  have e : (flatIndex (ix2 ⟨a, ha⟩ ⟨b, hb⟩)).1 = a * n + b := by
    rfl
  refine h.trans ((ArrayType.get_congr t.data ?_ _ _).trans (get_data_eq_getElem_flat t _
    (by rw [t.size_data]; exact blockIndex_lt (toFin i).2 ha hb)))
  rw [e, Nat.add_assoc]
  rfl

end SmallTensor
end NumLean
