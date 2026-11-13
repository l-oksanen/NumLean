module

public import NumLean.Data.Tensor.Lookup

@[expose] public section

namespace NumLean

open Tensor

namespace Vector

/-- Copy contiguous scalar blocks selected by a packed lookup table.

This is the specification-level reference implementation of `TensorType.copyGather`. -/
def copyGather {K : Type u} {m n width : Nat}
    (src : Vector K (n * width)) (map : LookupMap m n) : Vector K (m * width) :=
  Vector.ofFn fun i =>
    let block : Fin m := ⟨i.1 / width, Nat.div_lt_of_lt_mul_comm i.2⟩
    let component : Fin width := ⟨i.1 % width, Nat.mod_lt_of_lt_mul i.2⟩
    getElem src (map.get block * width + component.1)
      (Nat.mul_add_lt_mul_of_lt_of_lt_right (map.get block).2 component.2)

@[simp]
theorem getElem_copyGather {K : Type u} {m n width : Nat}
    (src : Vector K (n * width)) (map : LookupMap m n) (block : Fin m) (component : Fin width) :
    (copyGather src map)[block.1 * width + component.1]'(
      Nat.mul_add_lt_mul_of_lt_of_lt_right block.2 component.2)
      = src[map.get block * width + component.1]'(
        Nat.mul_add_lt_mul_of_lt_of_lt_right (map.get block).2 component.2) := by
  rw [copyGather, Vector.getElem_ofFn]
  dsimp
  have hdiv : (block.1 * width + component.1) / width = block.1 :=
    Nat.mul_add_div_of_lt component.2
  have hmod : (block.1 * width + component.1) % width = component.1 :=
    Nat.mul_add_mod_of_lt component.2
  simp [hdiv, hmod]
  rfl

end Vector

end NumLean
