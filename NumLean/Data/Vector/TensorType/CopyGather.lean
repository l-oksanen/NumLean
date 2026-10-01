module

public import NumLean.Data.Tensor.Lookup
public import NumLean.Interfaces.VectorType.Basic

@[expose] public section

namespace NumLean

open Tensor

theorem blockComponent_lt {a b width component : Nat}
    (hab : a < b) (hcomponent : component < width) :
    a * width + component < b * width := by
  calc
    a * width + component < a * width + width := Nat.add_lt_add_left hcomponent _
    _ = (a + 1) * width := by simp [Nat.succ_mul]
    _ ≤ b * width := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hab)

namespace Vector

/-- Copy contiguous scalar blocks selected by a packed lookup table.

This is the specification-level reference implementation of `TensorType.copyGather`. -/
def copyGather {K : Type u} {m n width : Nat}
    (src : Vector K (n * width)) (map : LookupMap m n)
    (_dst : Vector K (m * width)) : Vector K (m * width) :=
  Vector.ofFn fun i =>
    have hwidth : 0 < width := Nat.pos_of_ne_zero (by
      intro hzero
      have hsize : m * width = 0 := by simp [hzero]
      exact Fin.elim0 (Fin.cast hsize i))
    let block : Fin m := ⟨i.1 / width, by
      rw [Nat.div_lt_iff_lt_mul hwidth]
      exact i.2⟩
    let component : Fin width := ⟨i.1 % width, Nat.mod_lt _ hwidth⟩
    getElem src (map.get block * width + component.1)
      (blockComponent_lt (map.get block).2 component.2)

@[simp]
theorem getElem_copyGather {K : Type u} {m n width : Nat}
    (src : Vector K (n * width)) (map : LookupMap m n)
    (dst : Vector K (m * width)) (block : Fin m) (component : Fin width) :
    (copyGather src map dst)[block.1 * width + component.1]'(blockComponent_lt block.2 component.2)
      = src[map.get block * width + component.1]'(blockComponent_lt (map.get block).2 component.2) := by
  rw [copyGather, Vector.getElem_ofFn]
  dsimp
  have hwidth : 0 < width := Nat.zero_lt_of_lt component.2
  have hdiv : (block.1 * width + component.1) / width = block.1 := by
    rw [Nat.mul_comm block.1 width, Nat.mul_add_div hwidth]
    simp [Nat.div_eq_of_lt component.2]
  have hmod : (block.1 * width + component.1) % width = component.1 := by
    rw [Nat.mul_comm block.1 width, Nat.mul_add_mod]
    simp [Nat.mod_eq_of_lt component.2]
  simp [hdiv, hmod]
  rfl

end Vector

namespace VectorType

variable {Ks : Nat → Type u} {K : Type w} [VectorType Ks K]

/- Packed implementation of block gathering.

The counted loops read and write through `VectorType.get` and `VectorType.set`, so concrete
packed representations stay packed. They allocate neither a payload `Array` nor per-element
`List`/`Fin` nodes. -/
unsafe def copyGatherComponents {m n width : Nat}
    (src : Ks (n * width)) (map : LookupMap m n) (block : Fin m)
    (component : Nat) (dst : Ks (m * width)) : Ks (m * width) :=
  if hcomponent : component < width then
    let dst := VectorType.set dst (block.1 * width + component)
      (VectorType.get src (map.get block * width + component)
        (blockComponent_lt (map.get block).2 hcomponent))
      (blockComponent_lt block.2 hcomponent)
    copyGatherComponents src map block (component + 1) dst
  else
    dst

unsafe def copyGatherBlocks {m n width : Nat}
    (src : Ks (n * width)) (map : LookupMap m n)
    (block : Nat) (dst : Ks (m * width)) : Ks (m * width) :=
  if hblock : block < m then
    let dst := copyGatherComponents src map ⟨block, hblock⟩ 0 dst
    copyGatherBlocks src map (block + 1) dst
  else
    dst

unsafe def copyGatherImpl {m n width : Nat}
    (src : Ks (n * width)) (map : LookupMap m n)
    (dst : Ks (m * width)) : Ks (m * width) :=
  copyGatherBlocks src map 0 dst

/-- Packed block gather.

The executable implementation uses `copyGatherImpl`; the logical definition is the compact
vector specification, which makes the representation law independent of the packed payload. -/
@[implemented_by copyGatherImpl]
def copyGather {m n width : Nat}
    (src : Ks (n * width)) (map : LookupMap m n)
    (dst : Ks (m * width)) : Ks (m * width) :=
  VectorType.fromVector (Vector.copyGather (VectorType.toVector src) map (VectorType.toVector dst))

/-- Specification of the generic packed block-gathering loop. -/
theorem toVector_copyGather {m n width : Nat}
    (src : Ks (n * width)) (map : LookupMap m n)
    (dst : Ks (m * width)) :
    VectorType.toVector (copyGather src map dst) =
      Vector.copyGather (VectorType.toVector src) map (VectorType.toVector dst) := by
  simp [copyGather]

end VectorType

end NumLean
