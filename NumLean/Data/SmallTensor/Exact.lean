module

public import NumLean.Data.SmallTensor.Packed
public import NumLean.Data.SmallTensor.Basic

/-!
# The packed family of `SmallTensorOps`, and its instance at `ℚ`

`SmallTensor.packedOps Ks` is the one definition of `SmallTensorOps R (fun s => Packed Ks s.numel)` for any
storage `Ks` with `[ArrayType Ks R]`, built from the `Packed` laws (row-major reads and builds). It
is a `def`, not an instance: a scalar type picks its storage by declaring an instance that unfolds
it.

`ℚ` has no `ByteRepr`, so its storage is `Array ℚ`; `instSmallTensorOpsRat` is the family for exact
rational arithmetic, used to compute and check determinants exactly.
-/

@[expose] public section

namespace NumLean

open Tensor

namespace SmallTensor

/-- The family of small tensors of scalars `R` stored in a packed `Ks`: the component at `i` is the
entry at the row-major offset of `i`, and `ofFn` fills the storage in row-major order. -/
@[instance_reducible] def packedOps (Ks : Type) {R : Type} [ArrayType Ks R] :
    SmallTensorOps R (fun s => SmallTensor.Packed Ks s.numel) where
  get x i := Packed.read x ⟨i.val.rowMajorIndex _, HTuple.rowMajorIndex_lt_numel i.isLt⟩
  ofFn {_ s} f := Packed.ofFn fun k => f ⟨HTuple.rowMajorUnflatten s k, HTuple.rowMajorUnflatten_lt s k.2⟩
  const c := Packed.ofFn fun _ => c
  get_ofFn {_ s} f i := Packed.read_rowMajorIndex_ofFn s f i
  ofFn_get {_ s} x := Packed.ofFn_read_rowMajorIndex s x
  get_const c i := by simp

/-- The exact rational family: `Array ℚ` storage. -/
instance instSmallTensorOpsRat : SmallTensorOps ℚ (fun s => SmallTensor.Packed (Array ℚ) s.numel) :=
  SmallTensor.packedOps (Array ℚ)

end SmallTensor

end NumLean
