module

public import NumLean.Data.ArrayType.ComplexTensorRounding
public import NumLean.Data.Scalars.Complex64.TensorAlgebra
public import NumLean.Data.Scalars.Complex64.Rounding

@[expose] public section

/-!
# Kernel bounds for `Complex64`

`LawfulRoundingComplexTensorRingOps (Buffer Complex64) Complex64` for the native
`instTensorRingOpsBufferComplex64`: `Complex64.tensorDot`, `tensorGemv` and `tensorGemm` have the
generic `ArrayType` bodies as logical definitions, so each field is the field of the generic proof
`ArrayType.lawfulRoundingComplexTensorRingOps` (`NumLean/Data/ArrayType/ComplexTensorRounding.lean`),
read at the native instance. The C kernels (`c/complex64_tensor_ops.c`) add
in the order of the `for_all` loop, and the bounds hold for every IEEE evaluation, in particular
with `-ffp-contract=off` (rule 5 of the rounding plan).
-/

namespace NumLean

instance : LawfulRoundingComplexTensorRingOps (Buffer Complex64) Complex64 :=
  ArrayType.lawfulRoundingComplexTensorRingOps (Ks := Buffer Complex64) (K := Complex64)

end NumLean
