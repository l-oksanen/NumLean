/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Machine.IntRange

/-!
# A buffer with its exact range is the same buffer

`AnyBuf.ofInt32Ranged x` and `AnyBuf.ofInt64Ranged x` (`Machine/IntRange.lean`) differ from `AnyBuf.ofInt32 x` and
`AnyBuf.ofInt64 x` in the proved range only: a kernel reads the same elements (`AnyBuf.Lemmas.view_ofInt32Ranged`,
`view_ofInt64Ranged`) from the same storage (`store?_ofInt32Ranged`, `store?_ofInt64Ranged`), so every launch
computes the same.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace AnyBuf.Lemmas

variable {R Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]

/-- What a kernel reads of the buffer with the exact range is what it reads of the plain buffer. -/
theorem view_ofInt32Ranged [ROps R] (x : Tensor Int32 I) :
    (AnyBuf.ofInt32Ranged (R := R) x).view = (AnyBuf.ofInt32 (R := R) x).view := rfl

/-- What a kernel reads of the buffer with the exact range is what it reads of the plain buffer. -/
theorem view_ofInt64Ranged [ROps R] (x : Tensor Int64 I) :
    (AnyBuf.ofInt64Ranged (R := R) x).view = (AnyBuf.ofInt64 (R := R) x).view := rfl

/-- The buffer with the exact range has the storage of the plain buffer. -/
theorem store?_ofInt32Ranged (x : Tensor Int32 I) :
    (AnyBuf.ofInt32Ranged (R := R) x).store? = (AnyBuf.ofInt32 (R := R) x).store? := rfl

/-- The buffer with the exact range has the storage of the plain buffer. -/
theorem store?_ofInt64Ranged (x : Tensor Int64 I) :
    (AnyBuf.ofInt64Ranged (R := R) x).store? = (AnyBuf.ofInt64 (R := R) x).store? := rfl

end AnyBuf.Lemmas

end NumLean.KernelLang
