/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Gemm

/-!
# The matrix product, the specification side: what it satisfies

The theorems about the functions of `Lib/Gemm.lean`, in the namespace `Gemm.Lemmas`, proved in
`Lib/Internal/Gemm.lean` with the rest of the arithmetic of the tiles that the kernels of `Lib/Gemm/` stand on:

* `entry_real`: over `ℝ` the fold `Gemm.entry` is the sum of the products, in the order of `k`;
* `slot_lt`: a slot `k m + r` with `k < n`, `r < m` is inside an array of `n m`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Gemm

/-- Over `ℝ` the fold is the sum of the terms in the order of `k`: a fused multiply-add is the product followed
by the sum. -/
theorem Lemmas.entry_real (A B : BufView ℝ .real) (J K i j n : Nat) :
    entry A B J K i j n
      = accSum 0 (fun k => A.read (((i * K + k : Nat) : Int)) * B.read (((k * J + j : Nat) : Int))) n :=
  Internal.entry_real A B J K i j n

/-- A slot `k m + r` of an `n x m` array. -/
theorem Lemmas.slot_lt {k r n m : Nat} (hk : k < n) (hr : r < m) : k * m + r < n * m :=
  Internal.slot_lt hk hr

end Gemm

end NumLean.KernelLang
