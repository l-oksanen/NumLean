/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Algebra.ModuleLemmas

/-!
# `Tensor X I` is a module

In exact arithmetic (`[RingOps K] [LawfulRingOps K] [LawfulTensorRingOps Ks K]` on the storage scalar
`K`, a NumLean scalar or a Mathlib `CommRing` through the Mathlib→Ops bridge, and nothing on `X`):
* `instAddMonoid : AddCommMonoid (Tensor X I)`
* `instAddCommGroup : AddCommGroup (Tensor X I)`
* `instModule : Module K (Tensor X I)` (for `[CommRing K]`)

They are built by the bridge from the law instances `instLawfulModuleOps`, `instLawfulAxpy`,
`instLawfulAddMonoidOps`, `instLawfulAddGroupOps`, which live in `Tensor/Algebra/ModuleLemmas.lean`
with the entry laws (`getElem_add`, `getElem_smul`, …).
-/

@[expose] public section

namespace NumLean.Tensor

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

section Lawful

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]
  [LawfulTensorRingOps Ks K] [LawfulRingOps K]

instance instAddMonoid : AddCommMonoid (Tensor X I) := Bridge.instAddCommMonoidOfOps

instance instAddCommGroup : AddCommGroup (Tensor X I) := Bridge.instAddCommGroupOfOps

end Lawful

variable [HasDefaultFlatRepr K Ks] in
instance instModule [CommRing K] [Star K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] :
    Module K (Tensor X I) := Bridge.instModuleOfOps

end NumLean.Tensor
