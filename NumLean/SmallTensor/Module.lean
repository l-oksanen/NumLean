/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.OperationsLemmas
public import Mathlib.Algebra.Module.Defs

/-!
# The module structure of `SmallTensor`

`instAddCommGroup` and `instModule`: `SmallTensor R s` is an additive group, and an `R`-module, when
`R` is, with the componentwise operations of `Operations.lean`. They serve `Equiv.lean`, whose linear
equivalences use them.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

open NumLean.SmallTensor.Lemmas

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}

instance instAddCommGroup [AddCommGroup R] : AddCommGroup (SmallTensor R s) where
  add_assoc x y z := by ext i; simp [add_assoc]
  zero_add x := by ext i; simp
  add_zero x := by ext i; simp
  add_comm x y := by ext i; simp [add_comm]
  neg_add_cancel x := by ext i; simp
  sub_eq_add_neg x y := by ext i; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule [Ring R] : Module R (SmallTensor R s) where
  one_smul x := by ext i; simp
  mul_smul a b x := by ext i; simp [mul_assoc]
  smul_zero a := by ext i; simp
  smul_add a x y := by ext i; simp [mul_add]
  add_smul a b x := by ext i; simp [add_mul]
  zero_smul x := by ext i; simp

end SmallTensor

end NumLean
