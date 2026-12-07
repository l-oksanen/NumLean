/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Compiled.Fresh

/-!
# Launches into a fresh output that the launch stores entirely: what they compute

The theorems about `Host.Code.runNew`, `Host.Family.runNew` and their `Pre` forms (`Host/Compiled/Fresh.lean`):

* `Code.Lemmas.runNew_eq_run`: the launch into memory that is not initialised is the launch from any initial
  contents `init` (`Code.run`), in particular from zeros;
* `Code.Lemmas.runNew_eq`: it is `Kernel.runNew`, through any instance of `KernelOps`;
* `Code.Lemmas.runNewPre_eq_runPre`, `Code.Lemmas.runNewPre_eq`: the same for `Code.runNewPre`, the launch with a
  proof of the launch obligation (`Code.runPre`);
* `Family.Lemmas.runNew_eq_run`, `runNew_eq`, `runNewPre_eq_runPre`, `runNewPre_eq`: the same for the member of a
  family.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

namespace Host

namespace Code

variable {k : Kernel}

/-- **The launch into a fresh output that the launch stores entirely is the launch from any initial
contents.** -/
theorem Lemmas.runNew_eq_run (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0)
    (init : Tensor R (Fin m)) {team : Nat} :
    c.runNew params ins gdims m h hc team = c.run params ins gdims init h team := by
  unfold runNew
  exact @UninitStorage.withUninit_eq _ _ _ c.1.uninit _ _ _ _ init.data (by rw [init.size_data, Nat.mul_one])

/-- **The launch into a fresh output that the launch stores entirely is `Kernel.runNew`**, through any instance
of `KernelOps`. -/
theorem Lemmas.runNew_eq [KernelOps R] (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0)
    {team : Nat} : c.runNew params ins gdims m h hc team = k.runNew params ins gdims m h := by
  rw [runNew_eq_run c params ins gdims m h hc (Tensor.replicate 0), Lemmas.run_eq_run,
    Kernel.Lemmas.runNew_eq_run]

/-- **The launch into a fresh output that the launch stores entirely, with a proof of the launch obligation, is
the launch from any initial contents.** -/
theorem Lemmas.runNewPre_eq_runPre (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0)
    (hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) (init : Tensor R (Fin m)) {team : Nat} :
    c.runNewPre params ins gdims m h hc hp team = c.runPre params ins gdims init h hp team := by
  unfold runNewPre
  exact @UninitStorage.withUninit_eq _ _ _ c.1.uninit _ _ _ _ init.data (by rw [init.size_data, Nat.mul_one])

/-- **The launch into a fresh output that the launch stores entirely, with a proof of the launch obligation, is
`Kernel.runNew`**, through any instance of `KernelOps`. -/
theorem Lemmas.runNewPre_eq [KernelOps R] (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0)
    (hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) {team : Nat} :
    c.runNewPre params ins gdims m h hc hp team = k.runNew params ins gdims m h := by
  rw [runNewPre_eq_runPre c params ins gdims m h hc hp (Tensor.replicate 0), Lemmas.runPre_eq_run,
    Kernel.Lemmas.runNew_eq_run]

end Code

namespace Family

variable {fam : Nat → Kernel}

/-- **The launch of a member into a fresh output that it stores entirely is the launch from any initial
contents**, compiled or not. -/
theorem Lemmas.runNew_eq_run (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) (m : Nat)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ (fam r).outStores params (Ins.views (fam r).sig.bufs ins) gdims 0)
    (init : Tensor R (Fin m)) {team : Nat} :
    F.runNew r params ins gdims m h hc team = F.run r params ins gdims init h := by
  rw [Lemmas.run_eq F r params ins gdims init h]
  unfold runNew
  split
  · next c _ => rw [Code.Lemmas.runNew_eq_run c params ins gdims m h hc init, Code.Lemmas.run_eq]
  · rw [slow, Host.Lemmas.semantics_eq, Kernel.Lemmas.evalTensor_init_irrel _ params ins gdims _ init h hc]

/-- **The launch of a member into a fresh output that it stores entirely is `Kernel.runNew`**, through any
instance of `KernelOps`. -/
theorem Lemmas.runNew_eq [KernelOps R] (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) (m : Nat)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ (fam r).outStores params (Ins.views (fam r).sig.bufs ins) gdims 0)
    {team : Nat} : F.runNew r params ins gdims m h hc team = (fam r).runNew params ins gdims m h := by
  rw [runNew_eq_run F r params ins gdims m h hc (Tensor.replicate 0) (team := team), Lemmas.run_eq_run,
    Kernel.Lemmas.runNew_eq_run]

/-- **The launch of a member into a fresh output that it stores entirely, with a proof of the launch obligation,
is the launch from any initial contents**, compiled or not. -/
theorem Lemmas.runNewPre_eq_runPre (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) (m : Nat)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ (fam r).outStores params (Ins.views (fam r).sig.bufs ins) gdims 0)
    (hp : (fam r).CallsPre params (Ins.views (fam r).sig.bufs ins) gdims) (init : Tensor R (Fin m)) {team : Nat} :
    F.runNewPre r params ins gdims m h hc hp team = F.runPre r params ins gdims init h hp := by
  rw [Lemmas.runPre_eq F r params ins gdims init h hp]
  unfold runNewPre
  split
  · next c _ => rw [Code.Lemmas.runNewPre_eq_runPre c params ins gdims m h hc hp init, Code.Lemmas.runPre_eq]
  · rw [slow, Host.Lemmas.semantics_eq, Kernel.Lemmas.evalTensor_init_irrel _ params ins gdims _ init h hc]

/-- **The launch of a member into a fresh output that it stores entirely, with a proof of the launch obligation,
is `Kernel.runNew`**, through any instance of `KernelOps`. -/
theorem Lemmas.runNewPre_eq [KernelOps R] (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) (m : Nat)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ (fam r).outStores params (Ins.views (fam r).sig.bufs ins) gdims 0)
    (hp : (fam r).CallsPre params (Ins.views (fam r).sig.bufs ins) gdims) {team : Nat} :
    F.runNewPre r params ins gdims m h hc hp team = (fam r).runNew params ins gdims m h := by
  rw [runNewPre_eq_runPre F r params ins gdims m h hc hp (Tensor.replicate 0) (team := team), Lemmas.runPre_eq_run,
    Kernel.Lemmas.runNew_eq_run]

end Family

end Host

end NumLean.KernelLang
