/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Compiled.CodeLemmas
public import NumLean.Kernel.Run.LaunchLemmas

/-!
# Launches of compiled code into a fresh output that the launch stores entirely

`Host.Code.runNew c params ins gdims m h hc`: the launch of the compiled kernel `k` into a fresh output of `m`
scalars, with the proof `hc` that the launch stores to every position of it (the hypothesis of
`Kernel.runNewCovered`, `Kernel.Covers` of the one output). **The output is not filled**: the launch runs on memory
that is not initialised (`UninitStorage.withUninit` of the storage, the field `uninit` of the compiled kernel;
`Buffer.withUninit`). Logically it is `Kernel.runNew` (`Host.Code.Lemmas.runNew_eq`, `Host/Compiled/FreshLemmas.lean`):
by `hc` the result does not depend on the initial contents of the output (`Kernel.Lemmas.run_eq_runNew_of_covers`),
which is the hypothesis `withUninit` takes. `Host.Family.runNew` is the same for the member of a family, compiled
or not (a member without compiled code runs the semantics from zeros). `Host.Code.runNewPre` and
`Host.Family.runNewPre` take in addition the proof of the launch obligation (`Kernel.CallsPre`), as `runPre`.

This is the host's `launchNew … (covered := true)`; the host has no instance of `KernelOps` of its own (the
compiled code is reached through the codes, `Host/Compiled/Code.lean`), so the launch is a function of the code.

Proof obligations kept here: `Host.Code.Lemmas.run_init_irrel`, `runPre_init_irrel` (the launch of a kernel that
covers its output does not depend on its initial contents), the hypothesis of `withUninit`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

namespace Host

namespace Code

variable {k : Kernel}

/-- **The launch of compiled code of a kernel that stores to every position of its output does not depend on the
initial contents of the output.** (Proof obligation of `Code.runNew`.) -/
theorem Lemmas.run_init_irrel (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (a b : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0)
    (team : Nat := 1) :
    c.run params ins gdims a h team = c.run params ins gdims b h team := by
  rw [Lemmas.run_eq, Lemmas.run_eq, Kernel.Lemmas.evalTensor_init_irrel k params ins gdims a b h hc]

/-- **The same with a proof of the launch obligation.** (Proof obligation of `Code.runNewPre`.) -/
theorem Lemmas.runPre_init_irrel (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (a b : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0)
    (hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) (team : Nat := 1) :
    c.runPre params ins gdims a h hp team = c.runPre params ins gdims b h hp team := by
  rw [Lemmas.runPre_eq, Lemmas.runPre_eq, Kernel.Lemmas.evalTensor_init_irrel k params ins gdims a b h hc]

/-- **The launch of the compiled kernel `k` into a fresh output of `m` scalars that it stores entirely** (`hc`):
logically `Kernel.runNew` (`Code.Lemmas.runNew_eq`); the output is not filled, the C stores into memory that is
not initialised. `team`: the team word of the launch (`Code.run`; the result does not depend on it). -/
@[inline] def runNew (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0)
    (team : Nat := 1) : Tensor R (Fin m) :=
  c.1.uninit.withUninit m (fun xs hx => c.run params ins gdims ⟨xs, by rw [hx, Nat.mul_one]⟩ h team)
    (fun _ _ _ _ => Lemmas.run_init_irrel c params ins gdims _ _ h hc team)

/-- **The launch of the compiled kernel `k` into a fresh output that it stores entirely, with a proof of the
launch obligation** (`Kernel.CallsPre`): `runNew` for a kernel whose calls have preconditions
(`Code.Lemmas.runNewPre_eq`). `team`: as for `runNew`. -/
@[inline] def runNewPre (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0)
    (hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) (team : Nat := 1) : Tensor R (Fin m) :=
  c.1.uninit.withUninit m (fun xs hx => c.runPre params ins gdims ⟨xs, by rw [hx, Nat.mul_one]⟩ h hp team)
    (fun _ _ _ _ => Lemmas.runPre_init_irrel c params ins gdims _ _ h hc hp team)

end Code

namespace Family

variable {fam : Nat → Kernel}

/-- **The launch of the member `r` of a family into a fresh output of `m` scalars that it stores entirely**
(`hc`): logically `Kernel.runNew (fam r)` (`Family.Lemmas.runNew_eq`). A compiled member runs on memory that is
not initialised (`Code.runNew`); another runs the semantics from zeros. -/
@[inline] def runNew (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) (m : Nat)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ (fam r).outStores params (Ins.views (fam r).sig.bufs ins) gdims 0)
    (team : Nat := 1) : Tensor R (Fin m) :=
  match F r with
  | some c => c.runNew params ins gdims m h hc team
  | none => slow fam r params ins gdims Compiled.zeroT

/-- **The launch of the member `r` of a family into a fresh output that it stores entirely, with a proof of the
launch obligation**: logically `Kernel.runNew (fam r)` (`Family.Lemmas.runNewPre_eq`). `team`: as for `runNew`. -/
@[inline] def runNewPre (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) (m : Nat)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ (fam r).outStores params (Ins.views (fam r).sig.bufs ins) gdims 0)
    (hp : (fam r).CallsPre params (Ins.views (fam r).sig.bufs ins) gdims) (team : Nat := 1) : Tensor R (Fin m) :=
  match F r with
  | some c => c.runNewPre params ins gdims m h hc hp team
  | none => slow fam r params ins gdims Compiled.zeroT

end Family

end Host

end NumLean.KernelLang
