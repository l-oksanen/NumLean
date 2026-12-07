/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Internal.Test

/-!
# The test of a launch of a compiled kernel: what a verdict means

`Host.Lemmas.test_sound`: when the test of a launch with the plan of the kernel gives a verdict that runs the C
with the integers `w`, then

* every call of the launch satisfies its precondition (`Kernel.CallsPre`), unless the test was asked with
  `proved := true` (the launches `runAtPre`, `runPre`, `runInPlacePre`, `runAtIn`, whose caller gives `CallsPre`):
  a kernel that calls a primitive with a precondition runs the semantics (`Plan.pre`) unless `proved`, and one that
  does not satisfies it for every launch (`Kernel.Lemmas.callsPre_of_hasPre`);
* the grid of the launch has no more axes than the host code serves, and every input is stored as the text reads
  it;
* `Kernel.launchWidth` gives `w` or a narrower width for the launch (with `⌈m / wd⌉` elements of the output),
  and the `m` scalars of the output fit `w`;
* if the verdict runs the code without bounds tests, `Kernel.launchInBounds … (lz := true)` holds for the launch
  (with `⌊m / wd⌋` elements of the output).

These are the hypotheses of the trusted statement about the compiled code (`Host.Compiled.trustedCall`,
`Host/Compiled.lean`), and of the soundness theorems of the two analyses
(`Kernel.Lemmas.storesW_eq_stores_of_launchWidth`, `Kernel.Lemmas.guardedLoadsInBounds_of_launchInBounds`,
`Kernel.Lemmas.storesInBounds_of_launchInBounds`), whose hypothesis `hpre` is the first item.

The test reads the numbers of a launch without building the views and the lists that these analyses are stated
with. That it computes the same values: `Host.Lemmas.atom_eq` (the numbers are `Kernel.atoms`),
`Host.Lemmas.polyVal_eq` (the polynomial is `Bound.Poly.eval`), `Host.Lemmas.condsOK_eq` (the conditions are
`InBounds.Cond.holds`), `Host.Lemmas.below_iff`, `elemsUp_eq`, `elemsDown_eq` (the limits and the elements of the
output are what the module documentation of `Host/Test.lean` says). The proofs are in `Host/Internal/Test.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The numbers that the test of a launch reads are the numbers of the launch**, `Kernel.atoms`, for a launch
that stores to the output `o` alone, of `n` elements. -/
theorem Lemmas.atom_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (o n : Nat) :
    atom k params ins gdims (axesSize gdims) o n =
      k.atoms params (Ins.views k.sig.bufs ins) gdims (osizes o n) (Ins.emags k.sig.bufs ins) :=
  Internal.atom_eq k params ins gdims o n

/-- **The polynomial as the test of a launch evaluates it is `Bound.Poly.eval`.** -/
theorem Lemmas.polyVal_eq (ν : Bound.Atom → Nat) (p : Bound.Poly) : polyVal ν p.terms = p.eval ν :=
  Internal.polyVal_eq ν p

/-- A monomial as the test of a launch evaluates it is `Bound.Poly.mval`. -/
theorem Lemmas.monoVal_eq (ν : Bound.Atom → Nat) (m : Bound.Mono) : monoVal ν m = Bound.Poly.mval ν m :=
  Internal.monoVal_eq ν m

/-- The limit tested by a shift is the limit. -/
theorem Lemmas.below_iff (b s : Nat) : below b s = true ↔ b < 2 ^ s := Internal.below_iff b s

/-- The elements of an output rounded up. -/
theorem Lemmas.elemsUp_eq (m wd : Nat) : elemsUp m wd = (m + wd - 1) / wd := Internal.elemsUp_eq m wd

/-- The elements of an output rounded down. -/
theorem Lemmas.elemsDown_eq (m wd : Nat) : elemsDown m wd = m / wd := Internal.elemsDown_eq m wd

omit [ROps R] in
/-- **The conditions of a plan as the test of a launch evaluates them are `InBounds.Cond.holds`** of the conditions
of the kernel, each. -/
theorem Lemmas.condsOK_eq (ν : Bound.Atom → Nat) (ps : List Ty) (params : Env R ps) (Γ : List Ty) (ins : Ins R Γ)
    (cs : List InBounds.Cond) :
    condsOK ν ps params Γ ins (cs.map condLaunch) =
      cs.all fun c => c.holds ν (fun j => decide (0 ≤ params.intAt j)) (fun b => (Ins.enonneg Γ ins).getD b false) :=
  Internal.condsOK_eq ν ps params Γ ins cs

/-- **A verdict that runs the C means that the launch passed every test** (see the module documentation). -/
theorem Lemmas.test_sound (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (o m : Nat) (proved : Bool) (w : IntW) (h : ((Plan.of k).test k params ins gdims o m proved).width? = some w) :
    (proved = false → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) ∧
    gridOK (Codegen.gridRank k) gdims = true ∧ storesOK k.sig.bufs ins = true ∧
    (∃ w' : IntW, k.launchWidth params ins gdims (osizes o ((m + (k.sig.outs.map Ty.width).getD o 1 - 1)
      / (k.sig.outs.map Ty.width).getD o 1)) = some w' ∧ w'.limit ≤ w.limit) ∧
    m < w.limit ∧
    (((Plan.of k).test k params ins gdims o m proved).allIn = true →
      k.launchInBounds params ins gdims (osizes o (m / (k.sig.outs.map Ty.width).getD o 1)) true = true) :=
  Internal.test_sound k params ins gdims o m proved w h

end NumLean.KernelLang.Host
