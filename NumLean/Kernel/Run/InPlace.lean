/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.Independent

/-!
# Proving that a launch may store into a buffer it reads, step by step

`Kernel.InPlaceAt` and its special cases `Kernel.InPlace`, `Kernel.InPlaceW` (`Run/Independent.lean`) are
propositions about the run of a program: the loads of every step, from the state the step starts in. This file
has the conditions **on a step alone**, in the style of `Stmt.StepSafe` for the stores to shared arrays:

* `Stmt.StepInPlace`: whatever the state, every work item of the step loads from the buffer (of elements of `w`
  scalars) only where no store of the launch goes, or at a destination of its own stores of the step before it
  issues them;
* `Prog.InPlaceSteps`: every step of the program satisfies it, and no private variable is initialised and no
  bound of a loop of the group is computed from a location that the launch stores to;
* `Prog.outerNoLoad`: the check, on the syntax, that the initialisers of the private variables and the bounds of
  the loops of the group do not load from the buffer at all.

The theorems are in `Run/InPlaceLemmas.lean`: a program with `Prog.InPlaceSteps` is in place from every state
(`Prog.Lemmas.inPlaceAt_of_steps`, `Kernel.Lemmas.inPlaceAt_of_steps`, `Kernel.Lemmas.inPlace_of_steps`), and the
ways to prove `Stmt.StepInPlace`; each rule is stated once, for any output and element width, with the forms for
a buffer of reals (`w = 1`) as corollaries where the condition of a load is written out.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {shared : List Ty}

/-- **A step may run in place**: whatever the state, every work item loads from the input buffer number `j`, of
elements of `w` scalars, which is the storage of the output number `o` of `m` scalars, only where no store of the
launch goes (`dests`: the destinations of all the stores of the launch to the output `o`), or at a destination
of its own stores of this step that it has not issued yet. -/
def Stmt.StepInPlace (groupSize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    (o w j m : Nat) (dests : List Int) {d : Nat} {Γ : List Ty} (s : Stmt (stepSig S shared d) Γ) : Prop :=
  ∀ (δ : Env R (counters d)) (sh : Bufs R shared) (ρ : Env R Γ) (lid : Fin groupSize),
    s.Loads (fun ws {_} b i => InPlaceLoadAt (S := S) shared o w j m dests
        (Write.outDestsAt o (Write.toOuts (S := S) (s.writes (stepCtx gdims params bufs g δ sh lid.val) ρ))) ws b i)
      (stepCtx gdims params bufs g δ sh lid.val) ρ []

/-- **Every step of the program may run in place**, and outside the steps (the initialisers of the private
variables, the bounds of the loops of the group) the buffer number `j` is loaded only where no store of the
launch goes. -/
def Prog.InPlaceSteps (groupSize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    (o w j m : Nat) (dests : List Int) : {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Prop
  | _, _, .skip => True
  | _, _, .seq a b =>
    a.InPlaceSteps groupSize gdims params bufs g o w j m dests ∧ b.InPlaceSteps groupSize gdims params bufs g o w j m dests
  | _, _, .step s => s.StepInPlace groupSize gdims params bufs g o w j m dests
  | d, Γ, .letMut e rest =>
    (∀ (δ : Env R (counters d)) (sh : Bufs R shared) (ρ : Env R Γ) (lid : Fin groupSize),
      e.Loads (fun {_} b i => FreeLoad w (shared.length + j) m dests b i)
        (stepCtx gdims params bufs g δ sh lid.val) ρ) ∧
    rest.InPlaceSteps groupSize gdims params bufs g o w j m dests
  | d, _, .forRange lo hi body =>
    (∀ δ : Env R (counters d),
      lo.Loads (fun {_} b i => FreeLoad w j m dests b i) (uniformCtx gdims params bufs g δ) ()) ∧
    (∀ δ : Env R (counters d),
      hi.Loads (fun {_} b i => FreeLoad w j m dests b i) (uniformCtx gdims params bufs g δ) ()) ∧
    body.InPlaceSteps groupSize gdims params bufs g o w j m dests

/-- Outside its steps the program does not load from the input buffer number `j`: not in the initialiser of a
private variable, not in a bound of a loop of the group. Computed from the program, so proved by `rfl` or
`by decide`. -/
def Prog.outerNoLoad (j : Nat) : {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Bool
  | _, _, .skip => true
  | _, _, .seq a b => a.outerNoLoad j && b.outerNoLoad j
  | _, _, .step _ => true
  | _, _, .letMut e rest => !e.loadBufs.contains (shared.length + j) && rest.outerNoLoad j
  | _, _, .forRange lo hi body => !lo.loadBufs.contains j && !hi.loadBufs.contains j && body.outerNoLoad j

end NumLean.KernelLang
