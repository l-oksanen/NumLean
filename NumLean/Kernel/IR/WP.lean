/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.EvalLemmas
public import Std.WP
public import Std.WP.Triple.SpecLemmas

/-!
# Hoare triples about statements, for Lean's `vcgen`

Lean's verification-condition generator (`Std.WP`, the tactic `vcgen`) is generic in the type of programs. This
file makes the statements of the IR such programs, so that a theorem about a kernel is stated as a triple
`⦃P⦄ s ⦃Q⦄` and proved by `vcgen invariants …`, which walks the statement with the specifications of
`IR/WPLemmas.lean`, takes the invariant of every loop, and leaves the arithmetic.

* `Model`: a model of the reals with its small tensors, bundled. A statement does not mention the model in its
  type, so the model is part of the state an assertion speaks about: a triple is a statement about every model.
* `St S Γ`: the state of a statement: the model, the context (parameters, buffers, `gid`), the locals, and the
  stores issued so far.
* `Assn S Γ`: an assertion, a predicate on states.
* `WP (Stmt S Γ)`: the weakest precondition of `s` for `Q` is `Q` at the state after `Stmt.eval`, with the stores
  of `Stmt.writes` added. The semantics is
  a total function, so this is a definition: there is no second semantics to keep in step.
* `LoopInv`: the type of the invariant of a `for` loop.

`vcgen` is behind `set_option experimental.vcgen true` in this version of Lean.

The specifications are in `IR/WPLemmas.lean`, in the namespace `Stmt.Lemmas`.
-/

@[expose] public section

open Std.WP Lean.Order

set_option experimental.vcgen true

namespace NumLean.KernelLang

open NumLean.Tensor

/-- A model of the reals with its small tensors, bundled. -/
structure Model where
  R : Type
  Rt : {r : Rank} → Shape r → Type
  [rops : ROps R]
  [st : SmallTensorOps R Rt]

attribute [instance] Model.rops Model.st

/-- The state of a statement: a model, a context and the locals. -/
structure St (S : Sig) (Γ : List Ty) where
  M : Model
  c : Ctx M.R S
  ρ : Env M.R Γ
  /-- The stores issued so far, in order (`Stmt.writes`). -/
  ws : List (Write M.R S.outs) := []

/-- An assertion about the state of a statement. -/
abbrev Assn (S : Sig) (Γ : List Ty) := St S Γ → Prop

variable {S : Sig} {Γ : List Ty}

/-- **An assertion about one model and context**: the state is in the model `R` with the context `c`, and its
locals and stores satisfy `φ`. A triple is about every model; a proof about a kernel in a model `R` with given
buffers states its pre- and postconditions and invariants in this form. -/
def St.at {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (c : Ctx R S)
    (φ : Env R Γ → List (Write R S.outs) → Prop) : Assn S Γ :=
  fun σ => ∃ ρ ws, σ = { M := ⟨R, Rt⟩, c := c, ρ := ρ, ws := ws } ∧ φ ρ ws

/-- The state with a new innermost local. -/
def St.push {τ : Ty} (σ : St S Γ) (x : τ.denote σ.M.R) : St S (τ :: Γ) := { σ with ρ := (x, σ.ρ) }

/-- The state without its innermost local. -/
def St.pop {τ : Ty} (σ : St S (τ :: Γ)) : St S Γ := { σ with ρ := σ.ρ.2 }

/-- **The weakest precondition of a statement**: the postcondition at the state after `Stmt.eval`, with the
stores the statement issues (`Stmt.writes`) after those issued before. -/
instance : WP (Stmt S Γ) Unit (Assn S Γ) EStack⟨⟩ where
  trans s := ⟨fun Q _ σ => Q () { σ with ρ := s.eval σ.c σ.ρ, ws := σ.ws ++ s.writes σ.c σ.ρ }⟩
  trans_monotone s := by
    intro Q Q' e e' _ hQ σ h
    exact hQ () _ h

/-- The invariant of a `for` loop from `l` to `h`: `I l h i σ` holds before the iteration with the index `i`, and
after the last iteration with `i = max l h`. The bounds are arguments because they are computed once, before the
loop. -/
@[spec_invariant_type]
def LoopInv (S : Sig) (Γ : List Ty) := Int → Int → Int → Assn S Γ

/-- The invariant of a staged loop `for% i in [0:n] do …`: `I k σ` holds before the statement number `k`, and
after the last one with `k = n`. -/
@[spec_invariant_type]
def StagedInv (S : Sig) (Γ : List Ty) := Nat → Assn S Γ

end NumLean.KernelLang
