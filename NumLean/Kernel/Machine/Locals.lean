/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Prog

/-!
# The locals a statement assigns, and the `int` value at a position

Two analyses of `Machine/` (`Bound.lean`, `InBounds.lean`) keep what is known of the locals of a kernel by their
positions (de Bruijn indices). They read the IR through:

* `Stmt.assigned`, `Prog.assigned`: the positions of the locals that a statement (a program) assigns;
* `Env.intAt`: the `int` value at a position of an environment (`0` at a position of another type).

The frame lemmas (a statement changes only the `int` values at the positions it assigns,
`Stmt.Lemmas.intAt_eval`) are in `Machine/Internal/Locals.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The locals (as de Bruijn indices of the statement's context) that the statement assigns. -/
def Stmt.assigned {S : Sig} : {Γ : List Ty} → Stmt S Γ → List Nat
  | _, .skip => []
  | _, .seq a b => a.assigned ++ b.assigned
  | _, .assign v _ => [v.idx]
  | _, .setComp v _ _ => [v.idx]
  | _, .letMut _ rest => rest.assigned.filterMap fun j => if j = 0 then none else some (j - 1)
  | _, .ite _ t e => t.assigned ++ e.assigned
  | _, .forRange _ _ body => body.assigned.filterMap fun j => if j = 0 then none else some (j - 1)
  | _, .store _ _ _ => []

/-- The private variables (as de Bruijn indices of the program's context) that a program assigns. -/
def Prog.assigned {S : Sig} {shared : List Ty} : {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → List Nat
  | _, _, .skip => []
  | _, _, .seq a b => a.assigned ++ b.assigned
  | _, _, .step s => s.assigned
  | _, _, .letMut _ rest => rest.assigned.filterMap fun j => if j = 0 then none else some (j - 1)
  | _, _, .forRange _ _ body => body.assigned

/-- The `int` value at a position of an environment (`0` at a position of another type). -/
def Env.intAt {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] :
    {Γ : List Ty} → Env R Γ → Nat → Int
  | [], _, _ => 0
  | .int :: _, ρ, 0 => ρ.1
  | _ :: _, _, 0 => 0
  | _ :: _, ρ, j + 1 => Env.intAt ρ.2 j

end NumLean.KernelLang
