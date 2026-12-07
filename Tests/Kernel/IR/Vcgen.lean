/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# `vcgen` on statements of the kernel IR

Two triples about statements built from the IR, proved with Lean's `vcgen` and the specifications of
`IR/WPLemmas.lean`, in every model:

* straight-line code: `vcgen` chains the specifications and leaves one equation;
* a loop: `acc := 0; for k in [0:n] do acc := acc + k` leaves `n (n - 1) / 2` in `acc`. The invariant is given
  after `invariants`; what is left is linear arithmetic.
-/

@[expose] public section

open Std.WP Lean.Order
open NumLean.KernelLang NumLean NumLean.Tensor

set_option experimental.vcgen true

namespace NumLean.Tests.KernelLang.Vcgen

variable {eposts : EStack⟨⟩}

/-- `x := 1; y := x + x` leaves `2` in `y`, in every model (two integer locals; `x` is the innermost). -/
example :
    Triple (Stmt.seq (.assign .here (.litInt 1))
        (.assign (.there .here) (.ibin .add (.var .here) (.var .here))) : Stmt { params := [], bufs := [] } [.int, .int])
      (fun _ => True) (fun _ σ => σ.ρ.2.1 = 2) eposts := by
  vcgen
  simp [Env.set, Expr.eval, Env.get, IBin.eval]

/-- `acc := 0; for k in [0:n] do acc := acc + k` leaves `n (n - 1) / 2` in `acc` (stated twice): the local is
`acc`, and the loop variable is the innermost local of the body. -/
theorem sum_loop (n : Nat) :
    Triple (Stmt.seq (.assign .here (.litInt 0))
        (.forRange (.litInt 0) (.litInt n)
          (.assign (.there .here) (.ibin .add (.var (.there .here)) (.var .here)))) :
        Stmt { params := [], bufs := [] } [.int])
      (fun _ => True) (fun _ σ => 2 * σ.ρ.1 = (n : Int) * (n - 1)) eposts := by
  vcgen invariants
  | inv1 => fun l h i σ => l = 0 ∧ h = n ∧ 0 ≤ i ∧ i ≤ max 0 h ∧ 2 * σ.ρ.1 = i * (i - 1)
  all_goals simp_all [Env.set, Expr.eval, Env.get, IBin.eval, St.pop]
  all_goals first
    | omega
    | (rename_i a; obtain ⟨_, _, _, _, _, h⟩ := a; linarith)

/--
info: 'NumLean.Tests.KernelLang.Vcgen.sum_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms sum_loop

/-- A staged loop of stores, `for% i in [0:n] do out[i] := i`: it issues `n` stores (the triples speak about the
stores a statement issues; the invariant of a staged loop is by the number of statements done). -/
theorem staged_stores (n : Nat) :
    Triple (Stmt.seqOf (List.ofFn fun i : Fin n => Stmt.store .here (.litInt i.val) (.litInt i.val)) :
        Stmt { params := [], bufs := [], outs := [.int] } [])
      (fun σ => σ.ws = []) (fun _ σ => σ.ws.length = n) eposts := by
  vcgen invariants
  | inv1 => fun k σ => σ.ws.length = k
  all_goals simp_all

/-- From the triple to the semantics, in a model: the statement issues `n` stores (`Stmt.Lemmas.of_triple`). -/
theorem staged_stores_writes {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (n : Nat)
    (c : Ctx R { params := [], bufs := [], outs := [.int] }) :
    ((Stmt.seqOf (List.ofFn fun i : Fin n => Stmt.store .here (.litInt i.val) (.litInt i.val)) :
        Stmt { params := [], bufs := [], outs := [.int] } []).writes c ()).length = n :=
  Stmt.Lemmas.of_triple (eposts := ⟨⟩) (staged_stores n) c () rfl

/--
info: 'NumLean.Tests.KernelLang.Vcgen.staged_stores_writes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms staged_stores_writes

end NumLean.Tests.KernelLang.Vcgen
