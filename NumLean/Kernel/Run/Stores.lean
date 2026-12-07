/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Eval

/-!
# Lists of stores

A launch issues stores `(destination, value)` to an output of `m` elements. `Stores.run` applies a list of them in
order (a store outside the output does nothing); `Stores.Independent` says that no two stores of the list go to the
same location of the output, which is what makes the result independent of the order a device runs the work items
in (`Stores.Lemmas.run_perm`, in `Run/StoresLemmas.lean`).

No theorem is kept here: `Stores.Lemmas.independent_of_inj` (stores whose destination determines the work item
and the slot are independent), which the launches take as their proof of independence, is in
`Run/StoresLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

/-! ### Lists of stores -/

namespace Stores

variable {α : Type}

/-- The destination `d` is a location of an output of `m` elements. -/
def InB (m : Nat) (d : Int) : Prop := 0 ≤ d ∧ d < m

instance (m : Nat) (d : Int) : Decidable (InB m d) := by unfold InB; infer_instance

/-- One store `out[w.1] := w.2` into an output of `m` elements; nothing outside of it. -/
def store (m : Nat) (f : Nat → α) (w : Int × α) : Nat → α :=
  if InB m w.1 then Function.update f w.1.toNat w.2 else f

/-- **The sequential meaning**: the stores of the list in order, from the initial contents `f`. -/
def run (m : Nat) (ws : List (Int × α)) (f : Nat → α) : Nat → α := ws.foldl (store m) f

/-- The stores are independent: no two of them inside the output have the same destination. -/
def Independent (m : Nat) (ws : List (Int × α)) : Prop :=
  ((ws.filter fun w => InB m w.1).map Prod.fst).Nodup

/-- **Stores computed in place**: the computations `cs` in order, each from the contents at its turn (`comp f c`
is the store of `c` when the output holds `f`). This is what a launch does that updates a buffer in place and
reads it. -/
def runLive {ι : Type} (m : Nat) (comp : (Nat → α) → ι → Int × α) (cs : List ι) (f : Nat → α) : Nat → α :=
  cs.foldl (fun f c => store m f (comp f c)) f

/-- The stores done by the array update that a host computes with. -/
def runArray (ws : List (Int × α)) (a : Array α) : Array α :=
  ws.foldl (fun a w => if InB a.size w.1 then a.setIfInBounds w.1.toNat w.2 else a) a

end Stores

end NumLean.KernelLang
