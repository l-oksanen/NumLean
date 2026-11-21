module

public import NumLean.Kernel.IR.Eval

/-!
# Lists of stores

A launch issues stores `(destination, value)` to an output of `m` elements. `Stores.run` applies a list of them in
order (a store outside the output does nothing); `Stores.Independent` says that no two stores of the list go to the
same location of the output, which is what makes the result independent of the order a device runs the work items
in (`Stores.Lemmas.run_perm`, in `Run/StoresLemmas.lean`).

Proof obligation kept here: `Stores.Lemmas.independent_of_inj` (stores whose destination determines the work item
and the slot are independent).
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

/-- The stores of `n` work items, the work item `i` with the slots `0 … cnt i - 1`, are independent when the
destination inside the output determines the work item and the slot. -/
theorem Lemmas.independent_of_inj {m : Nat} (n : Nat) (cnt : Nat → Nat) (d : Nat → Nat → Int) (v : Nat → Nat → α)
    (h : ∀ i s i' s', i < n → s < cnt i → i' < n → s' < cnt i' → InB m (d i s) → d i s = d i' s' →
      i = i' ∧ s = s') :
    Independent m ((List.range n).flatMap fun i => (List.range (cnt i)).map fun s => (d i s, v i s)) := by
  -- the stores are the image of the list of the pairs (work item, slot), which has no duplicates
  let pairs : List (Nat × Nat) := (List.range n).flatMap fun i => (List.range (cnt i)).map fun s => (i, s)
  have hmem : ∀ p : Nat × Nat, p ∈ pairs ↔ p.1 < n ∧ p.2 < cnt p.1 := by
    intro ⟨i, s⟩
    simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨i', hi', s', hs', rfl, rfl⟩
      exact ⟨hi', hs'⟩
    · rintro ⟨hi, hs⟩
      exact ⟨i, hi, s, hs, rfl, rfl⟩
  have hnd : pairs.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · exact List.nodup_range.map fun a b hab => (Prod.mk.inj hab).2
    · refine List.nodup_range.pairwise_of_forall_ne fun i _ i' _ hne => ?_
      intro p hp hp'
      simp only [List.mem_map] at hp hp'
      obtain ⟨_, _, rfl⟩ := hp
      obtain ⟨_, _, e⟩ := hp'
      exact hne (Prod.mk.inj e).1.symm
  have heq : ((List.range n).flatMap fun i => (List.range (cnt i)).map fun s => (d i s, v i s))
      = pairs.map fun p => (d p.1 p.2, v p.1 p.2) := by
    simp only [pairs, List.map_flatMap, List.map_map]
    rfl
  unfold Independent
  rw [heq, List.filter_map, List.map_map]
  refine List.Nodup.map_on ?_ (hnd.filter _)
  intro p hp q hq e
  simp only [List.mem_filter, Function.comp, decide_eq_true_eq] at hp hq
  obtain ⟨h1, h2⟩ := (hmem p).1 hp.1
  obtain ⟨h3, h4⟩ := (hmem q).1 hq.1
  obtain ⟨e1, e2⟩ := h p.1 p.2 q.1 q.2 h1 h2 h3 h4 hp.2 e
  exact Prod.ext e1 e2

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
