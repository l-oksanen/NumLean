module

public import NumLean.Index.FinHTuple
public import NumLean.Index.FinHTupleLemmas
public import NumLean.Index.HTuple.Range
public import NumLean.Index.TensorIndexTypeInstances
public import NumLean.Loop.Internal.HTupleFold
public import NumLean.Loop.Internal.RcoNative
public import NumLean.Loop.Range.HTupleLemmas
public import NumLean.Loop.Range.HTupleLoops

/-!
# The entries of a zero-origin tuple range are in row-major order

`NumLean.entries (0...ns)` is the enumeration that NumLean's folds (`for_all i in 0...ns`) follow. For the
complex kernels, which fold over the row-major position `k = 0, 1, …`:

* `Cx.Lemmas.entries_rowMajorIndex`: the row-major indices of the entries are `0, 1, …, ns.numel - 1`, in order;
* `Cx.Lemmas.entries_map_ofEntry`: the entries, as index tuples, are `fromFin 0, fromFin 1, …`;
* `Cx.Lemmas.foldl_entries_eq_fin_foldl`: **a left fold over the entries is the left fold over the row-major
  positions**, `Fin.foldl ns.numel (fun acc k => F acc (fromFin k)) init`.
-/

@[expose] public section

namespace NumLean.KernelLang.Cx.Lemmas

open NumLean NumLean.Tensor

/-- The positions `y + b x` for `x < a`, `y < b`, the outer index first, are `0, …, a b - 1` in order. -/
theorem range_mul (a b : Nat) :
    List.range (a * b) = (List.range a).flatMap fun x => (List.range b).map fun y => y + b * x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append]
    simp [Nat.mul_comm, Nat.add_comm]

/-- **The row-major indices of the entries of `0...ns` are `0, 1, …` in order.** -/
theorem entries_rowMajorIndex : ∀ {p : HTuple.Profile} (ns : HTuple Nat p),
    (NumLean.entries ((0 : HTuple Nat p)...ns)).map (fun e => e.1.rowMajorIndex ns) = List.range ns.numel
  | .unit, .unit => rfl
  | .leaf, .leaf n => by
    have h : (rcoNativeEntries ((0 : Nat)...n : Std.Rco Nat)).map Subtype.val = List.range' 0 (n - 0) :=
      rcoNativeEntries_nat_map_val ((0 : Nat)...n : Std.Rco Nat)
    refine (List.map_map (l := NumLean.entries ((0 : Nat)...n : Std.Rco Nat))).trans ?_
    exact h.trans (List.range_eq_range' (n := n)).symm
  | .prod p q, .prod l r => by
    have e1 := entries_rowMajorIndex l
    have e2 := entries_rowMajorIndex r
    refine (List.map_flatMap (l := NumLean.entries ((0 : HTuple Nat p)...l))).trans ?_
    refine Eq.trans ?_ (range_mul l.numel r.numel).symm
    rw [← e1, ← e2]
    refine Eq.trans ?_ (List.flatMap_map ..).symm
    refine List.flatMap_congr fun a _ => ?_
    refine List.map_map.trans (Eq.trans ?_
      (List.map_map (l := NumLean.entries ((0 : HTuple Nat q)...r))
        (f := fun e => e.1.rowMajorIndex r) (g := fun y => y + r.numel * a.1.rowMajorIndex l)).symm)
    rfl

/-- **The entries of `0...ns`, as index tuples, are `fromFin 0, fromFin 1, …`.** -/
theorem entries_map_ofEntry {p : HTuple.Profile} (ns : HTuple Nat p) :
    (NumLean.entries ((0 : HTuple Nat p)...ns)).map FinHTuple.ofEntry
      = (List.finRange ns.numel).map (IndexType.fromFin (I := FinHTuple ns)) := by
  have hinj : Function.Injective fun t : FinHTuple ns => (IndexType.toFin t).val := fun a b h => by
    rw [← IndexType.fromFin_toFin a, ← IndexType.fromFin_toFin b, Fin.ext h]
  refine List.map_injective_iff.2 hinj ?_
  refine List.map_map.trans (Eq.trans ?_ List.map_map.symm)
  refine (entries_rowMajorIndex ns).trans ?_
  have h2 : ((fun t : FinHTuple ns => (IndexType.toFin t).val) ∘ IndexType.fromFin (I := FinHTuple ns))
      = fun k : Fin ns.numel => k.val := by
    funext k
    show (IndexType.toFin (IndexType.fromFin (I := FinHTuple ns) k)).val = k.val
    rw [IndexType.toFin_fromFin]
  rw [h2, List.map_coe_finRange_eq_range]

/-- **A left fold over the entries of `0...ns` is the left fold over the row-major positions.** -/
theorem foldl_entries_eq_fin_foldl {β : Type} {p : HTuple.Profile} (ns : HTuple Nat p)
    (F : β → FinHTuple ns → β) (init : β) :
    (NumLean.entries ((0 : HTuple Nat p)...ns)).foldl (fun acc j => F acc (FinHTuple.ofEntry j)) init
      = Fin.foldl ns.numel (fun acc k => F acc (IndexType.fromFin k)) init := by
  rw [Fin.foldl_eq_foldl_finRange]
  have h1 := List.foldl_map (f := FinHTuple.ofEntry (ns := ns)) (g := F)
    (l := NumLean.entries ((0 : HTuple Nat p)...ns)) (init := init)
  have h2 := List.foldl_map (f := IndexType.fromFin (I := FinHTuple ns)) (g := F)
    (l := List.finRange ns.numel) (init := init)
  rw [← h1, entries_map_ofEntry, h2]

end NumLean.KernelLang.Cx.Lemmas
