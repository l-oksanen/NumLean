module

public import NumLean.Kernel.Scatter.Internal.Ordered
public import NumLean.Loop.Range.HTupleLoops
public import NumLean.Loop.Internal.RcoNative

/-!
# The entries of a box of hierarchical tuples, in order

`Internal.entries_rowMajorIndex`: the entries of `0...shape` (the order of `for_all i in 0...shape`) have the
row-major positions `0, 1, …, shape.numel - 1`, in this order. The order of the traversal is what fixes the order
in which `Vector.tensorScatterAdd` adds into a destination, so the kernel that reproduces it needs it.
-/

@[expose] public section

namespace NumLean.KernelLang.ScatterAdd

/-- **The entries of `0...shape` have the row-major positions `0, 1, …, shape.numel - 1`, in this order.** -/
theorem Internal.entries_rowMajorIndex : ∀ {p : HTuple.Profile} (shape : HTuple Nat p),
    (NumLean.entries ((0 : HTuple Nat p)...shape)).map (fun x => x.1.rowMajorIndex shape)
      = List.range shape.numel
  | .unit, .unit => rfl
  | .leaf, .leaf n => by
    show ((NumLean.entries (0...n : Std.Rco Nat)).map fun idx =>
        (⟨.leaf idx.1, HTuple.Range.mem_leaf_iff.2 idx.2⟩ :
          {i : HTuple Nat .leaf // i ∈ ((HTuple.leaf 0)...(HTuple.leaf n) : Std.Rco (HTuple Nat .leaf))})).map
        (fun x => x.1.rowMajorIndex (.leaf n)) = List.range n
    rw [List.map_map]
    have h := rcoNativeEntries_nat_map_val (0...n : Std.Rco Nat)
    simp only [Nat.sub_zero, List.range'_eq_map_range, Nat.zero_add,
      List.map_id'] at h
    exact h
  | .prod p q, .prod l r => by
    have hl := Internal.entries_rowMajorIndex l
    have hr := Internal.entries_rowMajorIndex r
    show ((NumLean.entries ((0 : HTuple Nat p)...l)).flatMap fun idx₀ =>
        (NumLean.entries ((0 : HTuple Nat q)...r)).map fun idx₁ =>
          (⟨.prod idx₀.1 idx₁.1, HTuple.Range.mem_prod_iff.2 ⟨idx₀.2, idx₁.2⟩⟩ :
            {i : HTuple Nat (.prod p q) // i ∈ (((0 : HTuple Nat p).prod 0)...(l.prod r) :
              Std.Rco (HTuple Nat (.prod p q)))})).map
        (fun x => x.1.rowMajorIndex (.prod l r)) = List.range (l.numel * r.numel)
    rw [List.map_flatMap, Internal.range_mul, ← hl, List.flatMap_map]
    refine List.flatMap_congr fun a _ => ?_
    rw [List.map_map, ← hr, List.map_map]
    refine List.map_congr_left fun b _ => ?_
    show b.1.rowMajorIndex r + r.numel * a.1.rowMajorIndex l = _
    rw [Function.comp_apply, Nat.mul_comm, Nat.add_comm]

end NumLean.KernelLang.ScatterAdd
