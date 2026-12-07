/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.SetElem
public import NumLean.Index.Layout
public import NumLean.Index.FinHTuple.MapLemmas
public import NumLean.Index.LayoutLemmas
public import NumLean.Index.Internal.Descriptor
public import NumLean.Index.ShapeLemmas
public import NumLean.Index.Internal.Pretty
public import NumLean.Loop.Range.HTupleLemmas
public import NumLean.Loop.ForAll
public import NumLean.Loop.Range.RcoLoops

/-!
# `Tensor.Layout.map`: the `Vector` specification of a layout update

`Tensor.Layout.map layout xs f` replaces, at each logical index `i` of the shape of `layout`, the
physical entry `xs[layout i]` by `f i xs[layout i]`; entries outside the range of `layout` are
unchanged. `Tensor.Layout.map₂` is the same with a second layout read at the same logical index. They
are the building block of the other specifications in this folder: `NumLean/Interface/Spec/TensorType.lean`
(`Vector.copySliceSelf`, `Vector.swapSliceSelf`) and `NumLean/Interface/Spec/TensorScatter.lean`. The entries
of the result are in `NumLean/Interface/Spec/LayoutMapLemmas.lean` (`Tensor.Layout.Lemmas.getElem_map`,
`Tensor.Layout.Lemmas.getElem_map₂`, `Fold.fold_layout_ext`).
-/

@[expose] public section

namespace NumLean

namespace Tensor

namespace Layout

open Classical

/-- Update exactly the entries targeted by a flat layout.

`map layout xs f` traverses the logical source shape of `layout`; at each logical index `i`, it
replaces the physical entry `xs[layout i]` by `f i xs[layout i]`. Entries outside
`layout.rangeNat` are left unchanged. -/
def map {C : Type u} {α : Type v} {valid : C → Nat → Prop}
    [GetElem C Nat α valid] [SetElem C Nat α valid]
    {n : Nat} {r : Rank} {shape : Shape r}
    (layout : Layout shape h(n)) (xs : C)
    (f : FinHTuple shape → α → α)
    (hvalid : ∀ xs i, i < n → valid xs i := by intros; get_elem_tactic) : C :=
  Fold.fold (0...shape) xs fun i hi xs =>
    setElem xs (layout i : Nat)
      (f ⟨i, (HTuple.Range.lt_of_mem_zero_range hi)⟩ (getElem xs (layout i : Nat)
        (hvalid xs (layout i : Nat) (by simpa using (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt_of_mem layout) i hi))))
      (hvalid xs (layout i : Nat) (by simpa using (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt_of_mem layout) i hi))

set_option backward.do.legacy false

/-- Update exactly the entries targeted by a flat layout, from two entries.

`map₂ layout layout' xs f` traverses the logical shape; at each logical index `i`, it replaces the
physical entry `xs[layout i]` by `f i xs[layout i] xs[layout' i]`. Entries outside the range of
`layout` are left unchanged. -/
def map₂ {C : Type u} {α : Type v} {valid : C → Nat → Prop}
    [GetElem C Nat α valid] [SetElem C Nat α valid]
    {n : Nat} {r : Rank} {shape : Shape r}
    (layout layout' : Layout shape h(n)) (xs : C)
    (f : FinHTuple shape → α → α → α)
    (hvalid : ∀ xs i, i < n → valid xs i := by intros; get_elem_tactic) : C :=
  Fold.fold (0...shape) xs fun i hi xs =>
    let j : Nat := layout i
    let j' : Nat := layout' i
    let xj := getElem xs j (hvalid xs j (by simpa using (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt_of_mem layout) i hi))
    let xj' := getElem xs j' (hvalid xs j' (by simpa using (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt_of_mem layout') i hi))
    setElem xs j (f ⟨i, (HTuple.Range.lt_of_mem_zero_range hi)⟩ xj xj')
      (hvalid xs j (by simpa using (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt_of_mem layout) i hi))

end Layout
end Tensor
end NumLean
