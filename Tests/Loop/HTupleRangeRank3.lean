/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Data.Vector.Algebra
public import NumLean.Storage.SetElem
public import NumLean.Interface.Spec.LayoutMap
public import NumLean.Interface.Spec.LayoutMapLemmas
public import NumLean.Index.OrderLemmas
public import NumLean.Interface.Spec.TensorAlgebra
public import NumLean.Interface.Spec.TensorKernel
public import NumLean.Interface.Spec.TensorAlgebraLemmas
public import NumLean.Interface.Spec.TensorKernelLemmas
public import NumLean.Interface.Spec.TensorAlgebraFoldl
public import NumLean.Interface.Spec.TensorType
public import NumLean.Interface.Spec.TensorTypeLemmas
public import NumLean.Interface.Spec.TensorScatter
public import NumLean.Interface.Spec.TensorScatterLemmas
public import NumLean.Loop.Range.HTuple
public meta import NumLean.Index.HTuple
public meta import NumLean.Index.HTupleLemmas
public meta import NumLean.Index.HTuple.Notation
public meta import NumLean.Index.HTuple.RefinesLemmas
public meta import NumLean.Index.Internal.Descriptor
public meta import NumLean.Index.HTuple.Range
public meta import NumLean.Index.HTuple.RangeLemmas
public meta import NumLean.Loop.Range.HTuple

@[expose] public section

/-! The rank-3 `HTuple` range `(0 : HTuple Nat Rank3)...h(2, 2, 2)` and its `.enum` (iteration counts),
and the `Vector` order notation examples (`≤ₑ`, `<ₑ`, `≤ˡ`, `≤ᶜ`). -/

open NumLean

namespace Tests.HTupleRangeRank3

abbrev Rank3 := HTuple.Profile.prod .leaf (.prod .leaf .leaf)

#guard (Id.run do
    let mut n := 0
    for _ in (0 : HTuple Nat Rank3)...h(2, 2, 2) do
      n := n + 1
    pure n) = 8

#guard (Id.run do
    let mut n := 0
    for _ in ((0 : HTuple Nat Rank3)...h(2, 2, 2)).enum do
      n := n + 1
    pure n) = 8

example : (Vector.ofFn (fun _ : Fin 3 => 0) : Vector Nat 3) ≤ₑ Vector.ofFn (fun _ : Fin 3 => 1) := by
  intro i
  simp

example : (Vector.ofFn (fun _ : Fin 2 => 0) : Vector Nat 2) <ₑ Vector.ofFn (fun _ : Fin 2 => 1) := by
  intro i
  simp

example : (Vector.ofFn (fun i : Fin 2 => i.1) : Vector Nat 2) ≤ˡ Vector.ofFn (fun i : Fin 2 => i.1) := by
  left
  rfl

example : (Vector.ofFn (fun i : Fin 2 => i.1) : Vector Nat 2) ≤ᶜ Vector.ofFn (fun i : Fin 2 => i.1) := by
  left
  rfl

end Tests.HTupleRangeRank3
