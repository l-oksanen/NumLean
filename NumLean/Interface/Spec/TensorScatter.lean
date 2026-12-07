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
public import NumLean.Loop
public import NumLean.Loop.FoldLemmas

/-!
# `Vector` specification of the scatter-add

`Vector.tensorScatterAdd` is the ordered reference scatter-add: the fold follows
`for_all i in 0...shape`, so repeated destinations update the accumulator repeatedly, which also
fixes the floating-point accumulation order. `Vector.tensorScatterContribution` is the source entry
of a logical position, `Vector.tensorScatterAddAt` the independent scalar fold for one destination, and
`Vector.tensorScatterContributionSum` the commutative finite-sum presentation of the contributions of
one destination. They are the semantics of `TensorScatter` (`NumLean/Interface/TensorScatter.lean`);
the lemmas relating them (`Vector.getElem_tensorScatterAdd`,
`Vector.tensorScatterAddAt_eq_initial_add_contributionSum`) are in
`NumLean/Interface/Spec/TensorScatterLemmas.lean`.
-/

@[expose] public section

namespace NumLean
namespace Vector

open Tensor

variable {K : Type*} {m n : Nat} {r : Rank} {shape : Shape r}

/-- Ordered reference scatter-add.

The fold follows `for_all i in 0...shape`; repeated destination locations deliberately update
the accumulator repeatedly, so this definition also fixes floating-point accumulation order. -/
def tensorScatterAdd [Add K]
    (src : Vector K n) (srcMap : Layout shape h(n))
    (dst : Vector K m) (dstMap : Layout shape h(m)) : Vector K m :=
  Fold.fold (0...shape) dst fun i hi acc =>
    let source := getElem src (srcMap i : Nat) (by
      simpa using (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt_of_mem srcMap) i hi)
    let destination := getElem acc (dstMap i : Nat) (by
      simpa using (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt_of_mem dstMap) i hi)
    setElem acc (dstMap i : Nat) (destination + source) (by
      simpa using (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt_of_mem dstMap) i hi)

/-- The source contribution selected by a logical scatter position. -/
def tensorScatterContribution
    (src : Vector K n) (srcMap : Layout shape h(n)) (i : FinHTuple shape) : K :=
  src[srcMap i]

/-- The ordered per-destination reference result.  This independent scalar fold starts at the
initial destination value and adds only logical visits mapped to `destination`. -/
def tensorScatterAddAt [Add K]
    (src : Vector K n) (srcMap : Layout shape h(n))
    (dst : Vector K m) (dstMap : Layout shape h(m)) (destination : Fin m) : K :=
  Fold.fold (0...shape) dst[destination] fun i hi acc =>
    if (dstMap i : Nat) = destination.1 then
      acc + getElem src (srcMap i : Nat) (by
        simpa using (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt_of_mem srcMap) i hi)
    else
      acc

/-- The commutative finite-sum presentation of exactly the logical contributions routed to one
destination.  It is intentionally separate from `tensorScatterAddAt`, whose fold order is the
specification used for Float. -/
noncomputable def tensorScatterContributionSum [AddCommMonoid K]
    (src : Vector K n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(m))
    (destination : Fin m) : K := by
  classical
  exact ∑ i ∈ (NumLean.entries (0...shape)).toFinset,
    if (dstMap i.1 : Nat) = destination.1 then
      tensorScatterContribution src srcMap ⟨i.1, (HTuple.Range.lt_of_mem_zero_range i.2)⟩ else 0

end Vector
end NumLean
