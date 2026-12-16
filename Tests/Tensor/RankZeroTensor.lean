/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.OperationsLemmas
public import NumLean.Index.Shape
public import NumLean.Index.ShapeLemmas
public import NumLean.Index.TensorIndexTypeLemmas
public import NumLean.Scalar.Real
public import NumLean.Scalar.Real.Storage
public import NumLean.Kernel.Host.Model

@[expose] public section

open NumLean
open NumLean.Tensor

namespace Tests.RankZeroTensor

example : (hp() : HTuple.Profile).size = 0 := rfl

example : (hp() : HTuple.Profile).allCoarsenings = #[hp(•), hp()] := rfl

example : (h() : HTuple Nat hp()).allCoarseningsMap (fun _ => (7 : Nat)) =
    #[⟨hp(•), h(7)⟩, ⟨hp(), h()⟩] := rfl

example : (h() : Shape hp()).numel = 1 := rfl

example : (h() : Shape hp()).rowMajorIndex h() = 0 := rfl

example : (h() : Shape hp()).colMajorIndex h() = 0 := rfl

example : HTuple.rowMajorUnflatten (h() : Shape hp()) 0 = h() := rfl

example : HTuple.colMajorUnflatten (h() : Shape hp()) 0 = h() := rfl

example : HTuple.Range.card (h() : Shape hp()) h() = 1 := rfl

example : HTuple.Range.fold (r := (h() : HTuple Nat hp())...h()) 0
    (fun _ _ count => count + 1) = 1 := rfl

example (i : FinHTuple (h() : Shape hp())) : i.val = h() := by
  rcases i with ⟨i, hi⟩
  cases i
  rfl

example : Tensor.indexTypeOfShape (h() : Shape hp()) = Unit := rfl

example : Tensor.IndexTypeOfShape (h() : Shape hp()) Unit := inferInstance

example : TensorIndexType Unit 1 hp() h() := inferInstance

example : Tensor Real Unit → Tensor Real Unit := fun x => x

def scalar : Tensor Real Unit := Tensor.replicate 7

example : scalar[()] = 7 := by simp [scalar]

example : (scalar.set () 11)[()] = 11 := by
  change (setElem scalar () 11 True.intro)[()] = 11
  exact Tensor.Lemmas.getElem_set_eq scalar () 11 True.intro

example : ¬ ((h(2, 3) : HTuple Nat hp(•, •)) ≤ₑ h(1, 2)) := by
  exact HTuple.Lemmas.elementwise_lt_not_le_of_pos (p := hp(•, •)) (by decide) (by simp)

example : ¬ ((h(2, 3) : HTuple Nat hp(•, •)) <ₑ h(1, 2)) := by
  exact HTuple.Lemmas.elementwise_le_not_lt_of_pos (p := hp(•, •)) (by decide) (by simp)

example : (h(0) : Shape hp(•)).numel = 0 := rfl

example : IsEmpty (FinHTuple (h(0) : Shape hp(•))) := by
  constructor
  intro x
  rcases x with ⟨i, hi⟩
  cases i with
  | leaf i =>
      simp at hi

end Tests.RankZeroTensor
