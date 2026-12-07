/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Floor
public import NumLean.Rounding.Scalar
public import NumLean.Scalar.Real

/-!
# `floorIn`: the precondition from facts about the real value

The precondition of `Lib.floorIn lo hi` (`Lib/Floor.lean`) is stated in the vocabulary of `ROps` (`IsFinite`,
`floorInt`), so that it means something in every model. A caller proves it from what it knows of the value:

* `Lib.Lemmas.floorIn_pre_of_mem`: for a finite float (any `R` with `LawfulRoundingROps`, which covers `Float32`
  and `Float64`) whose real value `toReal x` lies in `[lo, hi)`;
* `Lib.Lemmas.floorIn_pre_real`: over `ℝ`, the precondition is `lo ≤ x < hi`.

`Lib.Lemmas.floorIn_spec_of_isFinite` is the value of a call on a finite argument: the floor of `toReal x`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Lib

variable {lo hi : Int}

/-- The precondition of a call of `floorIn lo hi`: the argument is finite and its floor is in `[lo, hi)`. -/
theorem Lemmas.floorIn_pre_iff {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    (xs : Env R [.real]) :
    (floorIn lo hi).Pre xs ↔ ROps.IsFinite xs.1 ∧ lo ≤ ROps.floorInt xs.1 ∧ ROps.floorInt xs.1 < hi :=
  Iff.rfl

/-- **The precondition of `floorIn lo hi` from the real value**: a finite `x` whose real value is in `[lo, hi)`
satisfies it, in every model with the rounding laws (`Float32`, `Float64`). -/
theorem Lemmas.floorIn_pre_of_mem {R : Type} [ROps R] [ToReal R] [LawfulRoundingROps R]
    {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {x : R} (hx : ROps.IsFinite x)
    (h0 : (lo : ℝ) ≤ toReal x) (h1 : toReal x < hi) : (floorIn lo hi).Pre (Rt := Rt) (x, ()) := by
  refine ⟨hx, ?_, ?_⟩
  · show lo ≤ ROps.floorInt x
    rw [LawfulRoundingROps.floorInt_eq hx]
    exact Int.le_floor.mpr h0
  · show ROps.floorInt x < hi
    rw [LawfulRoundingROps.floorInt_eq hx]
    exact Int.floor_lt.mpr h1

/-- **Over `ℝ` the precondition of `floorIn lo hi` is `lo ≤ x < hi`.** -/
theorem Lemmas.floorIn_pre_real {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] {x : ℝ} :
    (floorIn lo hi).Pre (Rt := Rt) (x, ()) ↔ (lo : ℝ) ≤ x ∧ x < hi := by
  constructor
  · rintro ⟨_, h0, h1⟩
    exact ⟨Int.le_floor.mp h0, Int.floor_lt.mp h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨rfl, Int.le_floor.mpr h0, Int.floor_lt.mpr h1⟩

/-- The value of a call of `floorIn lo hi` on a finite argument is the floor of its real value. -/
theorem Lemmas.floorIn_spec_of_isFinite {R : Type} [ROps R] [ToReal R] [LawfulRoundingROps R]
    {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {x : R} (hx : ROps.IsFinite x) :
    (floorIn lo hi).spec (Rt := Rt) (x, ()) = ⌊toReal x⌋ :=
  LawfulRoundingROps.floorInt_eq hx

end Lib

end NumLean.KernelLang
