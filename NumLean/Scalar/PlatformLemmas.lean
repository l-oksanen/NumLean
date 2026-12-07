/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import NumLean.Scalar.Platform

/-!
# Lemmas about `Platform.select`

Tier 2. The rules that the automation needs for the one combinator of a selection,
`Platform.select R (cpu := a) (gpu := b)` (`Scalar/Platform.lean`), in the namespace
`Platform.Lemmas`. Every rule that concludes something about a selection takes both branches: there
is no lemma that lets one branch stand for the other without a proof about the other. The only way
to drop a branch is a proof of the platform (`select_of_cpu`, `select_of_gpu`, in `Scalar/Platform.lean`
with the tactic `split_platform` that uses them), which exists at
`Float32` and `Float64` (`platform_float64`, `select_float64`, ...) and not at `ℝ`.

* Cases: `select_eq` (both branches equal `c`), `select_cases`
  (a property of both branches, each under the hypothesis on the platform); the tactic
  `split_platform` is in `Scalar/Platform.lean`.
* `simp`: `select_self`, `select_select_left`, `select_select_right`, `select_apply`, `platform_float64`,
  `platform_float32`, `select_float64`, `select_float32`; the congruence `select_congr` (`@[congr]`).
* Pushing through: `apply_select`, `select_apply`, `comp_select`, `select_comp`, `select_fun`.
* `fun_prop`: `continuous_select`, `continuousAt_select`, `differentiable_select`,
  `differentiableAt_select`, for `fun x => Platform.select R (f x) (g x)`. NumLean does not import
  measure theory, so there is no `Measurable` rule.
-/

@[expose] public section

namespace NumLean.Platform.Lemmas

variable {R : Type} [HasPlatform R] {α : Sort u} {β : Sort v}

/-! ## Cases -/

/-- A property of a selection from the property of each branch, under the hypothesis on the
platform. -/
theorem select_cases {motive : α → Prop} {a b : α} (hcpu : platform R = .cpu → motive a)
    (hgpu : platform R = .gpu → motive b) : motive (Platform.select R a b) := by
  cases h : platform R
  · rw [select_of_cpu h]; exact hcpu h
  · rw [select_of_gpu h]; exact hgpu h

/-- Both branches equal `c` (each under the hypothesis on the platform), so the selection does. -/
theorem select_eq {a b c : α} (hcpu : platform R = .cpu → a = c) (hgpu : platform R = .gpu → b = c) :
    Platform.select R a b = c :=
  select_cases (motive := (· = c)) hcpu hgpu

/-! ## `simp` -/

/-- Equal branches: the selection is the branch. -/
@[simp]
theorem select_self (a : α) : Platform.select R a a = a :=
  select_eq (fun _ => rfl) fun _ => rfl

/-- A selection in the `cpu` branch of a selection by the same scalar is its `cpu` branch. -/
@[simp]
theorem select_select_left (a b c : α) :
    Platform.select R (Platform.select R a b) c = Platform.select R a c := by
  cases h : platform R <;> simp only [Platform.select, h]

/-- A selection in the `gpu` branch of a selection by the same scalar is its `gpu` branch. -/
@[simp]
theorem select_select_right (a b c : α) :
    Platform.select R a (Platform.select R b c) = Platform.select R a c := by
  cases h : platform R <;> simp only [Platform.select, h]

/-- Congruence in both branches, each under the hypothesis on the platform. -/
@[congr]
theorem select_congr {a a' b b' : α} (hcpu : platform R = .cpu → a = a')
    (hgpu : platform R = .gpu → b = b') : Platform.select R a b = Platform.select R a' b' := by
  cases h : platform R
  · simp only [select_of_cpu h, hcpu h]
  · simp only [select_of_gpu h, hgpu h]

/-- `Float64` runs on the `cpu`. -/
@[simp]
theorem platform_float64 : platform Float64 = .cpu := rfl

/-- `Float32` runs on the `cpu`. -/
@[simp]
theorem platform_float32 : platform Float32 = .cpu := rfl

/-- At `Float64` the selection is its `cpu` branch, by `rfl`. -/
@[simp]
theorem select_float64 (a b : α) : Platform.select Float64 a b = a := rfl

/-- At `Float32` the selection is its `cpu` branch, by `rfl`. -/
@[simp]
theorem select_float32 (a b : α) : Platform.select Float32 a b = a := rfl

/-! ## Application and composition -/

/-- A function of a selection is the selection of the function of the branches. -/
theorem apply_select (f : α → β) (a b : α) :
    f (Platform.select R a b) = Platform.select R (f a) (f b) := by
  cases h : platform R <;> simp only [Platform.select, h]

/-- A selected function applied is the selection of the applied branches. -/
@[simp]
theorem select_apply {γ : α → Sort v} (f g : (x : α) → γ x) (x : α) :
    Platform.select R f g x = Platform.select R (f x) (g x) := by
  cases h : platform R <;> simp only [Platform.select, h]

/-- A selected function is the function of the selections of its values. -/
theorem select_fun {γ : α → Sort v} (f g : (x : α) → γ x) :
    Platform.select R f g = fun x => Platform.select R (f x) (g x) := by
  funext x; exact select_apply f g x

/-- A function after a selected function. -/
theorem comp_select {γ : Sort w} (k : β → γ) (f g : α → β) :
    k ∘ Platform.select R f g = Platform.select R (k ∘ f) (k ∘ g) := by
  cases h : platform R <;> simp only [Platform.select, h]

/-- A selected function after a function. -/
theorem select_comp {γ : Sort w} (f g : β → γ) (k : α → β) :
    Platform.select R f g ∘ k = Platform.select R (f ∘ k) (g ∘ k) := by
  cases h : platform R <;> simp only [Platform.select, h]

/-! ## `fun_prop` -/

section FunProp

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : X → Y}

/-- A selection of continuous functions is continuous. -/
@[fun_prop]
theorem continuous_select (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => Platform.select R (f x) (g x)) := by
  rw [← select_fun]; exact select_cases (fun _ => hf) (fun _ => hg)

/-- A selection of functions continuous at `x` is continuous at `x`. -/
@[fun_prop]
theorem continuousAt_select {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun x => Platform.select R (f x) (g x)) x := by
  rw [← select_fun]; exact select_cases (motive := (ContinuousAt · x)) (fun _ => hf) (fun _ => hg)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f g : E → F}

/-- A selection of differentiable functions is differentiable. -/
@[fun_prop]
theorem differentiable_select (hf : Differentiable 𝕜 f) (hg : Differentiable 𝕜 g) :
    Differentiable 𝕜 (fun x => Platform.select R (f x) (g x)) := by
  rw [← select_fun]; exact select_cases (fun _ => hf) (fun _ => hg)

/-- A selection of functions differentiable at `x` is differentiable at `x`. -/
@[fun_prop]
theorem differentiableAt_select {x : E} (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    DifferentiableAt 𝕜 (fun x => Platform.select R (f x) (g x)) x := by
  rw [← select_fun]
  exact select_cases (motive := (DifferentiableAt 𝕜 · x)) (fun _ => hf) (fun _ => hg)

end FunProp

end NumLean.Platform.Lemmas
