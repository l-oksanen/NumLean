/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Prog

/-!
# Abstract environments: what is known of the locals, by position

The two analyses of `Machine/` keep what they know of the locals of a kernel in a list `List (Option V)`, by
position (de Bruijn index): `Bound.AEnv` with `V = Bound.BV` (`Machine/Bound.lean`) and `InBounds.AEnv` with
`V = InBounds.SV` (`Machine/InBounds.lean`). Their soundness proofs relate such a list to an environment through a
predicate `ok τ r x` ("the abstract value `r` describes the value `x` of type `τ`"), which holds of `none` (nothing
known). This file is that relation, once for both, in the namespace `AbsEnv`:

* `AbsEnv.EnvOK ok Γ ρa ρ`: every position of `ρa` describes the local of `ρ` at that position (`AbsEnv.HeadOK`
  for the innermost one); with `EnvOK.get`, `cons`, `set`, `setNone`, `forget`, `setFree`, `nil`, and
  `EnvOK.axisEnvFrom` for the indices along the axes of a work-group;
* `AbsEnv.ParamsOK mem bvs ρ`: the abstract values `bvs` describe the `int` values of `ρ`, position by position
  (`mem v x`: `v` describes `x`); with `ParamsOK.tail`, `cons`, `append`.

`Bound.EnvOK`/`Bound.ParamsOK` (`Internal/BoundValues.lean`, `Internal/BoundProg.lean`) and
`InBounds.EnvOK`/`InBounds.ParamsOK` (`Internal/InBoundsValues.lean`, `Internal/InBoundsProg.lean`) are the two
instances.
-/

@[expose] public section

namespace NumLean.KernelLang.AbsEnv

open NumLean.Tensor

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {V : Type}

/-- What the abstract environment says about the innermost local (its head, if any) holds of its value. -/
def HeadOK (ok : (τ : Ty) → Option V → τ.denote R → Prop) (σ : Ty) (h : Option (Option V)) (x : σ.denote R) :
    Prop :=
  ∀ r, h = some r → ok σ r x

/-- **The abstract environment describes the concrete one**: every position of `ρa` describes the local at that
position (a position beyond the end of `ρa` says nothing). -/
def EnvOK (ok : (τ : Ty) → Option V → τ.denote R → Prop) : (Γ : List Ty) → List (Option V) → Env R Γ → Prop
  | [], _, _ => True
  | σ :: Γ, ρa, ρ => HeadOK ok σ ρa.head? ρ.1 ∧ EnvOK ok Γ ρa.tail ρ.2

/-- **The abstract values `bvs` describe the `int` values of the environment `ρ`**, position by position:
`mem v x` says that `v` describes `x`. -/
def ParamsOK (mem : V → Int → Prop) {Γ : List Ty} (bvs : List (Option V)) (ρ : Env R Γ) : Prop :=
  ∀ (x : Var Γ .int) (v : V), bvs.getD x.idx none = some v → mem v (ρ.get x : Int)

variable {ok : (τ : Ty) → Option V → τ.denote R → Prop}

/-- What is known of the innermost local, as the head of the abstract environment. -/
theorem Lemmas.getD_zero_eq_head {ρa : List (Option V)} {v : V} (h : ρa.getD 0 none = some v) :
    ρa.head? = some (some v) := by
  cases ρa <;> simp_all

/-- What is known of an outer local is in the tail of the abstract environment. -/
theorem Lemmas.getD_succ_eq_tail (ρa : List (Option V)) (j : Nat) : ρa.getD (j + 1) none = ρa.tail.getD j none := by
  cases ρa <;> simp

/-- A local is described by what the abstract environment knows of it. -/
theorem Lemmas.EnvOK.get : {Γ : List Ty} → {τ : Ty} → (x : Var Γ τ) → (ρa : List (Option V)) → (ρ : Env R Γ) →
    EnvOK ok Γ ρa ρ → (v : V) → ρa.getD x.idx none = some v → ok τ (some v) (ρ.get x)
  | _, _, .here, _, _, h, v, hv => h.1 _ (Lemmas.getD_zero_eq_head hv)
  | _, _, .there x, ρa, ρ, h, v, hv =>
    Lemmas.EnvOK.get x ρa.tail ρ.2 h.2 v (by rw [← Lemmas.getD_succ_eq_tail]; exact hv)

/-- A new innermost local. -/
theorem Lemmas.EnvOK.cons {σ : Ty} {Γ : List Ty} {ρa : List (Option V)} {ρ : Env R Γ} {r : Option V}
    {x : σ.denote R} (hx : ok σ r x) (h : EnvOK ok Γ ρa ρ) : EnvOK ok (σ :: Γ) (r :: ρa) (x, ρ) :=
  ⟨fun r' hr' => by simp only [List.head?_cons, Option.some.injEq] at hr'; exact hr' ▸ hx, h⟩

/-- An abstract environment that knows nothing describes every environment. -/
theorem Lemmas.EnvOK.nil : {Γ : List Ty} → (ρ : Env R Γ) → EnvOK ok Γ [] ρ
  | [], _ => trivial
  | _ :: _, ρ => ⟨fun r hr => by simp at hr, Lemmas.EnvOK.nil ρ.2⟩

/-- **An assignment**: the local `x` gets the value `y` and the abstract value `r` that describes it. -/
theorem Lemmas.EnvOK.set : {Γ : List Ty} → {τ : Ty} → (x : Var Γ τ) → (ρa : List (Option V)) → (ρ : Env R Γ) →
    (r : Option V) → (y : τ.denote R) → ok τ r y → EnvOK ok Γ ρa ρ → EnvOK ok Γ (ρa.set x.idx r) (ρ.set x y)
  | _, _, .here, [], _, _, _, _, h => ⟨fun r' hr' => by simp [Var.idx] at hr', h.2⟩
  | _, _, .here, _ :: _, _, _, _, hy, h =>
    ⟨fun r' hr' => by
      simp only [Var.idx, List.set_cons_zero, List.head?_cons, Option.some.injEq] at hr'
      exact hr' ▸ hy, h.2⟩
  | _, _, .there x, [], ρ, r, y, hy, h =>
    ⟨fun r' hr' => by simp [Var.idx] at hr', Lemmas.EnvOK.set x [] ρ.2 r y hy h.2⟩
  | _, _, .there x, _ :: as, ρ, r, y, hy, h => ⟨h.1, Lemmas.EnvOK.set x as ρ.2 r y hy h.2⟩

section None

variable (hnone : ∀ (τ : Ty) (x : τ.denote R), ok τ none x)
include hnone

/-- Knowing nothing about a local is always right. -/
theorem Lemmas.EnvOK.setNone : {Γ : List Ty} → (ρa : List (Option V)) → (ρ : Env R Γ) → (j : Nat) →
    EnvOK ok Γ ρa ρ → EnvOK ok Γ (ρa.set j none) ρ
  | [], _, _, _, _ => trivial
  | σ :: Γ, ρa, ρ, j, h => by
    cases ρa with
    | nil => simpa using h
    | cons a as =>
      cases j with
      | zero =>
        refine ⟨fun r hr => ?_, by simpa using h.2⟩
        simp only [List.set_cons_zero, List.head?_cons, Option.some.injEq] at hr
        exact hr ▸ hnone σ ρ.1
      | succ j =>
        refine ⟨by simpa using h.1, ?_⟩
        have := Lemmas.EnvOK.setNone as ρ.2 j h.2
        simpa using this

/-- Forgetting what is known of some locals is always right. -/
theorem Lemmas.EnvOK.forget {Γ : List Ty} (ρ : Env R Γ) (js : List Nat) :
    ∀ ρa : List (Option V), EnvOK ok Γ ρa ρ → EnvOK ok Γ (js.foldl (fun ρ j => ρ.set j none) ρa) ρ := by
  induction js with
  | nil => intro ρa h; exact h
  | cons j js ih => intro ρa h; exact ih _ (Lemmas.EnvOK.setNone hnone ρa ρ j h)

end None

/-- A local of which every abstract value is right (an array of reals) may change freely. -/
theorem Lemmas.EnvOK.setFree : {Γ : List Ty} → {τ : Ty} → (x : Var Γ τ) → (ρa : List (Option V)) →
    (ρ : Env R Γ) → EnvOK ok Γ ρa ρ → (y : τ.denote R) → (∀ r, ok τ r y) → EnvOK ok Γ ρa (ρ.set x y)
  | _, _, .here, _, _, h, _, hy => ⟨fun r _ => hy r, h.2⟩
  | _, _, .there x, ρa, ρ, h, y, hy => ⟨h.1, Lemmas.EnvOK.setFree x ρa.tail ρ.2 h.2 y hy⟩

/-- **The indices along the axes of a position**, as private variables: the abstract value `val j` of the axis `j`
describes every index below its extent, and the extents are positive. -/
theorem Lemmas.EnvOK.axisEnvFrom (val : Nat → Option V) (dims : List Nat) (i : Nat)
    (hpos : ∀ j, 0 < dims.getD j 1) (hval : ∀ j (m : Nat), m < dims.getD j 1 → ok .int (val j) (m : Int)) :
    ∀ (n j : Nat), EnvOK ok (counters n) ((List.range' j n).map val) (axisEnvFrom (R := R) dims i n j)
  | 0, _ => trivial
  | n + 1, j => by
    rw [List.range'_succ, List.map_cons]
    exact Lemmas.EnvOK.cons (hval j _ (Nat.mod_lt _ (hpos j)))
      (Lemmas.EnvOK.axisEnvFrom val dims i hpos hval n (j + 1))

/-! ### Parameters -/

variable {mem : V → Int → Prop}

/-- The tail of described values is described by the tail of the abstract values. -/
theorem Lemmas.ParamsOK.tail {σ : Ty} {Γ : List Ty} {o : Option V} {bvs : List (Option V)} {ρ : Env R (σ :: Γ)}
    (h : ParamsOK mem (o :: bvs) ρ) : ParamsOK mem bvs ρ.2 :=
  fun x v hv => h (.there x) v hv

/-- An `int` in front. -/
theorem Lemmas.ParamsOK.cons {Γ : List Ty} {o : Option V} {bvs : List (Option V)} {y : Int} {ρ : Env R Γ}
    (hy : ∀ v, o = some v → mem v y) (h : ParamsOK mem bvs ρ) :
    ParamsOK mem (Γ := .int :: Γ) (o :: bvs) (y, ρ) := by
  intro x v hv
  cases x with
  | here => exact hy v hv
  | there x => exact h x v hv

/-- Two environments one after the other. -/
theorem Lemmas.ParamsOK.append : {Γ Δ : List Ty} → (b1 b2 : List (Option V)) → (ρ1 : Env R Γ) → (ρ2 : Env R Δ) →
    b1.length = Γ.length → ParamsOK mem b1 ρ1 → ParamsOK mem b2 ρ2 → ParamsOK mem (b1 ++ b2) (Env.append ρ1 ρ2)
  | [], _, b1, b2, _, ρ2, hl, _, h2 => by
    have : b1 = [] := List.length_eq_zero_iff.mp hl
    subst this
    exact h2
  | σ :: Γ, _, b1, b2, ρ1, ρ2, hl, h1, h2 => by
    cases b1 with
    | nil => simp at hl
    | cons o b1 =>
      have ht := Lemmas.ParamsOK.append b1 b2 ρ1.2 ρ2 (by simpa using hl) (Lemmas.ParamsOK.tail h1) h2
      intro x v hv
      cases x with
      | here => exact h1 .here v hv
      | there x => exact ht x v hv

end NumLean.KernelLang.AbsEnv
