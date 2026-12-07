/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Expr
public import NumLean.Kernel.Complex.PairLemmas
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.IR.Loads

/-!
# Complex arithmetic as expressions on `real[2]`: what they evaluate to

In the namespace `Expr.Lemmas`, for the expressions of `Complex/Expr.lean`, in every model:

* `eval_cre`, `eval_cim`, `eval_cmk`: the parts and the pair;
* `eval_cadd`, `eval_csub`, `eval_cmul`, `eval_cconj`, `eval_cscale`, `eval_cmuladd`, `eval_cconjIf`: **each
  expression evaluates to the function of `Cx` of the same name on the values of its operands**;
* `loads_cmk`, `loads_cre`, `loads_cim`, and `loads_cadd`, …, `loads_cconjIf`: the loads of each expression are
  the loads of its operands (for `Expr.Loads`, the condition of an update in place).
-/

@[expose] public section

namespace NumLean.KernelLang.Expr.Lemmas

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {Γ : List Ty}
  (c : Ctx R S) (ρ : Env R Γ)

/-- The real part of a pair, as an expression. -/
theorem eval_cre (a : Expr S Γ (.vec 2)) : (cre a).eval c ρ = Cx.re (a.eval c ρ) := by
  show vcomp (a.eval c ρ) 0 = _
  unfold vcomp
  split
  · rfl
  · rename_i h
    exact absurd ⟨Int.le_refl 0, by decide⟩ h

/-- The imaginary part of a pair, as an expression. -/
theorem eval_cim (a : Expr S Γ (.vec 2)) : (cim a).eval c ρ = Cx.im (a.eval c ρ) := by
  show vcomp (a.eval c ρ) 1 = _
  unfold vcomp
  split
  · rfl
  · rename_i h
    exact absurd ⟨by decide, by decide⟩ h

/-- The pair of two reals, as an expression. -/
theorem eval_cmk (e₀ e₁ : Expr S Γ .real) : (cmk e₀ e₁).eval c ρ = Cx.mk (e₀.eval c ρ) (e₁.eval c ρ) := by
  show SmallTensor.ofFlat _ = SmallTensor.ofFlat _
  congr 1
  funext k
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨n + 2, h⟩ => exact absurd (show n + 2 < 2 from h) (by omega)

/-- The complex sum, as an expression. -/
theorem eval_cadd (a b : Expr S Γ (.vec 2)) : (cadd a b).eval c ρ = Cx.add (a.eval c ρ) (b.eval c ρ) := by
  unfold cadd Cx.add
  rw [eval_cmk]
  simp only [Expr.eval, RBin.eval, eval_cre, eval_cim]

/-- The complex difference, as an expression. -/
theorem eval_csub (a b : Expr S Γ (.vec 2)) : (csub a b).eval c ρ = Cx.sub (a.eval c ρ) (b.eval c ρ) := by
  unfold csub Cx.sub
  rw [eval_cmk]
  simp only [Expr.eval, RBin.eval, eval_cre, eval_cim]

/-- **The complex product, as an expression.** -/
theorem eval_cmul (a b : Expr S Γ (.vec 2)) : (cmul a b).eval c ρ = Cx.mul (a.eval c ρ) (b.eval c ρ) := by
  unfold cmul Cx.mul
  rw [eval_cmk]
  simp only [Expr.eval, RBin.eval, eval_cre, eval_cim]

/-- The conjugate, as an expression. -/
theorem eval_cconj (a : Expr S Γ (.vec 2)) : (cconj a).eval c ρ = Cx.conj (a.eval c ρ) := by
  unfold cconj Cx.conj
  rw [eval_cmk]
  simp only [Expr.eval, RUn.eval, eval_cre, eval_cim]

/-- The product of a real and a pair, as an expression. -/
theorem eval_cscale (r : Expr S Γ .real) (a : Expr S Γ (.vec 2)) :
    (cscale r a).eval c ρ = Cx.scale (r.eval c ρ) (a.eval c ρ) := by
  unfold cscale Cx.scale
  rw [eval_cmk]
  simp only [Expr.eval, RBin.eval, eval_cre, eval_cim]

/-- **`acc + a * b`, as an expression.** -/
theorem eval_cmuladd (acc a b : Expr S Γ (.vec 2)) :
    (cmuladd acc a b).eval c ρ = Cx.muladd (acc.eval c ρ) (a.eval c ρ) (b.eval c ρ) := by
  unfold cmuladd Cx.muladd Cx.add Cx.mul
  rw [eval_cmk]
  simp only [Expr.eval, RBin.eval, eval_cre, eval_cim, Cx.Lemmas.re_mk, Cx.Lemmas.im_mk]

/-- The conjugate under a flag, as an expression. -/
theorem eval_cconjIf (f : Bool) (a : Expr S Γ (.vec 2)) : (cconjIf f a).eval c ρ = Cx.conjIf f (a.eval c ρ) := by
  cases f
  · rfl
  · exact eval_cconj c ρ a

/-! ### Loads -/

variable (P : {σ : Ty} → Var S.bufs σ → Int → Prop)

/-- The loads of the real part are the loads of the pair. -/
theorem loads_cre (a : Expr S Γ (.vec 2)) : (cre a).Loads P c ρ ↔ a.Loads P c ρ :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- The loads of the imaginary part are the loads of the pair. -/
theorem loads_cim (a : Expr S Γ (.vec 2)) : (cim a).Loads P c ρ ↔ a.Loads P c ρ :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- The loads of a pair are the loads of its parts. -/
theorem loads_cmk (e₀ e₁ : Expr S Γ .real) : (cmk e₀ e₁).Loads P c ρ ↔ e₀.Loads P c ρ ∧ e₁.Loads P c ρ := by
  constructor
  · intro h
    have h' : ∀ j : Fin 2, (![e₀, e₁] j).Loads P c ρ := h
    exact ⟨h' 0, h' 1⟩
  · rintro ⟨h0, h1⟩ k
    match k with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨n + 2, h⟩ => exact absurd (show n + 2 < 2 from h) (by omega)

/-- The loads of a sum are the loads of its operands. -/
theorem loads_cadd (a b : Expr S Γ (.vec 2)) (ha : a.Loads P c ρ) (hb : b.Loads P c ρ) :
    (cadd a b).Loads P c ρ :=
  (loads_cmk c ρ P _ _).mpr ⟨⟨(loads_cre c ρ P a).mpr ha, (loads_cre c ρ P b).mpr hb⟩,
    ⟨(loads_cim c ρ P a).mpr ha, (loads_cim c ρ P b).mpr hb⟩⟩

/-- The loads of a product are the loads of its operands. -/
theorem loads_cmul (a b : Expr S Γ (.vec 2)) (ha : a.Loads P c ρ) (hb : b.Loads P c ρ) :
    (cmul a b).Loads P c ρ :=
  (loads_cmk c ρ P _ _).mpr
    ⟨⟨⟨(loads_cre c ρ P a).mpr ha, (loads_cre c ρ P b).mpr hb⟩,
        ⟨(loads_cim c ρ P a).mpr ha, (loads_cim c ρ P b).mpr hb⟩⟩,
      ⟨⟨(loads_cre c ρ P a).mpr ha, (loads_cim c ρ P b).mpr hb⟩,
        ⟨(loads_cim c ρ P a).mpr ha, (loads_cre c ρ P b).mpr hb⟩⟩⟩

/-- The loads of a conjugate are the loads of its operand. -/
theorem loads_cconj (a : Expr S Γ (.vec 2)) (ha : a.Loads P c ρ) : (cconj a).Loads P c ρ :=
  (loads_cmk c ρ P _ _).mpr ⟨(loads_cre c ρ P a).mpr ha, (loads_cim c ρ P a).mpr ha⟩

/-- The loads of a conjugate under a flag are the loads of its operand. -/
theorem loads_cconjIf (f : Bool) (a : Expr S Γ (.vec 2)) (ha : a.Loads P c ρ) : (cconjIf f a).Loads P c ρ := by
  cases f
  · exact ha
  · exact loads_cconj c ρ P a ha

/-- The loads of `acc + a * b` are the loads of its operands. -/
theorem loads_cmuladd (acc a b : Expr S Γ (.vec 2)) (h : acc.Loads P c ρ) (ha : a.Loads P c ρ)
    (hb : b.Loads P c ρ) : (cmuladd acc a b).Loads P c ρ :=
  (loads_cmk c ρ P _ _).mpr
    ⟨⟨(loads_cre c ρ P acc).mpr h, ⟨(loads_cre c ρ P a).mpr ha, (loads_cre c ρ P b).mpr hb⟩,
        ⟨(loads_cim c ρ P a).mpr ha, (loads_cim c ρ P b).mpr hb⟩⟩,
      ⟨(loads_cim c ρ P acc).mpr h, ⟨(loads_cre c ρ P a).mpr ha, (loads_cim c ρ P b).mpr hb⟩,
        ⟨(loads_cim c ρ P a).mpr ha, (loads_cre c ρ P b).mpr hb⟩⟩⟩

end NumLean.KernelLang.Expr.Lemmas
