module

public import NumLean.Kernel.Complex.ExprLemmas
public import NumLean.Kernel.Complex.Lib
public import NumLean.Kernel.Complex.VUpdateLemmas
public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.Internal.AxesLoads
public import NumLean.Kernel.Lib.Update.LayoutLemmas

/-!
# Complex updates in place through layouts: what a work item stores

The proofs of the theorems of `Complex/LibLemmas.lean` about `cupdN op r`, in the namespace `Cx.Lemmas`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The expression of an update evaluates to the update of the values. -/
theorem eval_expr {S : Sig} {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (op : Cx.Op) (a y x : Expr S Γ (.vec 2)) :
    (op.expr a y x).eval c ρ = op.eval (a.eval c ρ) (y.eval c ρ) (x.eval c ρ) := by
  cases op
  · exact Expr.Lemmas.eval_cmuladd c ρ y a x
  · exact Expr.Lemmas.eval_cmul c ρ y x
  · exact Expr.Lemmas.eval_cmul c ρ a y
  · rfl
  · exact Expr.Lemmas.eval_cadd c ρ y x
  · exact Expr.Lemmas.eval_cmuladd c ρ x a y

/-- The loads of the expression of an update are the loads of its operands. -/
theorem loads_expr {S : Sig} {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ)
    (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (op : Cx.Op) (a y x : Expr S Γ (.vec 2))
    (ha : a.Loads P c ρ) (hy : y.Loads P c ρ) (hx : x.Loads P c ρ) : (op.expr a y x).Loads P c ρ := by
  cases op
  · exact Expr.Lemmas.loads_cmuladd c ρ P y a x hy ha hx
  · exact Expr.Lemmas.loads_cmul c ρ P y x hy hx
  · exact Expr.Lemmas.loads_cmul c ρ P a y ha hy
  · exact hx
  · exact Expr.Lemmas.loads_cadd c ρ P y x hy hx
  · exact Expr.Lemmas.loads_cmuladd c ρ P x a y hx ha hy

/-- **A vector load of two scalars is the complex entry**: the pair at the element position. -/
theorem eval_loadv2 {S : Sig} {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (b : Var S.bufs .real)
    (i : Expr S Γ .int) : (Expr.loadv b 2 i).eval c ρ = Cx.readPair (c.bufs.get b) (i.eval c ρ) := by
  simp only [Expr.eval]
  unfold Cx.readPair Cx.mk
  congr 1
  funext k
  match k with
  | ⟨0, _⟩ =>
    show BufView.read (R := R) (c.bufs.get b) _ = BufView.read (c.bufs.get b) _
    congr 1
    simp
  | ⟨1, _⟩ => rfl
  | ⟨m + 2, h⟩ => exact absurd (show m + 2 < 2 from h) (by omega)

/-- The signature of the step of `cupdN op r`. -/
abbrev wS (r : Nat) : Sig := VUpdate.wsig h(2) (.vec 2 :: List.replicate (2 * r + 2) .int) [.real, .vec 2]

variable (op : Cx.Op) (r : Nat) (a : SmallTensor R h(2)) (f : Nat → Int) (y : BufView R .real)
  (x : BufView R (.vec 2)) (n : Grid)

/-- The destination of a work item of `cupdN`: its position in the layout of `y`. -/
theorem cupdN_destAt (g : Nat) :
    (cupdN op r).destAt (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n.dims g = Update.posN f r (r + 1) n g :=
  Expr.Lemmas.eval_layoutPos (S := wS r) (Γ := [])
    ((cupdN op r).ctx (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n.dims g) () r (2 * r + 2) (r + 1)
    (by omega) Cx.lift f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- The operand of a work item of `cupdN`: the entry of `x` at its position in the layout of `x` (zero for
`scal`, which does not read it). -/
theorem cupdN_xAt (g : Nat) :
    (cupdN op r).xAt (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n.dims g
      = if op.usesX then x.read (Update.posN f r 0 n g) else 0 := by
  unfold VUpdate.xAt
  show (if op.usesX then Expr.load (.there .here) (Expr.layoutPos r (2 * r + 2) 0 (by omega) Cx.lift)
    else Expr.vconst (.litNat 0) : Expr (VUpdate.wsig h(2) _ _) [.int] (.vec 2)).eval _ _ = _
  cases op.usesX
  · rfl
  · exact congrArg x.read (Expr.Lemmas.eval_layoutPos (S := wS r) (Γ := [.int])
      ((cupdN op r).ctx (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n.dims g) _ r (2 * r + 2) 0
      (by omega) Cx.lift f fun k hk => Env.Lemmas.get_ints _ k hk f)

/-- The old entry that a work item of `cupdN` reads: the pair at its position in the layout of `y`. -/
theorem cupdN_yAt (g : Nat) :
    (cupdN op r).yAt (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n.dims g
      = Cx.readPair y (Update.posN f r (r + 1) n g) := by
  unfold VUpdate.yAt
  rw [cupdN_destAt]
  exact eval_loadv2 (R := R) (S := wS r) (Γ := [.vec 2, .int]) _ _ .here (.var (.there .here))

/-- **What a work item of `cupdN` stores**: the update of the old entry at its position in the layout of `y`
with the entry of `x` at its position in the layout of `x`. -/
theorem cupdN_valAt (g : Nat) :
    (cupdN op r).valAt (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n.dims g
      = op.eval a (Cx.readPair y (Update.posN f r (r + 1) n g))
          (if op.usesX then x.read (Update.posN f r 0 n g) else 0) := by
  unfold VUpdate.valAt
  rw [cupdN_yAt, cupdN_xAt, cupdN_destAt]
  exact eval_expr _ _ op _ _ _

/-- **`cupdN` is independent** when different work items have different positions in the layout of `y`. -/
theorem cupdN_independent (m : Nat) (hinj : ∀ i i' : Nat, i < n.n → i' < n.n →
      Update.posN f r (r + 1) n i = Update.posN f r (r + 1) n i' → i = i') :
    (cupdN op r).toKernel.Independent (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n.dims m := by
  refine VUpdate.Lemmas.independent_toKernel _ _ _ _ m fun g g' hg hg' h => ?_
  rw [cupdN_destAt, cupdN_destAt] at h
  exact hinj g g' (n.n_eq ▸ hg) (n.n_eq ▸ hg') h

/-- **`cupdN` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem cupdN_inPlace (m : Nat) :
    (cupdN op r).toKernel.InPlace (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n.dims 0 m := by
  refine VUpdate.Lemmas.inPlace_toKernel _ _ _ _ 0 m (fun g _ => ?_) (fun g _ => ?_) (fun g _ => ?_) (fun g _ => ?_)
  · exact Expr.Lemmas.loads_layoutPos (S := wS r) (Γ := []) _ _ _ r (2 * r + 2) (r + 1) (by omega) Cx.lift
  · show (if op.usesX then Expr.load (.there .here) (Expr.layoutPos r (2 * r + 2) 0 (by omega) Cx.lift)
      else Expr.vconst (.litNat 0) : Expr (VUpdate.wsig h(2) _ _) [.int] (.vec 2)).Loads _ _ _
    cases op.usesX
    · trivial
    · exact ⟨Expr.Lemmas.loads_layoutPos (S := wS r) (Γ := [.int]) _ _ _ r (2 * r + 2) 0 (by omega) Cx.lift,
        by simp [Var.idx]⟩
  · exact ⟨trivial, fun k _ => ⟨k, rfl⟩⟩
  · exact loads_expr _ _ _ op _ _ _ trivial trivial trivial

end Cx.Lemmas

end NumLean.KernelLang
