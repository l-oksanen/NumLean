module

public import NumLean.Kernel.Complex.ExprLemmas
public import NumLean.Kernel.Complex.Lib
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Lib.Update.LayoutLemmas

/-!
# Complex updates in place through layouts: what a work item stores

The proofs of the theorems of `Complex/LibLemmas.lean` about `cupdN op r`, in the namespace `Cx.Internal`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx.Internal

open Cx.Lemmas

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

/-- The signature of the bodies of `cupdN op r`. -/
abbrev sS (r : Nat) : Sig := ssig { params := .vec 2 :: List.replicate (2 * r + 2) .int, bufs := [.real, .vec 2] }

variable (op : Cx.Op) (r : Nat) (a : SmallTensor R h(2)) (f : Nat → Int) (y : BufView R .real)
  (x : BufView R (.vec 2)) (n : Grid)

/-- A work item of `cupdN` has one slot. -/
theorem cupdN_countAt (g : Nat) :
    (cupdN op r).countAt (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n g = 1 := rfl

/-- The destination of a work item of `cupdN`: its position in the layout of `y`. -/
theorem cupdN_destAt (g s : Nat) :
    (cupdN op r).destAt (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n g s = Update.posN f r (r + 1) n g :=
  Expr.Lemmas.eval_layoutPos (S := sS r) (Γ := [])
    (sctx (R := R) (S := (cupdN op r).sig) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n g s 0) () r (2 * r + 2)
    (r + 1) (by omega) Cx.lift f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- **What a work item of `cupdN` stores**: the update of the old entry at its position in the layout of `y`
with the entry of `x` at its position in the layout of `x` (zero for `scal`, which does not read it). -/
theorem cupdN_valAt (g s : Nat) :
    (cupdN op r).valAt (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n g s
      = op.eval a (Cx.readPair y (Update.posN f r (r + 1) n g))
          (if op.usesX then x.read (Update.posN f r 0 n g) else 0) := by
  have hd := cupdN_destAt op r a f y x n g s
  unfold StoreKernel.destAt at hd
  unfold StoreKernel.valAt
  rw [hd]
  simp only [cupdN, Body.eval]
  rw [eval_expr, eval_loadv2]
  congr 1
  cases op.usesX
  · rfl
  · exact congrArg x.read (Expr.Lemmas.eval_layoutPos (S := sS r) (Γ := []) _ () r (2 * r + 2) 0
      (by omega) Cx.lift f fun k hk => Env.Lemmas.get_ints _ k hk f)

/-- **`cupdN` is independent** when different work items have different positions in the layout of `y`. -/
theorem cupdN_independent (m : Nat) (hinj : ∀ i i' : Nat, i < n.n → i' < n.n →
      Update.posN f r (r + 1) n i = Update.posN f r (r + 1) n i' → i = i') :
    (cupdN op r).Independent (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n m := by
  refine StoreKernel.Lemmas.independent_of_injW _ _ _ _ m fun i s i' s' hi hs hi' hs' h => ?_
  rw [cupdN_countAt] at hs hs'
  rw [cupdN_destAt, cupdN_destAt] at h
  exact ⟨hinj i i' hi hi' h, by omega⟩

/-- **`cupdN` may store into the buffer `y` it reads**: a work item loads `y` only at the two scalars of its own
destination. -/
theorem cupdN_inPlace (m : Nat) :
    (cupdN op r).InPlace (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n m 0 := by
  intro i _
  refine ⟨trivial, trivial, fun s _ => ⟨Expr.Lemmas.loads_layoutPos (S := sS r) (Γ := []) _ _ _ r (2 * r + 2)
    (r + 1) (by omega) Cx.lift, ?_⟩⟩
  refine ⟨?_, ⟨trivial, fun k hk => ?_⟩, loads_expr _ _ _ op _ _ _ trivial trivial trivial⟩
  · show (if op.usesX then Expr.load (.there .here) (Expr.layoutPos r (2 * r + 2) 0 (by omega) Cx.lift)
      else Expr.vconst (.litNat 0) : Expr (sS r) [] (.vec 2)).Loads _ _ _
    cases op.usesX
    · trivial
    · exact ⟨Expr.Lemmas.loads_layoutPos (S := sS r) (Γ := []) _ _ _ r (2 * r + 2) 0 (by omega) Cx.lift,
        by simp [Var.idx]⟩
  · intro c hc _ _
    have : c = 0 := by omega
    subst this
    refine List.mem_map.mpr ⟨_, (StoreKernel.Lemmas.mem_slotStores _ _ _ _ i s _).mpr ⟨k.val, k.isLt, rfl⟩, ?_⟩
    simp [Ty.outWidth, StoreKernel.destAt, Expr.eval, vctx, Env.get]

end Cx.Internal

end NumLean.KernelLang
