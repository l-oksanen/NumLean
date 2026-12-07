/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

/-! ### `cgerS` -/

section Ger

variable (alpha : SmallTensor R h(2)) (xo xs yo ys ao ar ac : Int) (A : BufView R .real) (x y : BufView R (.vec 2))
  (I J : Nat)

/-- A work item of `cgerS` has one slot. -/
theorem cgerS_countAt (g : Nat) :
    cgerS.countAt (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) g = 1 := rfl

/-- The row and the column of the work item `g` of a launch over `I x J`: `g / J` and `g % J`. -/
theorem axisIndex_two (g : Nat) :
    axisIndex [I, J] g 2 0 = g / J ∧ axisIndex [I, J] g 2 1 = g % J := by
  simp [axisIndex, axisStride]

/-- The destination of the work item `g = i J + j` of `cgerS`: `ao + i ar + j ac`. -/
theorem cgerS_destAt (g s : Nat) :
    cgerS.destAt (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) g s = ao + ((g / J : Nat) : Int) * ar + ((g % J : Nat) : Int) * ac := by
  simp only [cgerS, StoreKernel.destAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval, Grid.ofDims,
    (axisIndex_two I J g).1, (axisIndex_two I J g).2]

/-- **What a work item of `cgerS` stores**: the old entry at its destination plus `(alpha * x[row]) * y[column]`,
the arithmetic on pairs. -/
theorem cgerS_valAt (g s : Nat) :
    cgerS.valAt (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) g s
      = Cx.add (Cx.readPair A (ao + ((g / J : Nat) : Int) * ar + ((g % J : Nat) : Int) * ac))
          (Cx.mul (Cx.mul alpha (x.read (xo + ((g / J : Nat) : Int) * xs))) (y.read (yo + ((g % J : Nat) : Int) * ys))) := by
  have hd := cgerS_destAt alpha xo xs yo ys ao ar ac A x y I J g s
  unfold StoreKernel.destAt at hd
  unfold StoreKernel.valAt
  rw [hd]
  simp only [cgerS, Body.eval]
  rw [Expr.Lemmas.eval_cadd, Expr.Lemmas.eval_cmul, Expr.Lemmas.eval_cmul, eval_loadv2]
  simp only [Expr.eval, Env.get, IBin.eval, vctx, Env.pre, Bufs.get, Grid.ofDims,
    (axisIndex_two I J g).1, (axisIndex_two I J g).2]

/-- **`cgerS` is independent** when different work items of `I x J` have different destinations. -/
theorem cgerS_independent (m : Nat) (hinj : ∀ g g' : Nat, g < I * J → g' < I * J →
      ao + ((g / J : Nat) : Int) * ar + ((g % J : Nat) : Int) * ac
        = ao + ((g' / J : Nat) : Int) * ar + ((g' % J : Nat) : Int) * ac → g = g') :
    cgerS.Independent (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) m := by
  refine StoreKernel.Lemmas.independent_of_injW _ _ _ _ m fun i s i' s' hi hs hi' hs' h => ?_
  rw [cgerS_countAt] at hs hs'
  rw [cgerS_destAt, cgerS_destAt] at h
  have hn : (Grid.ofDims [I, J]).n = I * J := by simp [Grid.ofDims, axesSize]
  rw [hn] at hi hi'
  exact ⟨hinj i i' hi hi' h, by omega⟩

/-- **`cgerS` may store into the buffer `A` it reads**: a work item loads `A` only at the two scalars of its own
destination. -/
theorem cgerS_inPlace (m : Nat) :
    cgerS.InPlace (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) m 0 := by
  intro i _
  refine ⟨trivial, trivial, fun s _ => ⟨⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩, ?_⟩⟩
  refine ⟨⟨trivial, fun k hk => ?_⟩, ⟨⟨trivial, trivial, trivial⟩, by simp [Var.idx]⟩,
    ⟨⟨trivial, trivial, trivial⟩, by simp [Var.idx]⟩, ?_, ?_⟩
  · intro c hc _ _
    have : c = 0 := by omega
    subst this
    refine List.mem_map.mpr ⟨_, (StoreKernel.Lemmas.mem_slotStores _ _ _ _ i s _).mpr ⟨k.val, k.isLt, rfl⟩, ?_⟩
    simp [Ty.outWidth, StoreKernel.destAt, Expr.eval, vctx, Env.get]
  · exact Expr.Lemmas.loads_cmul _ _ _ _ _ trivial trivial
  · exact Expr.Lemmas.loads_cadd _ _ _ _ _ trivial (Expr.Lemmas.loads_cmul _ _ _ _ _ trivial trivial)

end Ger

end Cx.Internal

end NumLean.KernelLang
