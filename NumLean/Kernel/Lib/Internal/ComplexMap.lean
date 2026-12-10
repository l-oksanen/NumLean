/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.ComplexMap
public import NumLean.Kernel.Complex.ExprLemmas
public import NumLean.Kernel.Complex.PairLemmas
public import NumLean.Kernel.Complex.Internal.Lib
public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.Lib.Internal.Map
public import NumLean.Kernel.Lib.Internal.MapLayout
public import NumLean.Kernel.Lib.Update.Layout
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Interface.MapExpr.ComplexLemmas

/-!
# The kernel of a complex element-wise map: the proofs

The theorems about `Lib/ComplexMap.lean`, listed in `Lib/ComplexMapLemmas.lean`:

* `ComplexMapExpr.Internal.evalP_toPair`, `RealMapExpr.Internal.evalP_toPair`: **the tree on pairs is the tree**,
  for a complex scalar that computes on pairs (`ComplexPairMapArith`);
* `ComplexMapExpr.Internal.nlits_eq`, `RealMapExpr.Internal.nlits_eq`: the number of the literals is the length of
  their list;
* `ComplexMapExpr.Internal.eval_body`, `RealMapExpr.Internal.eval_body`: **the body of a tree computes the tree on
  pairs**, in every model, when its leaves evaluate to the inputs, the parameters and the literals: the continuation
  receives a local that holds the value and a renaming that keeps the locals it started from;
* `ComplexMapExpr.Internal.loads_body`, `RealMapExpr.Internal.loads_body`: the body loads only where its leaves do;
* the kernels: `cmapN_countAt`, `cmapN_destAt`, `cmapN_valAt`, `cmapN_independent`, `cmapN_inPlace`;
  `rgmapN_countAt`, `rgmapN_destAt`, `rgmapN_valAt`, `rgmapN_independent`.
-/

@[expose] public section

namespace NumLean

open NumLean.KernelLang NumLean.KernelLang.CMap NumLean.Tensor

/-! ### The tree on pairs -/

section Pair

variable {R K : Type} [ROps R] [RCOps R K] [ComplexPairMapArith R K] {Rt : {r : Rank} → Shape r → Type}
  [SmallTensorOps R Rt] {nvar nrparam ncparam : Nat}

mutual

/-- **The complex tree on the pairs of the inputs and the parameters is the pair of the tree.** -/
theorem ComplexMapExpr.Internal.evalP_toPair (vars : Fin nvar → K) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) :
    (k : ComplexMapExpr R K nvar nrparam ncparam) →
      k.evalP (fun i => Cx.toPair (vars i)) rparams (fun i => Cx.toPair (cparams i))
        = Cx.toPair (k.eval vars rparams cparams)
  | .var _ => rfl
  | .param _ => rfl
  | .lit _ => rfl
  | .add a b => by
    show Cx.add _ _ = Cx.toPair (_ + _)
    rw [ComplexMapExpr.Internal.evalP_toPair vars rparams cparams a, ComplexMapExpr.Internal.evalP_toPair vars rparams cparams b, Cx.Lemmas.toPair_add]
  | .sub a b => by
    show Cx.sub _ _ = Cx.toPair (_ - _)
    rw [ComplexMapExpr.Internal.evalP_toPair vars rparams cparams a, ComplexMapExpr.Internal.evalP_toPair vars rparams cparams b, Cx.Lemmas.toPair_sub]
  | .mul a b => by
    show Cx.mul _ _ = Cx.toPair (_ * _)
    rw [ComplexMapExpr.Internal.evalP_toPair vars rparams cparams a, ComplexMapExpr.Internal.evalP_toPair vars rparams cparams b, Cx.Lemmas.toPair_mul]
  | .div a b => by
    show CMap.div _ _ = Cx.toPair (_ / _)
    rw [ComplexMapExpr.Internal.evalP_toPair vars rparams cparams a, ComplexMapExpr.Internal.evalP_toPair vars rparams cparams b]
    refine Cx.Lemmas.ext ?_ ?_
    · rw [Cx.Lemmas.re_toPair, ComplexPairMapArith.re_div]
      simp only [CMap.div, CMap.inv, CMap.nsq, Cx.mul, Cx.Lemmas.re_mk, Cx.Lemmas.im_mk, Cx.Lemmas.re_toPair,
        Cx.Lemmas.im_toPair]
    · rw [Cx.Lemmas.im_toPair, ComplexPairMapArith.im_div]
      simp only [CMap.div, CMap.inv, CMap.nsq, Cx.mul, Cx.Lemmas.re_mk, Cx.Lemmas.im_mk, Cx.Lemmas.re_toPair,
        Cx.Lemmas.im_toPair]
  | .neg a => by
    show CMap.neg _ = Cx.toPair (-_)
    rw [ComplexMapExpr.Internal.evalP_toPair vars rparams cparams a]
    refine Cx.Lemmas.ext ?_ ?_
    · rw [Cx.Lemmas.re_toPair, ComplexPairMapArith.re_neg]
      simp only [CMap.neg, Cx.Lemmas.re_mk, Cx.Lemmas.re_toPair]
    · rw [Cx.Lemmas.im_toPair, ComplexPairMapArith.im_neg]
      simp only [CMap.neg, Cx.Lemmas.im_mk, Cx.Lemmas.im_toPair]
  | .conj a => by
    show Cx.conj _ = Cx.toPair (star _)
    rw [ComplexMapExpr.Internal.evalP_toPair vars rparams cparams a, Cx.Lemmas.toPair_star]
  | .make a b => by
    show Cx.mk _ _ = Cx.toPair (RCOps.make _ _)
    rw [RealMapExpr.Internal.evalP_toPair vars rparams cparams a,
      RealMapExpr.Internal.evalP_toPair vars rparams cparams b]
    refine Cx.Lemmas.ext ?_ ?_
    · rw [Cx.Lemmas.re_mk, Cx.Lemmas.re_toPair, RCOps.re_make]
    · rw [Cx.Lemmas.im_mk, Cx.Lemmas.im_toPair, ComplexPairOps.im_make]

/-- **The real tree on the pairs of the inputs and the parameters is the tree.** -/
theorem RealMapExpr.Internal.evalP_toPair (vars : Fin nvar → K) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) :
    (k : RealMapExpr R K nvar nrparam ncparam) →
      k.evalP (fun i => Cx.toPair (vars i)) rparams (fun i => Cx.toPair (cparams i)) = k.eval vars rparams cparams
  | .param _ => rfl
  | .lit _ => rfl
  | .add a b => by
    show _ + _ = _ + _
    rw [RealMapExpr.Internal.evalP_toPair vars rparams cparams a, RealMapExpr.Internal.evalP_toPair vars rparams cparams b]
  | .sub a b => by
    show _ - _ = _ - _
    rw [RealMapExpr.Internal.evalP_toPair vars rparams cparams a, RealMapExpr.Internal.evalP_toPair vars rparams cparams b]
  | .mul a b => by
    show _ * _ = _ * _
    rw [RealMapExpr.Internal.evalP_toPair vars rparams cparams a, RealMapExpr.Internal.evalP_toPair vars rparams cparams b]
  | .div a b => by
    show _ / _ = _ / _
    rw [RealMapExpr.Internal.evalP_toPair vars rparams cparams a, RealMapExpr.Internal.evalP_toPair vars rparams cparams b]
  | .neg a => by
    show -_ = -_
    rw [RealMapExpr.Internal.evalP_toPair vars rparams cparams a]
  | .abs a => by
    show ROps.abs _ = ROps.abs _
    rw [RealMapExpr.Internal.evalP_toPair vars rparams cparams a]
  | .sqrt a => by
    show ROps.sqrt _ = ROps.sqrt _
    rw [RealMapExpr.Internal.evalP_toPair vars rparams cparams a]
  | .exp a => by
    show ROps.exp _ = ROps.exp _
    rw [RealMapExpr.Internal.evalP_toPair vars rparams cparams a]
  | .log a => by
    show ROps.log _ = ROps.log _
    rw [RealMapExpr.Internal.evalP_toPair vars rparams cparams a]
  | .sin a => by
    show ROps.sin _ = ROps.sin _
    rw [RealMapExpr.Internal.evalP_toPair vars rparams cparams a]
  | .cos a => by
    show ROps.cos _ = ROps.cos _
    rw [RealMapExpr.Internal.evalP_toPair vars rparams cparams a]
  | .npow n a => by
    show _ ^ n = _ ^ n
    rw [RealMapExpr.Internal.evalP_toPair vars rparams cparams a]
  | .min a b => by
    show ROps.min _ _ = ROps.min _ _
    rw [RealMapExpr.Internal.evalP_toPair vars rparams cparams a, RealMapExpr.Internal.evalP_toPair vars rparams cparams b]
  | .max a b => by
    show ROps.max _ _ = ROps.max _ _
    rw [RealMapExpr.Internal.evalP_toPair vars rparams cparams a, RealMapExpr.Internal.evalP_toPair vars rparams cparams b]
  | .re a => by
    show Cx.re _ = RCOps.re _
    rw [ComplexMapExpr.Internal.evalP_toPair vars rparams cparams a, Cx.Lemmas.re_toPair]
  | .im a => by
    show Cx.im _ = RCOps.im _
    rw [ComplexMapExpr.Internal.evalP_toPair vars rparams cparams a, Cx.Lemmas.im_toPair]
  | .cabs a => by
    show CMap.abs _ _ = RCOps.cabs _
    rw [ComplexMapExpr.Internal.evalP_toPair vars rparams cparams a, Cx.Lemmas.re_toPair, Cx.Lemmas.im_toPair,
      ComplexPairMapArith.cabs_eq]

end

end Pair

/-! ### The literals -/

section Lits

variable {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}

mutual

/-- The number of the literals of a complex tree is the length of their list. -/
theorem ComplexMapExpr.Internal.nlits_eq : (k : ComplexMapExpr R K nvar nrparam ncparam) → k.nlits = k.lits.length
  | .var _ | .param _ | .lit _ => rfl
  | .add a b | .sub a b | .mul a b | .div a b => by
    simp only [ComplexMapExpr.nlits, ComplexMapExpr.lits, List.length_append, ComplexMapExpr.Internal.nlits_eq a, ComplexMapExpr.Internal.nlits_eq b]
  | .neg a | .conj a => by simp only [ComplexMapExpr.nlits, ComplexMapExpr.lits, ComplexMapExpr.Internal.nlits_eq a]
  | .make a b => by
    simp only [ComplexMapExpr.nlits, ComplexMapExpr.lits, List.length_append, RealMapExpr.Internal.nlits_eq a,
      RealMapExpr.Internal.nlits_eq b]

/-- The number of the literals of a real tree is the length of their list. -/
theorem RealMapExpr.Internal.nlits_eq : (k : RealMapExpr R K nvar nrparam ncparam) → k.nlits = k.lits.length
  | .param _ | .lit _ => rfl
  | .add a b | .sub a b | .mul a b | .div a b | .min a b | .max a b => by
    simp only [RealMapExpr.nlits, RealMapExpr.lits, List.length_append, RealMapExpr.Internal.nlits_eq a, RealMapExpr.Internal.nlits_eq b]
  | .neg a | .abs a | .sqrt a | .exp a | .log a | .sin a | .cos a | .npow _ a => by
    simp only [RealMapExpr.nlits, RealMapExpr.lits, RealMapExpr.Internal.nlits_eq a]
  | .re a | .im a | .cabs a => by
    simp only [RealMapExpr.nlits, RealMapExpr.lits, ComplexMapExpr.Internal.nlits_eq a]

end

end Lits


/-! ### The body of a tree: what it computes -/

namespace KernelLang.CMap

section Body

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **A body in continuation-passing style computes `val`**: run from any locals, it passes its continuation a
local that holds `val` and a renaming that keeps the locals it started from, and returns what the continuation
returns. -/
def Computes (c : Ctx R S) {σ : Ty}
    (B : {Γ : List Ty} → {τ : Ty} → ((Δ : List Ty) → Ren Γ Δ → Var Δ σ → Body S Δ τ) → Body S Γ τ)
    (val : σ.denote R) : Prop :=
  ∀ {Γ : List Ty} {τ : Ty} (ρ : Env R Γ) (ret : (Δ : List Ty) → Ren Γ Δ → Var Δ σ → Body S Δ τ) (X : τ.denote R),
    (∀ (Δ : List Ty) (r : Ren Γ Δ) (v : Var Δ σ) (ρ' : Env R Δ), ρ'.get v = val →
      (∀ (σ' : Ty) (x : Var Γ σ'), ρ'.get (r x) = ρ.get x) → (ret Δ r v).eval c ρ' = X) →
    (B ret).eval c ρ = X

/-- A leaf bound to a local computes its value. -/
theorem Computes.leaf (c : Ctx R S) {σ : Ty} (e : {Γ : List Ty} → Expr S Γ σ) (val : σ.denote R)
    (he : ∀ {Γ : List Ty} (ρ : Env R Γ), (e (Γ := Γ)).eval c ρ = val) :
    Computes c (fun ret => .letMut e (ret _ Ren.wk .here)) val := by
  intro Γ τ ρ ret X h
  exact h _ _ _ _ (he ρ) fun _ _ => rfl

/-- A unary operation on the local of a body computes the operation of its value. -/
theorem Computes.un (c : Ctx R S) {σ₁ σ : Ty}
    {A : {Γ : List Ty} → {τ : Ty} → ((Δ : List Ty) → Ren Γ Δ → Var Δ σ₁ → Body S Δ τ) → Body S Γ τ}
    {va : σ₁.denote R} (ha : Computes c A va) (E : {Δ : List Ty} → Var Δ σ₁ → Expr S Δ σ) (g : σ₁.denote R → σ.denote R)
    (hE : ∀ {Δ : List Ty} (ρ : Env R Δ) (x : Var Δ σ₁), (E x).eval c ρ = g (ρ.get x)) :
    Computes c (fun ret => A fun _ r₁ x => .letMut (E x) (ret _ r₁.there .here)) (g va) := by
  intro Γ τ ρ ret X h
  refine ha ρ _ X fun Δ₁ r₁ x ρ₁ hx hr₁ => ?_
  refine h _ _ _ _ ?_ fun σ' y => ?_
  · show (E x).eval c ρ₁ = _
    rw [hE, hx]
  · exact hr₁ σ' y

/-- A binary operation on the locals of two bodies computes the operation of their values. -/
theorem Computes.bin (c : Ctx R S) {σ₁ σ₂ σ : Ty}
    {A : {Γ : List Ty} → {τ : Ty} → ((Δ : List Ty) → Ren Γ Δ → Var Δ σ₁ → Body S Δ τ) → Body S Γ τ}
    {B : {Γ : List Ty} → {τ : Ty} → ((Δ : List Ty) → Ren Γ Δ → Var Δ σ₂ → Body S Δ τ) → Body S Γ τ}
    {va : σ₁.denote R} {vb : σ₂.denote R} (ha : Computes c A va) (hb : Computes c B vb)
    (E : {Δ : List Ty} → Var Δ σ₁ → Var Δ σ₂ → Expr S Δ σ) (g : σ₁.denote R → σ₂.denote R → σ.denote R)
    (hE : ∀ {Δ : List Ty} (ρ : Env R Δ) (x : Var Δ σ₁) (y : Var Δ σ₂), (E x y).eval c ρ = g (ρ.get x) (ρ.get y)) :
    Computes c (fun ret => A fun _ r₁ x => B fun _ r₂ y => .letMut (E (r₂ x) y) (ret _ ((r₁.comp r₂).there) .here))
      (g va vb) := by
  intro Γ τ ρ ret X h
  refine ha ρ _ X fun Δ₁ r₁ x ρ₁ hx hr₁ => ?_
  refine hb ρ₁ _ X fun Δ₂ r₂ y ρ₂ hy hr₂ => ?_
  refine h _ _ _ _ ?_ fun σ' z => ?_
  · show (E (r₂ x) y).eval c ρ₂ = _
    rw [hE, hy, hr₂, hx]
  · show ρ₂.get (r₂ (r₁ z)) = _
    rw [hr₂, hr₁]

/-- **A body that loads only where `P` holds**, from any locals, when its continuation does. -/
def LoadsOnly (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) {σ : Ty}
    (B : {Γ : List Ty} → {τ : Ty} → ((Δ : List Ty) → Ren Γ Δ → Var Δ σ → Body S Δ τ) → Body S Γ τ) : Prop :=
  ∀ {Γ : List Ty} {τ : Ty} (ρ : Env R Γ) (ret : (Δ : List Ty) → Ren Γ Δ → Var Δ σ → Body S Δ τ),
    (∀ (Δ : List Ty) (r : Ren Γ Δ) (v : Var Δ σ) (ρ' : Env R Δ), (ret Δ r v).Loads P c ρ') → (B ret).Loads P c ρ

/-- A leaf that loads only where `P` holds. -/
theorem LoadsOnly.leaf (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) {σ : Ty}
    (e : {Γ : List Ty} → Expr S Γ σ) (he : ∀ {Γ : List Ty} (ρ : Env R Γ), (e (Γ := Γ)).Loads P c ρ) :
    LoadsOnly P c (fun ret => .letMut e (ret _ Ren.wk .here)) :=
  fun ρ _ h => ⟨he ρ, h _ _ _ _⟩

/-- A unary operation on the local of a body. -/
theorem LoadsOnly.un (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) {σ₁ σ : Ty}
    {A : {Γ : List Ty} → {τ : Ty} → ((Δ : List Ty) → Ren Γ Δ → Var Δ σ₁ → Body S Δ τ) → Body S Γ τ}
    (ha : LoadsOnly P c A) (E : {Δ : List Ty} → Var Δ σ₁ → Expr S Δ σ)
    (hE : ∀ {Δ : List Ty} (ρ : Env R Δ) (x : Var Δ σ₁), (E x).Loads P c ρ) :
    LoadsOnly P c (fun ret => A fun _ r₁ x => .letMut (E x) (ret _ r₁.there .here)) :=
  fun ρ _ h => ha ρ _ fun _ _ x ρ₁ => ⟨hE ρ₁ x, h _ _ _ _⟩

/-- A binary operation on the locals of two bodies. -/
theorem LoadsOnly.bin (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) {σ₁ σ₂ σ : Ty}
    {A : {Γ : List Ty} → {τ : Ty} → ((Δ : List Ty) → Ren Γ Δ → Var Δ σ₁ → Body S Δ τ) → Body S Γ τ}
    {B : {Γ : List Ty} → {τ : Ty} → ((Δ : List Ty) → Ren Γ Δ → Var Δ σ₂ → Body S Δ τ) → Body S Γ τ}
    (ha : LoadsOnly P c A) (hb : LoadsOnly P c B) (E : {Δ : List Ty} → Var Δ σ₁ → Var Δ σ₂ → Expr S Δ σ)
    (hE : ∀ {Δ : List Ty} (ρ : Env R Δ) (x : Var Δ σ₁) (y : Var Δ σ₂), (E x y).Loads P c ρ) :
    LoadsOnly P c (fun ret => A fun _ r₁ x => B fun _ r₂ y => .letMut (E (r₂ x) y) (ret _ ((r₁.comp r₂).there) .here)) :=
  fun ρ _ h => ha ρ _ fun _ _ x ρ₁ => hb ρ₁ _ fun _ r₂ y ρ₂ => ⟨hE ρ₂ (r₂ x) y, h _ _ _ _⟩

/-! The expressions of the operations -/

variable (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ)

theorem eval_eNeg (p : Var Γ (.vec 2)) : (eNeg (.var p)).eval c ρ = CMap.neg (ρ.get p) := by
  unfold eNeg CMap.neg
  rw [Expr.Lemmas.eval_cmk]
  simp only [Expr.eval, RUn.eval, Expr.Lemmas.eval_cre, Expr.Lemmas.eval_cim]

theorem eval_eInv (p : Var Γ (.vec 2)) : (eInv (.var p)).eval c ρ = CMap.inv (ρ.get p) := by
  unfold eInv CMap.inv CMap.nsq
  rw [Expr.Lemmas.eval_cmk]
  simp only [Expr.eval, RUn.eval, RBin.eval, Expr.Lemmas.eval_cre, Expr.Lemmas.eval_cim]

theorem eval_eAbsAB (x y : Expr S Γ .real) :
    (eAbsAB x y).eval c ρ = CMap.absAB (x.eval c ρ) (y.eval c ρ) := by
  unfold eAbsAB eHfin eHmax eHmin eIsNaN eIsInf CMap.absAB CMap.hfin CMap.hmax CMap.hmin
  simp only [Expr.eval, Prim.Lemmas.eval_call, EArgs.eval, isNaNPrim, isInfPrim, RBin.eval, RUn.eval,
    Cmp.evalReal, litNatVal]
  simp only [Bool.cond_decide]
  simp only [Bool.cond_eq_ite]

theorem loads_eNeg (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (p : Var Γ (.vec 2)) :
    (eNeg (.var p)).Loads P c ρ := by
  unfold eNeg
  exact (Expr.Lemmas.loads_cmk c ρ P _ _).mpr ⟨(Expr.Lemmas.loads_cre c ρ P _).mpr trivial,
    (Expr.Lemmas.loads_cim c ρ P _).mpr trivial⟩

theorem loads_eInv (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (p : Var Γ (.vec 2)) :
    (eInv (.var p)).Loads P c ρ := by
  unfold eInv
  refine (Expr.Lemmas.loads_cmk c ρ P _ _).mpr ⟨?_, ?_⟩ <;>
    simp only [Expr.Loads, Expr.Lemmas.loads_cre, Expr.Lemmas.loads_cim, and_self]

theorem loads_eAbsAB (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (a b : Var Γ .real) :
    (eAbsAB (.var a) (.var b)).Loads P c ρ := by
  unfold eAbsAB eHfin eHmax eHmin eIsNaN eIsInf Prim.call
  simp only [Expr.Loads, and_self, and_true, true_and]
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> match j with | ⟨0, _⟩ => trivial

end Body

end KernelLang.CMap


/-! ### The body of a tree computes the tree on pairs -/

namespace KernelLang.CMap

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **What the leaves of a body evaluate to**, in any locals: the input `i` to `V i`, the real parameter `j` to
`rp j`, the parameters `nrparam + 2 i`, `nrparam + 2 i + 1` to the parts of the complex parameter `cp i`. -/
structure LeavesEval (c : Ctx R S) {nvar nrparam ncparam : Nat} (L : Leaves S nvar) (V : Fin nvar → SmallTensor R h(2))
    (rp : Fin nrparam → R) (cp : Fin ncparam → SmallTensor R h(2)) : Prop where
  input : ∀ (i : Fin nvar) {Γ : List Ty} (ρ : Env R Γ), (L.input i (Γ := Γ)).eval c ρ = V i
  rpar : ∀ (i : Fin nrparam) {Γ : List Ty} (ρ : Env R Γ), (L.par i.val (Γ := Γ)).eval c ρ = rp i
  cre : ∀ (i : Fin ncparam) {Γ : List Ty} (ρ : Env R Γ), (L.par (nrparam + 2 * i.val) (Γ := Γ)).eval c ρ = Cx.re (cp i)
  cim : ∀ (i : Fin ncparam) {Γ : List Ty} (ρ : Env R Γ),
    (L.par (nrparam + 2 * i.val + 1) (Γ := Γ)).eval c ρ = Cx.im (cp i)

/-- The literals of the first operand: the first ones of the literals of a node. -/
theorem lits_left (c : Ctx R S) {nvar : Nat} (L : Leaves S nvar) (B off : Nat) (l₁ l₂ : List R)
    (hl : ∀ j (h : j < (l₁ ++ l₂).length) {Γ : List Ty} (ρ : Env R Γ),
      (L.par (B + off + j) (Γ := Γ)).eval c ρ = (l₁ ++ l₂)[j]) :
    ∀ j (h : j < l₁.length) {Γ : List Ty} (ρ : Env R Γ), (L.par (B + off + j) (Γ := Γ)).eval c ρ = l₁[j] :=
  fun j h _ ρ => (hl j (by rw [List.length_append]; omega) ρ).trans (List.getElem_append_left h)

/-- The literals of the second operand: the literals of a node after those of the first operand. -/
theorem lits_right (c : Ctx R S) {nvar : Nat} (L : Leaves S nvar) (B off n₁ : Nat) (l₁ l₂ : List R)
    (hn : n₁ = l₁.length)
    (hl : ∀ j (h : j < (l₁ ++ l₂).length) {Γ : List Ty} (ρ : Env R Γ),
      (L.par (B + off + j) (Γ := Γ)).eval c ρ = (l₁ ++ l₂)[j]) :
    ∀ j (h : j < l₂.length) {Γ : List Ty} (ρ : Env R Γ), (L.par (B + (off + n₁) + j) (Γ := Γ)).eval c ρ = l₂[j] := by
  intro j h _ ρ
  have e : B + (off + n₁) + j = B + off + (l₁.length + j) := by omega
  rw [e, hl (l₁.length + j) (by rw [List.length_append]; omega) ρ, List.getElem_append_right (by omega)]
  congr 1
  omega

end KernelLang.CMap

section EvalBody

variable {R K : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  {nvar nrparam ncparam : Nat} {S : Sig}

mutual

/-- **The body of a complex tree computes the tree on pairs**, in every model, when its leaves evaluate to the
inputs and the parameters and its literals to the literals of the tree. -/
theorem ComplexMapExpr.Internal.eval_body (c : Ctx R S) (L : Leaves S nvar) (V : Fin nvar → SmallTensor R h(2))
    (rp : Fin nrparam → R) (cp : Fin ncparam → SmallTensor R h(2)) (hL : CMap.LeavesEval c L V rp cp) :
    (k : ComplexMapExpr R K nvar nrparam ncparam) → (off : Nat) →
    (∀ j (h : j < k.lits.length) {Γ : List Ty} (ρ : Env R Γ),
      (L.par (nfront nrparam ncparam + off + j) (Γ := Γ)).eval c ρ = k.lits[j]) →
    CMap.Computes c (fun ret => k.body L off ret) (k.evalP V rp cp)
  | .var i, _, _ => CMap.Computes.leaf c (L.input i) (V i) (hL.input i)
  | .param i, _, _ => CMap.Computes.leaf c
      (Expr.cmk (L.par (nrparam + 2 * i.val)) (L.par (nrparam + 2 * i.val + 1))) (cp i) fun ρ => by
      rw [Expr.Lemmas.eval_cmk, hL.cre i ρ, hL.cim i ρ, Cx.Lemmas.mk_re_im]
  | .lit x, off, hl => CMap.Computes.leaf c
      (Expr.cmk (L.par (nfront nrparam ncparam + off)) (L.par (nfront nrparam ncparam + off + 1))) (Cx.toPair x)
      fun ρ => by
      have h0 := hl 0 (by simp [ComplexMapExpr.lits]) ρ
      rw [Nat.add_zero] at h0
      rw [Expr.Lemmas.eval_cmk, h0, hl 1 (by simp [ComplexMapExpr.lits]) ρ]
      rfl
  | .add a b, off, hl =>
    CMap.Computes.bin c (ComplexMapExpr.Internal.eval_body c L V rp cp hL a off
        (CMap.lits_left c L _ off a.lits b.lits hl))
      (ComplexMapExpr.Internal.eval_body c L V rp cp hL b (off + a.nlits)
        (CMap.lits_right c L _ off _ a.lits b.lits (ComplexMapExpr.Internal.nlits_eq a) hl))
      (fun x y => Expr.cadd (.var x) (.var y)) Cx.add fun ρ x y => Expr.Lemmas.eval_cadd c ρ _ _
  | .sub a b, off, hl =>
    CMap.Computes.bin c (ComplexMapExpr.Internal.eval_body c L V rp cp hL a off
        (CMap.lits_left c L _ off a.lits b.lits hl))
      (ComplexMapExpr.Internal.eval_body c L V rp cp hL b (off + a.nlits)
        (CMap.lits_right c L _ off _ a.lits b.lits (ComplexMapExpr.Internal.nlits_eq a) hl))
      (fun x y => Expr.csub (.var x) (.var y)) Cx.sub fun ρ x y => Expr.Lemmas.eval_csub c ρ _ _
  | .mul a b, off, hl =>
    CMap.Computes.bin c (ComplexMapExpr.Internal.eval_body c L V rp cp hL a off
        (CMap.lits_left c L _ off a.lits b.lits hl))
      (ComplexMapExpr.Internal.eval_body c L V rp cp hL b (off + a.nlits)
        (CMap.lits_right c L _ off _ a.lits b.lits (ComplexMapExpr.Internal.nlits_eq a) hl))
      (fun x y => Expr.cmul (.var x) (.var y)) Cx.mul fun ρ x y => Expr.Lemmas.eval_cmul c ρ _ _
  | .div a b, off, hl => by
    intro ρ ret X h
    refine ComplexMapExpr.Internal.eval_body c L V rp cp hL a off (CMap.lits_left c L _ off a.lits b.lits hl)
      ρ _ X fun Δ₁ r₁ x ρ₁ hx hr₁ => ?_
    refine ComplexMapExpr.Internal.eval_body c L V rp cp hL b (off + a.nlits)
      (CMap.lits_right c L _ off _ a.lits b.lits (ComplexMapExpr.Internal.nlits_eq a) hl) ρ₁ _ X
      fun Δ₂ r₂ y ρ₂ hy hr₂ => ?_
    refine h _ _ _ _ ?_ fun σ' z => ?_
    · show (Expr.cmul (.var (.there (r₂ x))) (.var .here)).eval c ((CMap.eInv (.var y)).eval c ρ₂, ρ₂) = _
      rw [Expr.Lemmas.eval_cmul]
      show Cx.mul (ρ₂.get (r₂ x)) ((CMap.eInv (.var y)).eval c ρ₂) = _
      rw [CMap.eval_eInv, hy, hr₂, hx]
      rfl
    · show ρ₂.get (r₂ (r₁ z)) = _
      rw [hr₂, hr₁]
  | .neg a, off, hl =>
    CMap.Computes.un c (ComplexMapExpr.Internal.eval_body c L V rp cp hL a off hl)
      (fun x => CMap.eNeg (.var x)) CMap.neg fun ρ x => CMap.eval_eNeg c ρ x
  | .conj a, off, hl =>
    CMap.Computes.un c (ComplexMapExpr.Internal.eval_body c L V rp cp hL a off hl)
      (fun x => Expr.cconj (.var x)) Cx.conj fun ρ x => Expr.Lemmas.eval_cconj c ρ _
  | .make a b, off, hl =>
    CMap.Computes.bin c (RealMapExpr.Internal.eval_body c L V rp cp hL a off
        (CMap.lits_left c L _ off a.lits b.lits hl))
      (RealMapExpr.Internal.eval_body c L V rp cp hL b (off + a.nlits)
        (CMap.lits_right c L _ off _ a.lits b.lits (RealMapExpr.Internal.nlits_eq a) hl))
      (fun x y => Expr.cmk (.var x) (.var y)) Cx.mk fun ρ x y => Expr.Lemmas.eval_cmk c ρ _ _

/-- **The body of a real tree computes the tree on pairs**, in every model. -/
theorem RealMapExpr.Internal.eval_body (c : Ctx R S) (L : Leaves S nvar) (V : Fin nvar → SmallTensor R h(2))
    (rp : Fin nrparam → R) (cp : Fin ncparam → SmallTensor R h(2)) (hL : CMap.LeavesEval c L V rp cp) :
    (k : RealMapExpr R K nvar nrparam ncparam) → (off : Nat) →
    (∀ j (h : j < k.lits.length) {Γ : List Ty} (ρ : Env R Γ),
      (L.par (nfront nrparam ncparam + off + j) (Γ := Γ)).eval c ρ = k.lits[j]) →
    CMap.Computes c (fun ret => k.body L off ret) (k.evalP V rp cp)
  | .param i, _, _ => CMap.Computes.leaf c (L.par i.val) (rp i) (hL.rpar i)
  | .lit x, off, hl => CMap.Computes.leaf c (L.par (nfront nrparam ncparam + off)) x fun ρ => by
      have h0 := hl 0 (by simp [RealMapExpr.lits]) ρ
      rw [Nat.add_zero] at h0
      exact h0
  | .add a b, off, hl =>
    CMap.Computes.bin c (RealMapExpr.Internal.eval_body c L V rp cp hL a off
        (CMap.lits_left c L _ off a.lits b.lits hl))
      (RealMapExpr.Internal.eval_body c L V rp cp hL b (off + a.nlits)
        (CMap.lits_right c L _ off _ a.lits b.lits (RealMapExpr.Internal.nlits_eq a) hl))
      (fun x y => .rbin .add (.var x) (.var y)) (· + ·) fun _ _ _ => rfl
  | .sub a b, off, hl =>
    CMap.Computes.bin c (RealMapExpr.Internal.eval_body c L V rp cp hL a off
        (CMap.lits_left c L _ off a.lits b.lits hl))
      (RealMapExpr.Internal.eval_body c L V rp cp hL b (off + a.nlits)
        (CMap.lits_right c L _ off _ a.lits b.lits (RealMapExpr.Internal.nlits_eq a) hl))
      (fun x y => .rbin .sub (.var x) (.var y)) (· - ·) fun _ _ _ => rfl
  | .mul a b, off, hl =>
    CMap.Computes.bin c (RealMapExpr.Internal.eval_body c L V rp cp hL a off
        (CMap.lits_left c L _ off a.lits b.lits hl))
      (RealMapExpr.Internal.eval_body c L V rp cp hL b (off + a.nlits)
        (CMap.lits_right c L _ off _ a.lits b.lits (RealMapExpr.Internal.nlits_eq a) hl))
      (fun x y => .rbin .mul (.var x) (.var y)) (· * ·) fun _ _ _ => rfl
  | .div a b, off, hl =>
    CMap.Computes.bin c (RealMapExpr.Internal.eval_body c L V rp cp hL a off
        (CMap.lits_left c L _ off a.lits b.lits hl))
      (RealMapExpr.Internal.eval_body c L V rp cp hL b (off + a.nlits)
        (CMap.lits_right c L _ off _ a.lits b.lits (RealMapExpr.Internal.nlits_eq a) hl))
      (fun x y => .rbin .div (.var x) (.var y)) (· / ·) fun _ _ _ => rfl
  | .min a b, off, hl =>
    CMap.Computes.bin c (RealMapExpr.Internal.eval_body c L V rp cp hL a off
        (CMap.lits_left c L _ off a.lits b.lits hl))
      (RealMapExpr.Internal.eval_body c L V rp cp hL b (off + a.nlits)
        (CMap.lits_right c L _ off _ a.lits b.lits (RealMapExpr.Internal.nlits_eq a) hl))
      (fun x y => .rbin .min (.var x) (.var y)) ROps.min fun _ _ _ => rfl
  | .max a b, off, hl =>
    CMap.Computes.bin c (RealMapExpr.Internal.eval_body c L V rp cp hL a off
        (CMap.lits_left c L _ off a.lits b.lits hl))
      (RealMapExpr.Internal.eval_body c L V rp cp hL b (off + a.nlits)
        (CMap.lits_right c L _ off _ a.lits b.lits (RealMapExpr.Internal.nlits_eq a) hl))
      (fun x y => .rbin .max (.var x) (.var y)) ROps.max fun _ _ _ => rfl
  | .neg a, off, hl =>
    CMap.Computes.un c (RealMapExpr.Internal.eval_body c L V rp cp hL a off hl)
      (fun x => .runa .neg (.var x)) (fun v => -v) fun _ _ => rfl
  | .abs a, off, hl =>
    CMap.Computes.un c (RealMapExpr.Internal.eval_body c L V rp cp hL a off hl)
      (fun x => .runa .abs (.var x)) ROps.abs fun _ _ => rfl
  | .sqrt a, off, hl =>
    CMap.Computes.un c (RealMapExpr.Internal.eval_body c L V rp cp hL a off hl)
      (fun x => .runa .sqrt (.var x)) ROps.sqrt fun _ _ => rfl
  | .exp a, off, hl =>
    CMap.Computes.un c (RealMapExpr.Internal.eval_body c L V rp cp hL a off hl)
      (fun x => .runa .exp (.var x)) ROps.exp fun _ _ => rfl
  | .log a, off, hl =>
    CMap.Computes.un c (RealMapExpr.Internal.eval_body c L V rp cp hL a off hl)
      (fun x => .runa .log (.var x)) ROps.log fun _ _ => rfl
  | .sin a, off, hl =>
    CMap.Computes.un c (RealMapExpr.Internal.eval_body c L V rp cp hL a off hl)
      (fun x => .runa .sin (.var x)) ROps.sin fun _ _ => rfl
  | .cos a, off, hl =>
    CMap.Computes.un c (RealMapExpr.Internal.eval_body c L V rp cp hL a off hl)
      (fun x => .runa .cos (.var x)) ROps.cos fun _ _ => rfl
  | .npow n a, off, hl =>
    CMap.Computes.un c (RealMapExpr.Internal.eval_body c L V rp cp hL a off hl)
      (fun x => .runa (.npow n) (.var x)) (· ^ n) fun _ _ => rfl
  | .re a, off, hl =>
    CMap.Computes.un c (ComplexMapExpr.Internal.eval_body c L V rp cp hL a off hl)
      (fun x => Expr.cre (.var x)) Cx.re fun ρ x => Expr.Lemmas.eval_cre c ρ _
  | .im a, off, hl =>
    CMap.Computes.un c (ComplexMapExpr.Internal.eval_body c L V rp cp hL a off hl)
      (fun x => Expr.cim (.var x)) Cx.im fun ρ x => Expr.Lemmas.eval_cim c ρ _
  | .cabs a, off, hl => by
    intro ρ ret X h
    refine ComplexMapExpr.Internal.eval_body c L V rp cp hL a off hl ρ _ X fun Δ₁ r₁ x ρ₁ hx hr₁ => ?_
    refine h _ _ _ _ ?_ fun σ' z => ?_
    · show (CMap.eAbsAB (.var (.there .here)) (.var .here)).eval c
        ((Expr.runa .abs (Expr.cim (.var (.there x)))).eval c
          ((Expr.runa .abs (Expr.cre (.var x))).eval c ρ₁, ρ₁),
         ((Expr.runa .abs (Expr.cre (.var x))).eval c ρ₁, ρ₁)) = _
      rw [CMap.eval_eAbsAB]
      show CMap.absAB (ROps.abs ((Expr.cre (.var x)).eval c ρ₁))
        (ROps.abs ((Expr.cim (.var (.there x))).eval c ((Expr.runa .abs (Expr.cre (.var x))).eval c ρ₁, ρ₁))) = _
      rw [Expr.Lemmas.eval_cre, Expr.Lemmas.eval_cim]
      show CMap.absAB (ROps.abs (Cx.re (ρ₁.get x))) (ROps.abs (Cx.im (ρ₁.get x))) = _
      rw [hx]
      rfl
    · show ρ₁.get (r₁ z) = _
      exact hr₁ σ' z

end

end EvalBody


/-! ### The loads of the body of a tree -/

section LoadsBody

variable {R K : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  {nvar nrparam ncparam : Nat} {S : Sig}

/-- The loads of a complex difference of two locals: none. -/
theorem CMap.Internal.loads_csubVar (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) {Γ : List Ty}
    (ρ : Env R Γ) (x y : Var Γ (.vec 2)) : (Expr.csub (.var x) (.var y)).Loads P c ρ :=
  (Expr.Lemmas.loads_cmk c ρ P _ _).mpr ⟨⟨(Expr.Lemmas.loads_cre c ρ P _).mpr trivial,
    (Expr.Lemmas.loads_cre c ρ P _).mpr trivial⟩, ⟨(Expr.Lemmas.loads_cim c ρ P _).mpr trivial,
    (Expr.Lemmas.loads_cim c ρ P _).mpr trivial⟩⟩

mutual

/-- **The body of a complex tree loads only where its leaves load.** -/
theorem ComplexMapExpr.Internal.loads_body (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S)
    (L : Leaves S nvar) (hin : ∀ (i : Fin nvar) {Γ : List Ty} (ρ : Env R Γ), (L.input i (Γ := Γ)).Loads P c ρ)
    (hpar : ∀ (j : Nat) {Γ : List Ty} (ρ : Env R Γ), (L.par j (Γ := Γ)).Loads P c ρ) :
    (k : ComplexMapExpr R K nvar nrparam ncparam) → (off : Nat) → CMap.LoadsOnly P c (fun ret => k.body L off ret)
  | .var i, _ => CMap.LoadsOnly.leaf P c (L.input i) (hin i)
  | .param i, _ => CMap.LoadsOnly.leaf P c
      (Expr.cmk (L.par (nrparam + 2 * i.val)) (L.par (nrparam + 2 * i.val + 1))) fun ρ =>
        (Expr.Lemmas.loads_cmk c ρ P _ _).mpr ⟨hpar _ ρ, hpar _ ρ⟩
  | .lit _, off => CMap.LoadsOnly.leaf P c
      (Expr.cmk (L.par (nfront nrparam ncparam + off)) (L.par (nfront nrparam ncparam + off + 1))) fun ρ =>
        (Expr.Lemmas.loads_cmk c ρ P _ _).mpr ⟨hpar _ ρ, hpar _ ρ⟩
  | .add a b, off => CMap.LoadsOnly.bin P c (ComplexMapExpr.Internal.loads_body P c L hin hpar a off)
      (ComplexMapExpr.Internal.loads_body P c L hin hpar b (off + a.nlits)) (fun x y => Expr.cadd (.var x) (.var y))
      fun ρ _ _ => Expr.Lemmas.loads_cadd c ρ P _ _ trivial trivial
  | .sub a b, off => CMap.LoadsOnly.bin P c (ComplexMapExpr.Internal.loads_body P c L hin hpar a off)
      (ComplexMapExpr.Internal.loads_body P c L hin hpar b (off + a.nlits)) (fun x y => Expr.csub (.var x) (.var y))
      fun ρ x y => CMap.Internal.loads_csubVar P c ρ x y
  | .mul a b, off => CMap.LoadsOnly.bin P c (ComplexMapExpr.Internal.loads_body P c L hin hpar a off)
      (ComplexMapExpr.Internal.loads_body P c L hin hpar b (off + a.nlits)) (fun x y => Expr.cmul (.var x) (.var y))
      fun ρ _ _ => Expr.Lemmas.loads_cmul c ρ P _ _ trivial trivial
  | .div a b, off => by
    intro ρ ret h
    exact ComplexMapExpr.Internal.loads_body P c L hin hpar a off ρ _ fun _ _ x ρ₁ =>
      ComplexMapExpr.Internal.loads_body P c L hin hpar b (off + a.nlits) ρ₁ _ fun _ r₂ y ρ₂ =>
        ⟨CMap.loads_eInv c ρ₂ P y, Expr.Lemmas.loads_cmul c _ P _ _ trivial trivial, h _ _ _ _⟩
  | .neg a, off => CMap.LoadsOnly.un P c (ComplexMapExpr.Internal.loads_body P c L hin hpar a off)
      (fun x => CMap.eNeg (.var x)) fun ρ x => CMap.loads_eNeg c ρ P x
  | .conj a, off => CMap.LoadsOnly.un P c (ComplexMapExpr.Internal.loads_body P c L hin hpar a off)
      (fun x => Expr.cconj (.var x)) fun ρ _ => Expr.Lemmas.loads_cconj c ρ P _ trivial
  | .make a b, off => CMap.LoadsOnly.bin P c (RealMapExpr.Internal.loads_body P c L hin hpar a off)
      (RealMapExpr.Internal.loads_body P c L hin hpar b (off + a.nlits)) (fun x y => Expr.cmk (.var x) (.var y))
      fun ρ _ _ => (Expr.Lemmas.loads_cmk c ρ P _ _).mpr ⟨trivial, trivial⟩

/-- **The body of a real tree loads only where its leaves load.** -/
theorem RealMapExpr.Internal.loads_body (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S)
    (L : Leaves S nvar) (hin : ∀ (i : Fin nvar) {Γ : List Ty} (ρ : Env R Γ), (L.input i (Γ := Γ)).Loads P c ρ)
    (hpar : ∀ (j : Nat) {Γ : List Ty} (ρ : Env R Γ), (L.par j (Γ := Γ)).Loads P c ρ) :
    (k : RealMapExpr R K nvar nrparam ncparam) → (off : Nat) → CMap.LoadsOnly P c (fun ret => k.body L off ret)
  | .param i, _ => CMap.LoadsOnly.leaf P c (L.par i.val) fun ρ => hpar _ ρ
  | .lit _, off => CMap.LoadsOnly.leaf P c (L.par (nfront nrparam ncparam + off)) fun ρ => hpar _ ρ
  | .add a b, off => CMap.LoadsOnly.bin P c (RealMapExpr.Internal.loads_body P c L hin hpar a off)
      (RealMapExpr.Internal.loads_body P c L hin hpar b (off + a.nlits)) (fun x y => .rbin .add (.var x) (.var y))
      fun _ _ _ => ⟨trivial, trivial⟩
  | .sub a b, off => CMap.LoadsOnly.bin P c (RealMapExpr.Internal.loads_body P c L hin hpar a off)
      (RealMapExpr.Internal.loads_body P c L hin hpar b (off + a.nlits)) (fun x y => .rbin .sub (.var x) (.var y))
      fun _ _ _ => ⟨trivial, trivial⟩
  | .mul a b, off => CMap.LoadsOnly.bin P c (RealMapExpr.Internal.loads_body P c L hin hpar a off)
      (RealMapExpr.Internal.loads_body P c L hin hpar b (off + a.nlits)) (fun x y => .rbin .mul (.var x) (.var y))
      fun _ _ _ => ⟨trivial, trivial⟩
  | .div a b, off => CMap.LoadsOnly.bin P c (RealMapExpr.Internal.loads_body P c L hin hpar a off)
      (RealMapExpr.Internal.loads_body P c L hin hpar b (off + a.nlits)) (fun x y => .rbin .div (.var x) (.var y))
      fun _ _ _ => ⟨trivial, trivial⟩
  | .min a b, off => CMap.LoadsOnly.bin P c (RealMapExpr.Internal.loads_body P c L hin hpar a off)
      (RealMapExpr.Internal.loads_body P c L hin hpar b (off + a.nlits)) (fun x y => .rbin .min (.var x) (.var y))
      fun _ _ _ => ⟨trivial, trivial⟩
  | .max a b, off => CMap.LoadsOnly.bin P c (RealMapExpr.Internal.loads_body P c L hin hpar a off)
      (RealMapExpr.Internal.loads_body P c L hin hpar b (off + a.nlits)) (fun x y => .rbin .max (.var x) (.var y))
      fun _ _ _ => ⟨trivial, trivial⟩
  | .neg a, off => CMap.LoadsOnly.un P c (RealMapExpr.Internal.loads_body P c L hin hpar a off)
      (fun x => .runa .neg (.var x)) fun _ _ => trivial
  | .abs a, off => CMap.LoadsOnly.un P c (RealMapExpr.Internal.loads_body P c L hin hpar a off)
      (fun x => .runa .abs (.var x)) fun _ _ => trivial
  | .sqrt a, off => CMap.LoadsOnly.un P c (RealMapExpr.Internal.loads_body P c L hin hpar a off)
      (fun x => .runa .sqrt (.var x)) fun _ _ => trivial
  | .exp a, off => CMap.LoadsOnly.un P c (RealMapExpr.Internal.loads_body P c L hin hpar a off)
      (fun x => .runa .exp (.var x)) fun _ _ => trivial
  | .log a, off => CMap.LoadsOnly.un P c (RealMapExpr.Internal.loads_body P c L hin hpar a off)
      (fun x => .runa .log (.var x)) fun _ _ => trivial
  | .sin a, off => CMap.LoadsOnly.un P c (RealMapExpr.Internal.loads_body P c L hin hpar a off)
      (fun x => .runa .sin (.var x)) fun _ _ => trivial
  | .cos a, off => CMap.LoadsOnly.un P c (RealMapExpr.Internal.loads_body P c L hin hpar a off)
      (fun x => .runa .cos (.var x)) fun _ _ => trivial
  | .npow n a, off => CMap.LoadsOnly.un P c (RealMapExpr.Internal.loads_body P c L hin hpar a off)
      (fun x => .runa (.npow n) (.var x)) fun _ _ => trivial
  | .re a, off => CMap.LoadsOnly.un P c (ComplexMapExpr.Internal.loads_body P c L hin hpar a off)
      (fun x => Expr.cre (.var x)) fun ρ _ => (Expr.Lemmas.loads_cre c ρ P _).mpr trivial
  | .im a, off => CMap.LoadsOnly.un P c (ComplexMapExpr.Internal.loads_body P c L hin hpar a off)
      (fun x => Expr.cim (.var x)) fun ρ _ => (Expr.Lemmas.loads_cim c ρ P _).mpr trivial
  | .cabs a, off => by
    intro ρ ret h
    exact ComplexMapExpr.Internal.loads_body P c L hin hpar a off ρ _ fun _ _ x ρ₁ =>
      ⟨(Expr.Lemmas.loads_cre c ρ₁ P _).mpr trivial, (Expr.Lemmas.loads_cim c _ P _).mpr trivial,
        CMap.loads_eAbsAB c _ P _ _, h _ _ _ _⟩

end

end LoadsBody


/-! ### The kernels -/

namespace KernelLang.CMap

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

omit [ROps R] in
/-- The integer parameter `j` is `f j`. -/
theorem Internal.get_liftInt (nvar r nreal : Nat) (f : Nat → Int) (ps : Env R (List.replicate nreal Ty.real))
    (s d : Int) (j : Nat) (hj : j < MapExpr.nInts nvar r) :
    Env.get (liftInt nvar r nreal (ivar _ j hj))
      ((s, d, Env.append (Env.ints f (MapExpr.nInts nvar r)) ps) : Env R (ssig (sig nvar r nreal)).params) = f j := by
  show (Env.append (Env.ints f (MapExpr.nInts nvar r)) ps).get (Var.inl (ivar _ j hj)) = f j
  rw [Env.Lemmas.get_append_inl, Env.Lemmas.get_ints]

omit [ROps R] in
/-- The real parameter `j` is the value `j` of the real parameters. -/
theorem Internal.get_liftReal (nvar r nreal : Nat) (f : Nat → Int) (ps : Env R (List.replicate nreal Ty.real))
    (s d : Int) (j : Nat) (hj : j < nreal) :
    Env.get (liftReal nvar r nreal (rvar _ j hj))
      ((s, d, Env.append (Env.ints f (MapExpr.nInts nvar r)) ps) : Env R (ssig (sig nvar r nreal)).params)
      = ps.get (rvar _ j hj) := by
  show (Env.append (Env.ints f (MapExpr.nInts nvar r)) ps).get (Var.inr _ (rvar _ j hj)) = _
  rw [Env.Lemmas.get_append_inr]

/-- **The position of the work item in the layout of the input `i`**: `Update.posN f r (i (r + 1))`. -/
theorem Internal.eval_posOf (nvar r nreal : Nat) (f : Nat → Int) (ps : Env R (List.replicate nreal Ty.real))
    (bufs : Bufs R (sig nvar r nreal).bufs) (n : Grid) (g : Nat) (s d : Int) (i : Fin nvar) {Γ : List Ty}
    (ρ : Env R Γ) :
    (posOf nvar r nreal i (Γ := Γ)).eval
        ({ params := (s, d, Env.append (Env.ints f (MapExpr.nInts nvar r)) ps), bufs := bufs, gid := g,
           odims := n.dims } : Ctx R (ssig (sig nvar r nreal))) ρ
      = Update.posN f r (i.val * (r + 1)) n g :=
  Expr.Lemmas.eval_layoutPos _ _ r _ _ _ _ f fun j hj => Internal.get_liftInt nvar r nreal f ps s d j hj

/-- The real parameter `j` of the kernel: the value `j` of the real parameters. -/
theorem Internal.eval_parOf (nvar r nreal : Nat) (f : Nat → Int) (fr : Nat → R)
    (bufs : Bufs R (sig nvar r nreal).bufs) (n : Grid) (g : Nat) (s d : Int) (j : Nat) (hj : j < nreal) {Γ : List Ty}
    (ρ : Env R Γ) :
    (parOf nvar r nreal j (Γ := Γ)).eval
        ({ params := (s, d, Env.append (Env.ints f (MapExpr.nInts nvar r)) (Env.reals fr nreal)), bufs := bufs,
           gid := g, odims := n.dims } : Ctx R (ssig (sig nvar r nreal))) ρ = fr j := by
  unfold parOf
  simp only [hj, ↓reduceDIte]
  exact (Internal.get_liftReal nvar r nreal f _ s d j hj).trans (Env.Internal.get_reals nreal j hj fr)

/-- The parameters of a real tree before its literals: the real parameter `j`. -/
theorem Internal.frontVal_rpar {K : Type} [RCOps R K] {nrparam ncparam : Nat} (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (i : Fin nrparam) : frontVal rparams cparams i.val = rparams i := by
  unfold frontVal
  simp only [i.isLt, ↓reduceDIte]

/-- The parameters of a real tree before its literals: the real part of the complex parameter `i`. -/
theorem Internal.frontVal_cre {K : Type} [RCOps R K] {nrparam ncparam : Nat} (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (i : Fin ncparam) :
    frontVal rparams cparams (nrparam + 2 * i.val) = RCOps.re (cparams i) := by
  unfold frontVal
  have h1 : ¬ (nrparam + 2 * i.val < nrparam) := by omega
  have h2 : (nrparam + 2 * i.val - nrparam) / 2 = i.val := by omega
  have h3 : (nrparam + 2 * i.val - nrparam) % 2 = 0 := by omega
  have h4 : (nrparam + 2 * i.val - nrparam) / 2 < ncparam := by rw [h2]; exact i.isLt
  simp only [h1, h4, h3, ↓reduceDIte, ↓reduceIte]
  congr 2
  exact Fin.ext h2

/-- The parameters of a real tree before its literals: the imaginary part of the complex parameter `i`. -/
theorem Internal.frontVal_cim {K : Type} [RCOps R K] {nrparam ncparam : Nat} (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (i : Fin ncparam) :
    frontVal rparams cparams (nrparam + 2 * i.val + 1) = RCOps.im (cparams i) := by
  unfold frontVal
  have h1 : ¬ (nrparam + 2 * i.val + 1 < nrparam) := by omega
  have h2 : (nrparam + 2 * i.val + 1 - nrparam) / 2 = i.val := by omega
  have h3 : ¬ ((nrparam + 2 * i.val + 1 - nrparam) % 2 = 0) := by omega
  have h4 : (nrparam + 2 * i.val + 1 - nrparam) / 2 < ncparam := by rw [h2]; exact i.isLt
  simp only [h1, h4, h3, ↓reduceDIte, ↓reduceIte]
  congr 2
  exact Fin.ext h2

end KernelLang.CMap

section Kernels

variable {R K : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  {nvar nrparam ncparam : Nat}

/-- The value of the real parameter `j` of the kernel of a complex tree: the parameters, then the literals. -/
def ComplexMapExpr.Internal.realVal (k : ComplexMapExpr R K nvar nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (j : Nat) : R :=
  if j < nfront nrparam ncparam then CMap.frontVal rparams cparams j else k.lits.getD (j - nfront nrparam ncparam) 0

/-- The value of the real parameter `j` of the kernel of a real tree. -/
def RealMapExpr.Internal.realVal (k : RealMapExpr R K nvar nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (j : Nat) : R :=
  if j < nfront nrparam ncparam then CMap.frontVal rparams cparams j else k.lits.getD (j - nfront nrparam ncparam) 0

/-- **The leaves of a body read from the real parameters of a kernel** evaluate to the parameters of the tree. -/
theorem CMap.Internal.leavesEval_params {S : Sig} (c : Ctx R S) (L : Leaves S nvar) (nreal : Nat)
    (V : Fin nvar → SmallTensor R h(2)) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (fr : Nat → R)
    (hV : ∀ (i : Fin nvar) {Γ : List Ty} (ρ : Env R Γ), (L.input i (Γ := Γ)).eval c ρ = V i)
    (hpar : ∀ j, j < nreal → ∀ {Γ : List Ty} (ρ : Env R Γ), (L.par j (Γ := Γ)).eval c ρ = fr j)
    (hfr : ∀ j, j < nfront nrparam ncparam → fr j = CMap.frontVal rparams cparams j)
    (hn : nfront nrparam ncparam ≤ nreal) :
    CMap.LeavesEval c L V rparams (fun i => Cx.toPair (cparams i)) where
  input := hV
  rpar i _ ρ := by
    have := i.isLt
    rw [hpar i.val (by unfold nfront at hn; omega) ρ, hfr i.val (by unfold nfront; omega), CMap.Internal.frontVal_rpar]
  cre i _ ρ := by
    have := i.isLt
    rw [hpar _ (by unfold nfront at hn; omega) ρ, hfr _ (by unfold nfront; omega), CMap.Internal.frontVal_cre,
      Cx.Lemmas.re_toPair]
  cim i _ ρ := by
    have := i.isLt
    rw [hpar _ (by unfold nfront at hn; omega) ρ, hfr _ (by unfold nfront; omega), CMap.Internal.frontVal_cim,
      Cx.Lemmas.im_toPair]

/-- The inputs of an update in place, at the work item `g` whose destination is `d`. -/
theorem CMap.Internal.eval_inputIn (nvar r nreal : Nat) (f : Nat → Int) (ps : Env R (List.replicate nreal Ty.real))
    (bufs : Bufs R (sig (nvar + 1) r nreal).bufs) (n : Grid) (g : Nat) (s d : Int)
    (hd : d = Update.posN f r 0 n g) (i : Fin (nvar + 1)) {Γ : List Ty} (ρ : Env R Γ) :
    (inputIn nvar r nreal i (Γ := Γ)).eval
        ({ params := (s, d, Env.append (Env.ints f (MapExpr.nInts (nvar + 1) r)) ps), bufs := bufs, gid := g,
           odims := n.dims } : Ctx R (ssig (sig (nvar + 1) r nreal))) ρ
      = Cx.readPair (bufs.get (rvar (nvar + 1) i.val i.isLt)) (Update.posN f r (i.val * (r + 1)) n g) := by
  unfold inputIn
  split
  · next h0 =>
    obtain rfl : i = 0 := Fin.ext h0
    rw [Cx.Internal.eval_loadv2]
    show Cx.readPair _ d = _
    rw [hd]
    exact congrArg (Cx.readPair _) (by simp)
  · rw [Cx.Internal.eval_loadv2, CMap.Internal.eval_posOf]

/-- The inputs of a gather. -/
theorem CMap.Internal.eval_inputAt (nvar r nreal : Nat) (f : Nat → Int) (ps : Env R (List.replicate nreal Ty.real))
    (bufs : Bufs R (sig nvar r nreal).bufs) (n : Grid) (g : Nat) (s d : Int) (i : Fin nvar) {Γ : List Ty}
    (ρ : Env R Γ) :
    (inputAt nvar r nreal i (Γ := Γ)).eval
        ({ params := (s, d, Env.append (Env.ints f (MapExpr.nInts nvar r)) ps), bufs := bufs, gid := g,
           odims := n.dims } : Ctx R (ssig (sig nvar r nreal))) ρ
      = Cx.readPair (bufs.get (rvar nvar i.val i.isLt)) (Update.posN f r (i.val * (r + 1)) n g) := by
  unfold inputAt
  rw [Cx.Internal.eval_loadv2, CMap.Internal.eval_posOf]

/-- The literals of a tree at the real parameters of its kernel. -/
theorem CMap.Internal.lits_params {S : Sig} (c : Ctx R S) {nv : Nat} (L : Leaves S nv) (nreal : Nat) (lits : List R)
    (fr : Nat → R) (hpar : ∀ j, j < nreal → ∀ {Γ : List Ty} (ρ : Env R Γ), (L.par j (Γ := Γ)).eval c ρ = fr j)
    (hfr : ∀ j, j < lits.length → fr (nfront nrparam ncparam + j) = lits.getD j 0)
    (hn : nfront nrparam ncparam + lits.length = nreal) :
    ∀ j (h : j < lits.length) {Γ : List Ty} (ρ : Env R Γ),
      (L.par (nfront nrparam ncparam + 0 + j) (Γ := Γ)).eval c ρ = lits[j] := by
  intro j h _ ρ
  rw [Nat.add_zero, hpar _ (by omega) ρ, hfr j h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
    Option.getD_some]

variable (k : ComplexMapExpr R K (nvar + 1) nrparam ncparam) (r : Nat) (f : Nat → Int) (rparams : Fin nrparam → R)
  (cparams : Fin ncparam → K) (bufs : Bufs R (CMap.sig (nvar + 1) r k.nreal).bufs) (n : Grid)

/-- A work item of `cmapN` has one slot. -/
theorem ComplexMapExpr.Internal.cmapN_countAt (g : Nat) :
    (k.cmapN r).countAt (k.layoutParams r f rparams cparams) bufs n g = 1 := rfl

/-- The destination of a work item of `cmapN`: its position in the first layout. -/
theorem ComplexMapExpr.Internal.cmapN_destAt (g s : Nat) :
    (k.cmapN r).destAt (k.layoutParams r f rparams cparams) bufs n g s = Update.posN f r 0 n g := by
  have := CMap.Internal.eval_posOf (nvar + 1) r k.nreal f (k.kernelParams rparams cparams) bufs n g s 0 0
    (Γ := []) ()
  rw [Fin.val_zero, Nat.zero_mul] at this
  exact this

/-- **What a work item of `cmapN` stores**: the tree on the pairs of the entries of the inputs, each at the position
of the work item in its layout, with the parameters as pairs, in every model. -/
theorem ComplexMapExpr.Internal.cmapN_valAt (g s : Nat) :
    (k.cmapN r).valAt (k.layoutParams r f rparams cparams) bufs n g s
      = k.evalP (fun i => Cx.readPair (bufs.get (rvar (nvar + 1) i.val i.isLt)) (Update.posN f r (i.val * (r + 1)) n g))
          rparams (fun i => Cx.toPair (cparams i)) := by
  have hd := ComplexMapExpr.Internal.cmapN_destAt k r f rparams cparams bufs n g s
  unfold StoreKernel.destAt at hd
  unfold StoreKernel.valAt
  have hpar : ∀ j, j < k.nreal → ∀ {Γ : List Ty} (ρ : Env R Γ),
      (CMap.parOf (nvar + 1) r k.nreal j (Γ := Γ)).eval
        ({ params := ((s : Int), (k.cmapN r).dest.eval (sctx (k.layoutParams r f rparams cparams) bufs n g s 0) (),
            Env.append (Env.ints f (MapExpr.nInts (nvar + 1) r)) (k.kernelParams rparams cparams)), bufs := bufs,
            gid := g, odims := n.dims } : Ctx R (ssig (CMap.sig (nvar + 1) r k.nreal))) ρ
        = ComplexMapExpr.Internal.realVal k rparams cparams j :=
    fun j hj _ ρ => CMap.Internal.eval_parOf (nvar + 1) r k.nreal f _ bufs n g _ _ j hj ρ
  refine ComplexMapExpr.Internal.eval_body _ (CMap.leavesIn nvar r k.nreal) _ rparams _
    (CMap.Internal.leavesEval_params _ _ k.nreal _ rparams cparams (ComplexMapExpr.Internal.realVal k rparams cparams)
      (fun i _ ρ => CMap.Internal.eval_inputIn nvar r k.nreal f _ bufs n g _ _ hd i ρ) hpar
      (fun j hj => by unfold ComplexMapExpr.Internal.realVal; simp only [hj, ↓reduceIte]) (Nat.le_add_right _ _))
    k 0 (CMap.Internal.lits_params _ _ k.nreal k.lits _ hpar (fun j _ => by
      unfold ComplexMapExpr.Internal.realVal
      simp only [show ¬ (nfront nrparam ncparam + j < nfront nrparam ncparam) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]) (by
        show nfront nrparam ncparam + k.lits.length = nfront nrparam ncparam + k.nlits
        rw [ComplexMapExpr.Internal.nlits_eq]))
    (Γ := []) () (fun _ _ v => .ret (.var v)) _ fun _ _ v ρ' hv _ => hv

/-- **`cmapN` is independent** when different work items have different positions in the first layout. -/
theorem ComplexMapExpr.Internal.cmapN_independent (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 0 n i = Update.posN f r 0 n i' → i = i') :
    (k.cmapN r).Independent (k.layoutParams r f rparams cparams) bufs n m := by
  refine StoreKernel.Lemmas.independent_of_injW _ _ _ _ m fun i s i' s' hi hs hi' hs' h => ?_
  rw [ComplexMapExpr.Internal.cmapN_countAt] at hs hs'
  rw [ComplexMapExpr.Internal.cmapN_destAt, ComplexMapExpr.Internal.cmapN_destAt] at h
  exact ⟨hinj i i' hi hi' h, by omega⟩

/-- **`cmapN` may store into the first input**: a work item loads it only at the two scalars of its own
destination. -/
theorem ComplexMapExpr.Internal.cmapN_inPlace (m : Nat) :
    (k.cmapN r).InPlace (k.layoutParams r f rparams cparams) bufs n m 0 := by
  intro i _
  refine ⟨trivial, trivial, fun s _ => ⟨Expr.Lemmas.loads_layoutPos _ _ _ r _ _ _ _, ?_⟩⟩
  refine ComplexMapExpr.Internal.loads_body _ _ (CMap.leavesIn nvar r k.nreal) (fun j _ ρ => ?_) (fun j _ ρ => ?_)
    k 0 (Γ := []) () (fun _ _ v => .ret (.var v)) fun _ _ _ _ => trivial
  · unfold CMap.leavesIn CMap.inputIn
    dsimp only
    split
    · next h0 =>
      refine ⟨trivial, fun c' => ?_⟩
      intro _ cc hc _ _
      have : cc = 0 := by omega
      subst this
      refine List.mem_map.mpr ⟨_, (StoreKernel.Lemmas.mem_slotStores _ _ _ _ i s _).mpr ⟨c'.val, c'.isLt, rfl⟩, ?_⟩
      simp [Ty.outWidth, StoreKernel.destAt, Expr.eval, vctx, Env.get]
    · next h0 =>
      exact ⟨Expr.Lemmas.loads_layoutPos _ _ _ r _ _ _ _,
        fun _ hb => absurd ((MapExpr.Internal.idx_rvar (nvar + 1) j.val j.isLt).symm.trans hb) h0⟩
  · unfold CMap.leavesIn CMap.parOf
    dsimp only
    split <;> trivial

end Kernels

section Gather

variable {R K : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  {nvar nrparam ncparam : Nat}
  (k : RealMapExpr R K nvar nrparam ncparam) (r : Nat) (f : Nat → Int) (rparams : Fin nrparam → R)
  (cparams : Fin ncparam → K) (bufs : Bufs R (CMap.sig nvar r k.nreal).bufs) (n : Grid)

/-- A work item of `rgmapN` has one slot. -/
theorem RealMapExpr.Internal.rgmapN_countAt (g : Nat) :
    (k.rgmapN r).countAt (k.layoutParams r f rparams cparams) bufs n g = 1 := rfl

/-- The destination of the work item `g` of `rgmapN` is `g`. -/
theorem RealMapExpr.Internal.rgmapN_destAt (g s : Nat) :
    (k.rgmapN r).destAt (k.layoutParams r f rparams cparams) bufs n g s = g := rfl

/-- **What a work item of `rgmapN` stores**: the real tree on the pairs of the entries of the inputs at the
position of the work item in their layouts, in every model. -/
theorem RealMapExpr.Internal.rgmapN_valAt (g s : Nat) :
    (k.rgmapN r).valAt (k.layoutParams r f rparams cparams) bufs n g s
      = k.evalP (fun i => Cx.readPair (bufs.get (rvar nvar i.val i.isLt)) (Update.posN f r (i.val * (r + 1)) n g))
          rparams (fun i => Cx.toPair (cparams i)) := by
  unfold StoreKernel.valAt
  have hpar : ∀ j, j < k.nreal → ∀ {Γ : List Ty} (ρ : Env R Γ),
      (CMap.parOf nvar r k.nreal j (Γ := Γ)).eval
        ({ params := ((s : Int), (k.rgmapN r).dest.eval (sctx (k.layoutParams r f rparams cparams) bufs n g s 0) (),
            Env.append (Env.ints f (MapExpr.nInts nvar r)) (k.kernelParams rparams cparams)), bufs := bufs,
            gid := g, odims := n.dims } : Ctx R (ssig (CMap.sig nvar r k.nreal))) ρ
        = RealMapExpr.Internal.realVal k rparams cparams j :=
    fun j hj _ ρ => CMap.Internal.eval_parOf nvar r k.nreal f _ bufs n g _ _ j hj ρ
  refine RealMapExpr.Internal.eval_body _ (CMap.leavesAt nvar r k.nreal) _ rparams _
    (CMap.Internal.leavesEval_params _ _ k.nreal _ rparams cparams (RealMapExpr.Internal.realVal k rparams cparams)
      (fun i _ ρ => CMap.Internal.eval_inputAt nvar r k.nreal f _ bufs n g _ _ i ρ) hpar
      (fun j hj => by unfold RealMapExpr.Internal.realVal; simp only [hj, ↓reduceIte]) (Nat.le_add_right _ _))
    k 0 (CMap.Internal.lits_params _ _ k.nreal k.lits _ hpar (fun j _ => by
      unfold RealMapExpr.Internal.realVal
      simp only [show ¬ (nfront nrparam ncparam + j < nfront nrparam ncparam) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]) (by
        show nfront nrparam ncparam + k.lits.length = nfront nrparam ncparam + k.nlits
        rw [RealMapExpr.Internal.nlits_eq]))
    (Γ := []) () (fun _ _ v => .ret (.var v)) _ fun _ _ v ρ' hv _ => hv

/-- **`rgmapN` is independent**: every work item stores at its own entry. -/
theorem RealMapExpr.Internal.rgmapN_independent (m : Nat) :
    (k.rgmapN r).Independent (k.layoutParams r f rparams cparams) bufs n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ he => ?_
  rw [RealMapExpr.Internal.rgmapN_countAt] at hs hs'
  rw [RealMapExpr.Internal.rgmapN_destAt, RealMapExpr.Internal.rgmapN_destAt] at he
  exact ⟨by exact_mod_cast he, by omega⟩

end Gather

end NumLean
