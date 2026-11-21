module

public import NumLean.Kernel.IR.Internal.SigMap
public import NumLean.Kernel.IR.EvalLemmas

/-!
# Renaming the signature does not change the meaning

For contexts that agree along a renaming `f` (`SigMap.Agree`):

* `Expr.Lemmas.eval_mapSig`, `Stmt.Lemmas.eval_mapSig`: a renamed expression or statement computes what the
  original computes;
* `Stmt.Lemmas.writes_mapSig`: a renamed statement issues the stores of the original, to the renamed buffers;
* `Body.Lemmas.writes_toStmt`: the statement of a body that stores its result issues the stores of the statements
  of the body and then **one store, of the value of the body, at the position of the work item**.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S S' : Sig}
  {f : SigMap S S'} {c : Ctx R S} {c' : Ctx R S'}

/-- A renamed expression computes what the original computes. -/
theorem Expr.Lemmas.eval_mapSig (h : f.Agree c c') {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    (e.mapSig f).eval c' ρ = e.eval c ρ := by
  induction e <;> simp only [Expr.mapSig, Expr.eval, h.param, h.buf, h.gid, h.odims, *]

/-- A renamed statement leaves the locals the original leaves. -/
theorem Stmt.Lemmas.eval_mapSig (h : f.Agree c c') {Γ : List Ty} (s : Stmt S Γ) :
    ∀ ρ : Env R Γ, (s.mapSig f).eval c' ρ = s.eval c ρ := by
  induction s with
  | skip => intro ρ; rfl
  | seq a b iha ihb => intro ρ; simp only [Stmt.mapSig, Stmt.eval, iha, ihb]
  | assign v e => intro ρ; simp only [Stmt.mapSig, Stmt.eval, Expr.Lemmas.eval_mapSig h]
  | setComp v k e => intro ρ; simp only [Stmt.mapSig, Stmt.eval, Expr.Lemmas.eval_mapSig h]
  | letMut e rest ih => intro ρ; simp only [Stmt.mapSig, Stmt.eval, Expr.Lemmas.eval_mapSig h, ih]
  | ite k t e iht ihe => intro ρ; simp only [Stmt.mapSig, Stmt.eval, Expr.Lemmas.eval_mapSig h, iht, ihe]
  | forRange lo hi body ih => intro ρ; simp only [Stmt.mapSig, Stmt.eval, Expr.Lemmas.eval_mapSig h, ih]
  | store b i e => intro ρ; rfl

/-- A renamed statement issues the stores of the original, to the renamed buffers. -/
theorem Stmt.Lemmas.writes_mapSig (h : f.Agree c c') {Γ : List Ty} (s : Stmt S Γ) :
    ∀ ρ : Env R Γ, (s.mapSig f).writes c' ρ = (s.writes c ρ).map (Write.mapOut f) := by
  induction s with
  | skip => intro ρ; rfl
  | seq a b iha ihb =>
    intro ρ
    simp only [Stmt.mapSig, Stmt.writes, iha, ihb, Stmt.Lemmas.eval_mapSig h, List.map_append]
  | assign v e => intro ρ; rfl
  | setComp v k e => intro ρ; rfl
  | letMut e rest ih => intro ρ; simp only [Stmt.mapSig, Stmt.writes, Expr.Lemmas.eval_mapSig h, ih]
  | ite k t e iht ihe =>
    intro ρ
    simp only [Stmt.mapSig, Stmt.writes, Expr.Lemmas.eval_mapSig h, iht, ihe]
    cases k.eval c ρ <;> rfl
  | forRange lo hi body ih =>
    intro ρ
    simp only [Stmt.mapSig, Stmt.writes, Expr.Lemmas.eval_mapSig h]
    have key := NumLean.KernelLang.Lemmas.forLoop_map
      (fun st : Env R _ × List (Write R S.outs) => (st.1, st.2.map (Write.mapOut f)))
      (lo.eval c ρ) ((hi.eval c ρ - lo.eval c ρ).toNat)
      (fun i (st : Env R _ × List (Write R S.outs)) => ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1)))
      (fun i (st : Env R _ × List (Write R S'.outs)) =>
        (((body.mapSig f).eval c' (i, st.1)).2, st.2 ++ (body.mapSig f).writes c' (i, st.1)))
      (fun i st => by simp only [Stmt.Lemmas.eval_mapSig h, ih, List.map_append]) (ρ, [])
    exact (congrArg Prod.snd key).symm
  | store b i e => intro ρ; simp only [Stmt.mapSig, Stmt.writes, Expr.Lemmas.eval_mapSig h, Write.mapOut, List.map]

/-- The statement of a body that stores its result issues the stores of the statements of the body, then the
store of the value of the body at the position of the work item. -/
theorem Body.Lemmas.writes_toStmt (h : f.Agree c c') {Γ : List Ty} {τ : Ty} (o : Var S'.outs τ) (b : Body S Γ τ) :
    ∀ ρ : Env R Γ, (b.toStmt f o).writes c' ρ
      = (b.writes c ρ).map (Write.mapOut f) ++ [{ target := o, idx := (c.gid : Int), val := b.eval c ρ }] := by
  induction b with
  | ret e =>
    intro ρ
    simp only [Body.toStmt, Stmt.writes, Expr.eval, Body.writes, Body.eval, Expr.Lemmas.eval_mapSig h, h.gid,
      List.map_nil, List.nil_append]
  | letMut e rest ih =>
    intro ρ
    simp only [Body.toStmt, Stmt.writes, Body.writes, Body.eval, Expr.Lemmas.eval_mapSig h, ih]
  | seq s rest ih =>
    intro ρ
    simp only [Body.toStmt, Stmt.writes, Body.writes, Body.eval, Stmt.Lemmas.eval_mapSig h,
      Stmt.Lemmas.writes_mapSig h, ih, List.map_append, List.append_assoc]

end NumLean.KernelLang
