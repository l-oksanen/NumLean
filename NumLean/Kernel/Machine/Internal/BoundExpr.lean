module

public import NumLean.Kernel.Machine.Internal.BoundValues

/-!
# Soundness of the bound of a kernel: expressions

In the namespace `Bound.Lemmas`, for `Bound.exprBound` (`Machine/Bound.lean`):

* `Bound.CtxOK ν c cx`: the numbers of the context `cx` are within what the symbols `c` of the analysis stand for;
* `expr_sound`: the accumulator grows along an expression, and when the accumulator after it is good the value on
  the machine (`Expr.evalW`) is the value (`Expr.eval`), and the returned bound describes it;
* `expr_le`: the accumulator grows, with no hypothesis.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Bound

variable (ν : Atom → Nat)

/-- The numbers of the work item are within what the symbols of the analysis stand for. -/
structure CtxOK {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [Zero R] {S : Sig} (c : Launch)
    (cx : Ctx R S) : Prop where
  gid : cx.gid ≤ c.gid.eval ν
  gaxis : ∀ r k : Nat, axisIndex cx.odims cx.gid r k ≤ (c.gaxis r k).eval ν
  size : ∀ {τ : Ty} (b : Var S.bufs τ), BV.Mem ν ((cx.bufs.get b).size : Int) (c.size b.idx)
  dims : ∀ {τ : Ty} (b : Var S.bufs τ) (k : Nat),
    BV.Mem ν (((cx.bufs.get b).dims.getD k 1 : Nat) : Int) (c.dim b.idx k)
  odims : ∀ k : Nat, BV.Mem ν ((cx.odims.getD k 1 : Nat) : Int) (c.odim k)
  eload : ∀ (b : Var S.bufs .int) (p : Poly), c.erange b.idx = some p →
    ∀ k : Int, ((cx.bufs.get b).read k : Int).natAbs ≤ p.eval ν
  param : ∀ (x : Var S.params .int) (v : BV), c.iparams.getD x.idx none = some v → BV.Mem ν (cx.params.get x : Int) v

section Expr

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} (c : Launch)
  (cx : Ctx R S) (hc : CtxOK ν c cx) (nrm : Int → Int) (M : Nat) (hn : ∀ x : Int, x.natAbs ≤ M → nrm x = x)

include hn in
/-- A value described by a bound of value at most `M` is its own machine integer. -/
theorem Lemmas.nrm_eq_of_mem {x : Int} {v : BV} (hx : BV.Mem ν x v) (h : v.p.eval ν ≤ M) : nrm x = x :=
  hn x (Nat.le_trans hx.1 h)

/-- The fold over the arguments of a call or the components of a vector: the accumulator grows, and when the last
one is good every argument has its exact machine value. -/
theorem Lemmas.fold_sound {Γ : List Ty} {n : Nat} {τs : Fin n → Ty} (ρa : AEnv) (ρ : Env R Γ)
    (xs : (j : Fin n) → Expr S Γ (τs j))
    (ih : ∀ (j : Fin n) (acc : Acc), acc.le ν (exprBound c ρa (xs j) acc).2 ∧
      (Good ν M (exprBound c ρa (xs j) acc).2 → (xs j).evalW nrm cx ρ = (xs j).eval cx ρ)) :
    ∀ (l : List (Fin n)) (acc : Acc),
      acc.le ν (l.foldl (fun acc j => (exprBound c ρa (xs j) acc).2) acc) ∧
      (Good ν M (l.foldl (fun acc j => (exprBound c ρa (xs j) acc).2) acc) →
        ∀ j ∈ l, (xs j).evalW nrm cx ρ = (xs j).eval cx ρ) := by
  intro l
  induction l with
  | nil => intro acc; exact ⟨Lemmas.Acc.le_refl ν _, fun _ j hj => by simp at hj⟩
  | cons j l ihl =>
    intro acc
    rw [List.foldl_cons]
    have h1 := ih j acc
    have h2 := ihl (exprBound c ρa (xs j) acc).2
    refine ⟨Lemmas.Acc.le_trans ν h1.1 h2.1, fun g j' hj' => ?_⟩
    rcases List.mem_cons.mp hj' with rfl | hj'
    · exact h1.2 (Lemmas.Good.of_le ν g h2.1)
    · exact h2.2 g j' hj'

include hc hn in
/-- **Soundness for expressions.** The accumulator grows; and when the accumulator after the expression is good,
the machine value is the exact value, and a returned bound of an `int` describes it. -/
theorem Lemmas.expr_sound {Γ : List Ty} (ρa : AEnv) (ρ : Env R Γ) (hρ : EnvOK ν Γ ρa ρ) {τ : Ty} (e : Expr S Γ τ) :
    ∀ acc : Acc, acc.le ν (exprBound c ρa e acc).2 ∧
      (Good ν M (exprBound c ρa e acc).2 →
        e.evalW nrm cx ρ = e.eval cx ρ ∧ ValOK ν τ (exprBound c ρa e acc).1 (e.eval cx ρ)) := by
  induction e with
  | @var τ v =>
    intro acc
    cases τ with
    | int =>
      simp only [exprBound, note, Expr.evalW, Expr.eval]
      exact ⟨Lemmas.Acc.le_note ν _ _, fun _ => ⟨trivial, fun w hw => Lemmas.EnvOK.get ν v ρa ρ hρ w hw⟩⟩
    | real => simp only [exprBound, Expr.evalW, Expr.eval]; exact ⟨Lemmas.Acc.le_refl ν _, fun _ => ⟨trivial, trivial⟩⟩
    | bool => simp only [exprBound, Expr.evalW, Expr.eval]; exact ⟨Lemmas.Acc.le_refl ν _, fun _ => ⟨trivial, trivial⟩⟩
    | arr n => simp only [exprBound, Expr.evalW, Expr.eval]; exact ⟨Lemmas.Acc.le_refl ν _, fun _ => ⟨trivial, trivial⟩⟩
    | uint b => simp only [exprBound, Expr.evalW, Expr.eval]; exact ⟨Lemmas.Acc.le_refl ν _, fun _ => ⟨trivial, trivial⟩⟩
    | iarr s =>
      simp only [exprBound, note, Expr.evalW, Expr.eval]
      exact ⟨Lemmas.Acc.le_note ν _ _, fun _ => ⟨trivial, Lemmas.EnvOK.getArr ν v ρa ρ hρ⟩⟩
  | @param τ v =>
    intro acc
    cases τ with
    | int =>
      simp only [exprBound, note, Expr.evalW, Expr.eval]
      refine ⟨Lemmas.Acc.le_note ν _ _, fun g => ?_⟩
      obtain ⟨w, hw, hM⟩ := Lemmas.Good.of_note ν g
      have hm := hc.param v w hw
      exact ⟨Lemmas.nrm_eq_of_mem ν nrm M hn hm hM, fun w' hw' => hc.param v w' hw'⟩
    | real => simp only [exprBound, Expr.evalW, Expr.eval]; exact ⟨Lemmas.Acc.le_refl ν _, fun _ => ⟨trivial, trivial⟩⟩
    | bool => simp only [exprBound, Expr.evalW, Expr.eval]; exact ⟨Lemmas.Acc.le_refl ν _, fun _ => ⟨trivial, trivial⟩⟩
    | arr n => simp only [exprBound, Expr.evalW, Expr.eval]; exact ⟨Lemmas.Acc.le_refl ν _, fun _ => ⟨trivial, trivial⟩⟩
    | uint b => simp only [exprBound, Expr.evalW, Expr.eval]; exact ⟨Lemmas.Acc.le_refl ν _, fun _ => ⟨trivial, trivial⟩⟩
    | iarr s =>
      simp only [exprBound, note, Expr.evalW, Expr.eval]
      exact ⟨Lemmas.Acc.le_note ν _ _, fun _ => ⟨trivial, rfl⟩⟩
  | gid =>
    intro acc
    simp only [exprBound, note, Expr.evalW, Expr.eval]
    refine ⟨Lemmas.Acc.le_note ν _ _, fun g => ?_⟩
    obtain ⟨w, hw, hM⟩ := Lemmas.Good.of_note ν g
    simp only [Option.some.injEq] at hw
    subst hw
    have hm : BV.Mem ν (cx.gid : Int) (.ofPoly c.gid) := Lemmas.mem_ofPoly ν (by simpa using hc.gid)
    exact ⟨Lemmas.nrm_eq_of_mem ν nrm M hn hm hM, fun w' hw' => by simp only [Option.some.injEq] at hw'; exact hw' ▸ hm⟩
  | len b =>
    intro acc
    simp only [exprBound, note, Expr.evalW, Expr.eval]
    refine ⟨Lemmas.Acc.le_note ν _ _, fun g => ?_⟩
    obtain ⟨w, hw, hM⟩ := Lemmas.Good.of_note ν g
    simp only [Option.some.injEq] at hw
    subst hw
    have hm := hc.size b
    exact ⟨Lemmas.nrm_eq_of_mem ν nrm M hn hm hM, fun w' hw' => by simp only [Option.some.injEq] at hw'; exact hw' ▸ hm⟩
  | dim b k =>
    intro acc
    simp only [exprBound, note, Expr.evalW, Expr.eval]
    refine ⟨Lemmas.Acc.le_note ν _ _, fun g => ?_⟩
    obtain ⟨w, hw, hM⟩ := Lemmas.Good.of_note ν g
    simp only [Option.some.injEq] at hw
    subst hw
    have hm := hc.dims b k
    exact ⟨Lemmas.nrm_eq_of_mem ν nrm M hn hm hM, fun w' hw' => by simp only [Option.some.injEq] at hw'; exact hw' ▸ hm⟩
  | odim k =>
    intro acc
    simp only [exprBound, note, Expr.evalW, Expr.eval]
    refine ⟨Lemmas.Acc.le_note ν _ _, fun g => ?_⟩
    obtain ⟨w, hw, hM⟩ := Lemmas.Good.of_note ν g
    simp only [Option.some.injEq] at hw
    subst hw
    have hm := hc.odims k
    exact ⟨Lemmas.nrm_eq_of_mem ν nrm M hn hm hM, fun w' hw' => by simp only [Option.some.injEq] at hw'; exact hw' ▸ hm⟩
  | gaxis r k =>
    intro acc
    simp only [exprBound, Expr.evalW, Expr.eval]
    refine ⟨Lemmas.Acc.le_note ν _ _, fun g => ?_⟩
    obtain ⟨w, hw, hM⟩ := Lemmas.Good.of_note ν g
    simp only [Option.some.injEq] at hw
    subst hw
    have hle := hc.gaxis r k
    have hm : BV.Mem ν ((axisIndex cx.odims cx.gid r k : Nat) : Int) (.ofPoly (c.gaxis r k)) :=
      Lemmas.mem_ofPoly ν (by simpa using hle)
    refine ⟨hn _ ?_, fun w' hw' => by simp only [Option.some.injEq] at hw'; exact hw' ▸ hm⟩
    have h1 : (c.gaxis r k).eval ν ≤ M := Nat.le_trans (Lemmas.Poly.le_eval_cmax_right ν _ _) hM
    simpa using Nat.le_trans hle h1
  | @load τ b i ih =>
    intro acc
    have hidx := ih acc
    -- the common part: the index is exact and the size is its own machine integer
    have key : Good ν M (((exprBound c ρa i acc).2).note (some (c.size b.idx))) →
        Expr.evalW nrm cx ρ (.load b i) = Expr.eval cx ρ (.load b i) := by
      intro g
      obtain ⟨w, hw, hM⟩ := Lemmas.Good.of_note ν g
      simp only [Option.some.injEq] at hw
      subst hw
      have hs : nrm ((cx.bufs.get b).size : Int) = (cx.bufs.get b).size :=
        Lemmas.nrm_eq_of_mem ν nrm M hn (hc.size b) hM
      have he := (hidx.2 (Lemmas.Good.of_le ν g (Lemmas.Acc.le_note ν _ _))).1
      simp only [Expr.evalW, Expr.eval, he, BufView.readW, BufView.read, hs]
      congr 1
      apply propext
      constructor <;> rintro ⟨h0, hlt⟩ <;> exact ⟨h0, by omega⟩
    cases τ with
    | int =>
      simp only [exprBound, note]
      refine ⟨Lemmas.Acc.le_trans ν hidx.1 (Lemmas.Acc.le_trans ν (Lemmas.Acc.le_note ν _ _) (Lemmas.Acc.le_note ν _ _)),
        fun g => ⟨key (Lemmas.Good.of_le ν g (Lemmas.Acc.le_note ν _ _)), fun w hw => ?_⟩⟩
      cases hp : c.erange b.idx with
      | none => rw [hp] at hw; simp at hw
      | some p =>
        rw [hp] at hw
        simp only [Option.map_some, Option.some.injEq] at hw
        subst hw
        exact Lemmas.mem_ofPoly ν (hc.eload b p hp _)
    | real => simp only [exprBound]; exact ⟨Lemmas.Acc.le_trans ν hidx.1 (Lemmas.Acc.le_note ν _ _), fun g => ⟨key g, trivial⟩⟩
    | bool => simp only [exprBound]; exact ⟨Lemmas.Acc.le_trans ν hidx.1 (Lemmas.Acc.le_note ν _ _), fun g => ⟨key g, trivial⟩⟩
    | arr n => simp only [exprBound]; exact ⟨Lemmas.Acc.le_trans ν hidx.1 (Lemmas.Acc.le_note ν _ _), fun g => ⟨key g, trivial⟩⟩
    | uint b => simp only [exprBound]; exact ⟨Lemmas.Acc.le_trans ν hidx.1 (Lemmas.Acc.le_note ν _ _), fun g => ⟨key g, trivial⟩⟩
    | iarr s =>
      simp only [exprBound, note]
      refine ⟨Lemmas.Acc.le_trans ν hidx.1 (Lemmas.Acc.le_note ν _ _), fun g => ?_⟩
      obtain ⟨w, hw, _⟩ := Lemmas.Good.of_note ν g
      exact absurd hw (by simp)
  | loadv b n i ih =>
    intro acc
    have hidx := ih acc
    simp only [exprBound]
    refine ⟨Lemmas.Acc.le_trans ν hidx.1 (Lemmas.Acc.le_trans ν (Lemmas.Acc.le_note ν _ _) (Lemmas.Acc.le_note ν _ _)),
      fun g => ⟨?_, trivial⟩⟩
    obtain ⟨ws, hws, hMs⟩ := Lemmas.Good.of_note ν g
    simp only [Option.some.injEq] at hws
    subst hws
    have hs : nrm ((cx.bufs.get b).size : Int) = (cx.bufs.get b).size :=
      Lemmas.nrm_eq_of_mem ν nrm M hn (hc.size b) hMs
    have g1 := Lemmas.Good.of_le ν g (Lemmas.Acc.le_note ν _ _)
    obtain ⟨J, hJ, hMJ⟩ := Lemmas.Good.of_note ν g1
    obtain ⟨he, hv⟩ := hidx.2 (Lemmas.Good.of_le ν g1 (Lemmas.Acc.le_note ν _ _))
    cases ht : (exprBound c ρa i acc).1 with
    | none => rw [ht] at hJ; simp at hJ
    | some t =>
      rw [ht] at hJ
      simp only [Option.map_some, Option.some.injEq] at hJ
      subst hJ
      have hmt := hv t ht
      simp only [BV.ofPoly, Lemmas.Poly.eval_add, Lemmas.Poly.eval_mul, Lemmas.Poly.eval_const] at hMJ
      simp only [Expr.evalW, Expr.eval, he]
      congr 1
      funext k
      have hk : k.val < n := k.isLt
      have hbase : ((n : Int) * Expr.eval cx ρ i).natAbs ≤ n * t.p.eval ν := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ hmt.1
      have e0 : nrm ((n : Int) * Expr.eval cx ρ i) = (n : Int) * Expr.eval cx ρ i := hn _ (by omega)
      have e1 : nrm ((n : Int) * Expr.eval cx ρ i + (k.val : Int)) = (n : Int) * Expr.eval cx ρ i + (k.val : Int) := by
        refine hn _ ?_
        have := Int.natAbs_add_le ((n : Int) * Expr.eval cx ρ i) (k.val : Int)
        rw [Int.natAbs_natCast] at this
        omega
      rw [e0, e1]
      simp only [BufView.readW, BufView.read, hs]
      congr 1
      apply propext
      constructor <;> rintro ⟨h0, hlt⟩ <;> exact ⟨h0, by omega⟩
  | litInt n =>
    intro acc
    simp only [exprBound, note, Expr.evalW, Expr.eval]
    refine ⟨Lemmas.Acc.le_note ν _ _, fun g => ?_⟩
    obtain ⟨w, hw, hM⟩ := Lemmas.Good.of_note ν g
    simp only [Option.some.injEq] at hw
    subst hw
    have hm : BV.Mem ν n (.ofPoly (.const n.natAbs)) := Lemmas.mem_ofPoly ν (by rw [Lemmas.Poly.eval_const])
    exact ⟨Lemmas.nrm_eq_of_mem ν nrm M hn hm hM, fun w' hw' => by simp only [Option.some.injEq] at hw'; exact hw' ▸ hm⟩
  | litNat n => intro acc; simp only [exprBound, Expr.evalW, Expr.eval]; exact ⟨Lemmas.Acc.le_refl ν _, fun _ => ⟨trivial, trivial⟩⟩
  | litSci m s e => intro acc; simp only [exprBound, Expr.evalW, Expr.eval]; exact ⟨Lemmas.Acc.le_refl ν _, fun _ => ⟨trivial, trivial⟩⟩
  | litBool b => intro acc; simp only [exprBound, Expr.evalW, Expr.eval]; exact ⟨Lemmas.Acc.le_refl ν _, fun _ => ⟨trivial, trivial⟩⟩
  | runa op a iha =>
    intro acc
    simp only [exprBound, Expr.evalW, Expr.eval]
    have ha := iha acc
    exact ⟨ha.1, fun g => ⟨by rw [(ha.2 g).1], trivial⟩⟩
  | rbin op a b iha ihb =>
    intro acc
    simp only [exprBound, Expr.evalW, Expr.eval]
    have ha := iha acc
    have hb := ihb (exprBound c ρa a acc).2
    exact ⟨Lemmas.Acc.le_trans ν ha.1 hb.1, fun g => ⟨by rw [(ha.2 (Lemmas.Good.of_le ν g hb.1)).1, (hb.2 g).1], trivial⟩⟩
  | ineg a iha =>
    intro acc
    simp only [exprBound, note, Expr.evalW, Expr.eval]
    have ha := iha acc
    refine ⟨Lemmas.Acc.le_trans ν ha.1 (Lemmas.Acc.le_note ν _ _), fun g => ?_⟩
    obtain ⟨w, hw, hM⟩ := Lemmas.Good.of_note ν g
    obtain ⟨hea, hva⟩ := ha.2 (Lemmas.Good.of_le ν g (Lemmas.Acc.le_note ν _ _))
    have hm := Lemmas.mem_neg ν (hva w hw)
    rw [hea]
    exact ⟨Lemmas.nrm_eq_of_mem ν nrm M hn hm hM, fun w' hw' => Lemmas.mem_neg ν (hva w' hw')⟩
  | ibin op a b iha ihb =>
    intro acc
    simp only [exprBound, note, Expr.evalW, Expr.eval]
    have ha := iha acc
    have hb := ihb (exprBound c ρa a acc).2
    refine ⟨Lemmas.Acc.le_trans ν (Lemmas.Acc.le_trans ν ha.1 hb.1) (Lemmas.Acc.le_note ν _ _), fun g => ?_⟩
    obtain ⟨w, hw, hM⟩ := Lemmas.Good.of_note ν g
    have gb := Lemmas.Good.of_le ν g (Lemmas.Acc.le_note ν _ _)
    obtain ⟨hea, hva⟩ := ha.2 (Lemmas.Good.of_le ν gb hb.1)
    obtain ⟨heb, hvb⟩ := hb.2 gb
    cases hra : (exprBound c ρa a acc).1 with
    | none => rw [hra] at hw; simp [lift2] at hw
    | some va =>
      cases hrb : (exprBound c ρa b (exprBound c ρa a acc).2).1 with
      | none => rw [hra, hrb] at hw; simp [lift2] at hw
      | some vb =>
        rw [hra, hrb] at hw
        simp only [lift2, Option.some.injEq] at hw
        subst hw
        have hm := Lemmas.mem_ibin ν op (hva va hra) (hvb vb hrb)
        rw [hea, heb]
        refine ⟨Lemmas.nrm_eq_of_mem ν nrm M hn hm hM, fun w' hw' => ?_⟩
        simp only [lift2, Option.some.injEq] at hw'
        exact hw' ▸ hm
  | rcmp op a b iha ihb =>
    intro acc
    simp only [exprBound, Expr.evalW, Expr.eval]
    have ha := iha acc
    have hb := ihb (exprBound c ρa a acc).2
    exact ⟨Lemmas.Acc.le_trans ν ha.1 hb.1, fun g => ⟨by rw [(ha.2 (Lemmas.Good.of_le ν g hb.1)).1, (hb.2 g).1], trivial⟩⟩
  | icmp op a b iha ihb =>
    intro acc
    simp only [exprBound, Expr.evalW, Expr.eval]
    have ha := iha acc
    have hb := ihb (exprBound c ρa a acc).2
    exact ⟨Lemmas.Acc.le_trans ν ha.1 hb.1, fun g => ⟨by rw [(ha.2 (Lemmas.Good.of_le ν g hb.1)).1, (hb.2 g).1], trivial⟩⟩
  | not a iha =>
    intro acc
    simp only [exprBound, Expr.evalW, Expr.eval]
    have ha := iha acc
    exact ⟨ha.1, fun g => ⟨by rw [(ha.2 g).1], trivial⟩⟩
  | and a b iha ihb =>
    intro acc
    simp only [exprBound, Expr.evalW, Expr.eval]
    have ha := iha acc
    have hb := ihb (exprBound c ρa a acc).2
    exact ⟨Lemmas.Acc.le_trans ν ha.1 hb.1, fun g => ⟨by rw [(ha.2 (Lemmas.Good.of_le ν g hb.1)).1, (hb.2 g).1], trivial⟩⟩
  | or a b iha ihb =>
    intro acc
    simp only [exprBound, Expr.evalW, Expr.eval]
    have ha := iha acc
    have hb := ihb (exprBound c ρa a acc).2
    exact ⟨Lemmas.Acc.le_trans ν ha.1 hb.1, fun g => ⟨by rw [(ha.2 (Lemmas.Good.of_le ν g hb.1)).1, (hb.2 g).1], trivial⟩⟩
  | @select τ k a b ihk iha ihb =>
    intro acc
    have hk := ihk acc
    have ha := iha (exprBound c ρa k acc).2
    have hb := ihb (exprBound c ρa a (exprBound c ρa k acc).2).2
    have hle : acc.le ν (exprBound c ρa b (exprBound c ρa a (exprBound c ρa k acc).2).2).2 :=
      Lemmas.Acc.le_trans ν (Lemmas.Acc.le_trans ν hk.1 ha.1) hb.1
    have heq : Good ν M (exprBound c ρa b (exprBound c ρa a (exprBound c ρa k acc).2).2).2 →
        Expr.evalW nrm cx ρ (.select k a b) = Expr.eval cx ρ (.select k a b) := by
      intro g
      have ga := Lemmas.Good.of_le ν g hb.1
      simp only [Expr.evalW, Expr.eval, (hk.2 (Lemmas.Good.of_le ν ga ha.1)).1, (ha.2 ga).1, (hb.2 g).1]
    cases τ with
    | int =>
      simp only [exprBound, note]
      refine ⟨Lemmas.Acc.le_trans ν hle (Lemmas.Acc.le_note ν _ _), fun g => ?_⟩
      have gb := Lemmas.Good.of_le ν g (Lemmas.Acc.le_note ν _ _)
      refine ⟨heq gb, fun w hw => ?_⟩
      have hva := (ha.2 (Lemmas.Good.of_le ν gb hb.1)).2
      have hvb := (hb.2 gb).2
      cases hra : (exprBound c ρa a (exprBound c ρa k acc).2).1 with
      | none => rw [hra] at hw; simp [lift2] at hw
      | some va =>
        cases hrb : (exprBound c ρa b (exprBound c ρa a (exprBound c ρa k acc).2).2).1 with
        | none => rw [hra, hrb] at hw; simp [lift2] at hw
        | some vb =>
          rw [hra, hrb] at hw
          simp only [lift2, Option.some.injEq] at hw
          subst hw
          simp only [Expr.eval]
          cases Expr.eval cx ρ k
          · exact Lemmas.mem_join_right ν (hvb vb hrb)
          · exact Lemmas.mem_join_left ν (hva va hra)
    | real => simp only [exprBound]; exact ⟨hle, fun g => ⟨heq g, trivial⟩⟩
    | bool => simp only [exprBound]; exact ⟨hle, fun g => ⟨heq g, trivial⟩⟩
    | arr n => simp only [exprBound]; exact ⟨hle, fun g => ⟨heq g, trivial⟩⟩
    | uint b => simp only [exprBound]; exact ⟨hle, fun g => ⟨heq g, trivial⟩⟩
    | iarr s =>
      simp only [exprBound, note]
      refine ⟨Lemmas.Acc.le_trans ν hle (Lemmas.Acc.le_note ν _ _), fun g => ?_⟩
      obtain ⟨w, hw, _⟩ := Lemmas.Good.of_note ν g
      exact absurd hw (by simp)
  | toReal a iha =>
    intro acc
    simp only [exprBound, Expr.evalW, Expr.eval]
    have ha := iha acc
    exact ⟨ha.1, fun g => ⟨by rw [(ha.2 g).1], trivial⟩⟩
  | vofFn f ih =>
    intro acc
    simp only [exprBound, Expr.evalW, Expr.eval]
    have hf := Lemmas.fold_sound ν c cx nrm M ρa ρ f (fun j acc => ⟨(ih j acc).1, fun g => ((ih j acc).2 g).1⟩)
      (List.finRange _) acc
    refine ⟨hf.1, fun g => ⟨?_, trivial⟩⟩
    congr 1
    funext j
    exact hf.2 g j (List.mem_finRange j)
  | @call args ret f xs ih =>
    intro acc
    have hf := Lemmas.fold_sound ν c cx nrm M ρa ρ xs (fun j acc => ⟨(ih j acc).1, fun g => ((ih j acc).2 g).1⟩)
      (List.finRange _) acc
    have heq : Good ν M ((List.finRange _).foldl (fun acc j => (exprBound c ρa (xs j) acc).2) acc) →
        Expr.evalW nrm cx ρ (.call f xs) = Expr.eval cx ρ (.call f xs) := by
      intro g
      simp only [Expr.evalW, Expr.eval]
      congr 2
      funext j
      exact hf.2 g j (List.mem_finRange j)
    cases ret with
    | int =>
      simp only [exprBound, note]
      refine ⟨Lemmas.Acc.le_trans ν hf.1 (Lemmas.Acc.le_note ν _ _), fun g =>
        ⟨heq (Lemmas.Good.of_le ν g (Lemmas.Acc.le_note ν _ _)), fun w hw => ?_⟩⟩
      -- the range rule of the primitive, with nothing known of the arguments
      unfold callBound at hw
      have hs := f.range_sound (R := R) (fun j => (xs j).eval cx ρ) (fun _ => none)
        (fun j => Range.Lemmas.InR.none _ _)
      cases hr : f.range (fun _ => none) with
      | none => rw [hr] at hw; simp at hw
      | some i =>
        rw [hr] at hw hs
        simp only [Option.map_some, Option.some.injEq] at hw
        subst hw
        have hs' : i.lo ≤ (Expr.eval cx ρ (.call f xs) : Int) ∧ (Expr.eval cx ρ (.call f xs) : Int) ≤ i.hi := hs
        refine Lemmas.mem_ofPoly ν ?_
        rw [Lemmas.Poly.eval_const]
        have key : ∀ x : Int, i.lo ≤ x → x ≤ i.hi → x.natAbs ≤ i.mag := by
          intro x h1 h2; unfold Range.Itv.mag; omega
        exact key _ hs'.1 hs'.2
    | iarr s =>
      simp only [exprBound, note]
      refine ⟨Lemmas.Acc.le_trans ν hf.1 (Lemmas.Acc.le_note ν _ _), fun g => ?_⟩
      obtain ⟨w, hw, _⟩ := Lemmas.Good.of_note ν g
      exact absurd hw (by simp)
    | real => simp only [exprBound]; exact ⟨hf.1, fun g => ⟨heq g, trivial⟩⟩
    | bool => simp only [exprBound]; exact ⟨hf.1, fun g => ⟨heq g, trivial⟩⟩
    | arr n => simp only [exprBound]; exact ⟨hf.1, fun g => ⟨heq g, trivial⟩⟩
    | uint b => simp only [exprBound]; exact ⟨hf.1, fun g => ⟨heq g, trivial⟩⟩
  | vconst a iha =>
    intro acc
    simp only [exprBound, Expr.evalW, Expr.eval]
    have ha := iha acc
    exact ⟨ha.1, fun g => ⟨by rw [(ha.2 g).1], trivial⟩⟩
  | vuna op a iha =>
    intro acc
    simp only [exprBound, Expr.evalW, Expr.eval]
    have ha := iha acc
    exact ⟨ha.1, fun g => ⟨by rw [(ha.2 g).1], trivial⟩⟩
  | vbin op a b iha ihb =>
    intro acc
    simp only [exprBound, Expr.evalW, Expr.eval]
    have ha := iha acc
    have hb := ihb (exprBound c ρa a acc).2
    exact ⟨Lemmas.Acc.le_trans ν ha.1 hb.1, fun g => ⟨by rw [(ha.2 (Lemmas.Good.of_le ν g hb.1)).1, (hb.2 g).1], trivial⟩⟩
  | comp a k iha ihk =>
    intro acc
    simp only [exprBound, Expr.evalW, Expr.eval]
    have ha := iha acc
    have hk := ihk (exprBound c ρa a acc).2
    exact ⟨Lemmas.Acc.le_trans ν ha.1 hk.1, fun g => ⟨by rw [(ha.2 (Lemmas.Good.of_le ν g hk.1)).1, (hk.2 g).1], trivial⟩⟩
  | dot a b iha ihb =>
    intro acc
    simp only [exprBound, Expr.evalW, Expr.eval]
    have ha := iha acc
    have hb := ihb (exprBound c ρa a acc).2
    exact ⟨Lemmas.Acc.le_trans ν ha.1 hb.1, fun g => ⟨by rw [(ha.2 (Lemmas.Good.of_le ν g hb.1)).1, (hb.2 g).1], trivial⟩⟩

end Expr

/-! ### The accumulator only grows -/

section Le

variable {S : Sig} (c : Launch)

/-- The accumulator only grows along the fold over the arguments of a call or the components of a vector. -/
theorem Lemmas.fold_le {Γ : List Ty} {n : Nat} {τs : Fin n → Ty} (ρa : AEnv) (f : (j : Fin n) → Expr S Γ (τs j))
    (ih : ∀ (j : Fin n) (acc : Acc), acc.le ν (exprBound c ρa (f j) acc).2) :
    ∀ (l : List (Fin n)) (acc : Acc), acc.le ν (l.foldl (fun acc j => (exprBound c ρa (f j) acc).2) acc) := by
  intro l
  induction l with
  | nil => intro acc; exact Lemmas.Acc.le_refl ν _
  | cons a l ihl => intro acc; exact Lemmas.Acc.le_trans ν (ih a acc) (ihl _)

/-- The accumulator only grows along an expression. -/
theorem Lemmas.expr_le {Γ : List Ty} (ρa : AEnv) {τ : Ty} (e : Expr S Γ τ) :
    ∀ acc : Acc, acc.le ν (exprBound c ρa e acc).2 := by
  induction e with
  | @var τ v => intro acc; cases τ <;> simp only [exprBound, note] <;> first | exact Lemmas.Acc.le_refl ν _ | exact Lemmas.Acc.le_note ν _ _
  | @param τ v => intro acc; cases τ <;> simp only [exprBound, note] <;> first | exact Lemmas.Acc.le_refl ν _ | exact Lemmas.Acc.le_note ν _ _
  | gid => intro acc; exact Lemmas.Acc.le_note ν _ _
  | len b => intro acc; exact Lemmas.Acc.le_note ν _ _
  | dim b k => intro acc; exact Lemmas.Acc.le_note ν _ _
  | odim k => intro acc; exact Lemmas.Acc.le_note ν _ _
  | gaxis r k => intro acc; exact Lemmas.Acc.le_note ν _ _
  | loadv b n i ih =>
    intro acc
    exact Lemmas.Acc.le_trans ν (ih acc) (Lemmas.Acc.le_trans ν (Lemmas.Acc.le_note ν _ _) (Lemmas.Acc.le_note ν _ _))
  | @load τ b i ih =>
    intro acc
    cases τ <;> simp only [exprBound, note] <;>
      first
        | exact Lemmas.Acc.le_trans ν (ih acc) (Lemmas.Acc.le_note ν _ _)
        | exact Lemmas.Acc.le_trans ν (ih acc) (Lemmas.Acc.le_trans ν (Lemmas.Acc.le_note ν _ _) (Lemmas.Acc.le_note ν _ _))
  | litInt n => intro acc; exact Lemmas.Acc.le_note ν _ _
  | litNat n => intro acc; exact Lemmas.Acc.le_refl ν _
  | litSci m s e => intro acc; exact Lemmas.Acc.le_refl ν _
  | litBool b => intro acc; exact Lemmas.Acc.le_refl ν _
  | runa op a iha => intro acc; exact iha acc
  | rbin op a b iha ihb => intro acc; exact Lemmas.Acc.le_trans ν (iha acc) (ihb _)
  | ineg a iha => intro acc; exact Lemmas.Acc.le_trans ν (iha acc) (Lemmas.Acc.le_note ν _ _)
  | ibin op a b iha ihb => intro acc; exact Lemmas.Acc.le_trans ν (Lemmas.Acc.le_trans ν (iha acc) (ihb _)) (Lemmas.Acc.le_note ν _ _)
  | rcmp op a b iha ihb => intro acc; exact Lemmas.Acc.le_trans ν (iha acc) (ihb _)
  | icmp op a b iha ihb => intro acc; exact Lemmas.Acc.le_trans ν (iha acc) (ihb _)
  | not a iha => intro acc; exact iha acc
  | and a b iha ihb => intro acc; exact Lemmas.Acc.le_trans ν (iha acc) (ihb _)
  | or a b iha ihb => intro acc; exact Lemmas.Acc.le_trans ν (iha acc) (ihb _)
  | @select τ k a b ihk iha ihb =>
    intro acc
    cases τ <;> simp only [exprBound, note] <;>
      first
      | exact Lemmas.Acc.le_trans ν (Lemmas.Acc.le_trans ν (Lemmas.Acc.le_trans ν (ihk acc) (iha _)) (ihb _)) (Lemmas.Acc.le_note ν _ _)
      | exact Lemmas.Acc.le_trans ν (Lemmas.Acc.le_trans ν (ihk acc) (iha _)) (ihb _)
  | toReal a iha => intro acc; exact iha acc
  | vofFn f ih => intro acc; exact Lemmas.fold_le ν c ρa f ih _ acc
  | @call args ret f xs ih =>
    intro acc
    cases ret <;> simp only [exprBound, note] <;>
      first
        | exact Lemmas.fold_le ν c ρa xs ih _ acc
        | exact Lemmas.Acc.le_trans ν (Lemmas.fold_le ν c ρa xs ih _ acc) (Lemmas.Acc.le_note ν _ _)
  | vconst a iha => intro acc; exact iha acc
  | vuna op a iha => intro acc; exact iha acc
  | vbin op a b iha ihb => intro acc; exact Lemmas.Acc.le_trans ν (iha acc) (ihb _)
  | comp a k iha ihk => intro acc; exact Lemmas.Acc.le_trans ν (iha acc) (ihk _)
  | dot a b iha ihb => intro acc; exact Lemmas.Acc.le_trans ν (iha acc) (ihb _)

end Le

end Bound

end NumLean.KernelLang
