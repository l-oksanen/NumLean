module

public import NumLean.Kernel.IR.Subst
public import NumLean.Kernel.IR.Internal.SubstAtLoadsLemmas

/-!
# Proofs: instantiating the locals of an expression, and a tree placed in a launch with given extents

The proofs of the theorems that `IR/SubstLemmas.lean` states about `Expr.inst`, about the buffers that occur
in a renamed, an instantiated and a substituted expression (`Expr.loads`), and about `Subst.atItemOf`
(`Expr.axisStrideOf`, `Expr.gaxisOf`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S S' : Sig}
  {Δ : List Ty}

/-- An instantiated expression computes what the original computes on the locals with the values of the
expressions. -/
theorem Expr.Internal.eval_inst {c : Ctx R S} {Γ Γ' : List Ty} {f : {τ : Ty} → Var Γ τ → Expr S Γ' τ}
    {ρ : Env R Γ} {ρ' : Env R Γ'} (h : ∀ {τ : Ty} (v : Var Γ τ), (f v).eval c ρ' = ρ.get v) {τ : Ty}
    (e : Expr S Γ τ) : (e.inst f).eval c ρ' = e.eval c ρ := by
  induction e <;> simp only [Expr.inst, Expr.eval, *]

/-- The loads of an instantiated expression satisfy `P` when the loads of the original and of the expressions
of the locals do. -/
theorem Expr.Internal.loads_inst {c : Ctx R S} {P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop} {Γ Γ' : List Ty}
    {f : {τ : Ty} → Var Γ τ → Expr S Γ' τ} {ρ : Env R Γ} {ρ' : Env R Γ'}
    (h : ∀ {τ : Ty} (v : Var Γ τ), (f v).eval c ρ' = ρ.get v)
    (hf : ∀ {τ : Ty} (v : Var Γ τ), (f v).Loads P c ρ') {τ : Ty} (e : Expr S Γ τ) :
    e.Loads P c ρ → (e.inst f).Loads P c ρ' := by
  induction e with
  | var v => intro _; exact hf v
  | param _ | gid | len _ | dim _ _ | odim _ | gaxis _ _ | litInt _ | litNat _ | litSci _ _ _ | litBool _ =>
    intro _; trivial
  | load b i ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.inst, Expr.Loads, Expr.Internal.eval_inst h]
    exact ⟨ih hl.1, hl.2⟩
  | loadv b n i ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.inst, Expr.Loads, Expr.Internal.eval_inst h]
    exact ⟨ih hl.1, hl.2⟩
  | runa _ a ih | ineg a ih | not a ih | toReal a ih | vconst a ih | vuna _ a ih =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.inst, Expr.Loads]; exact ih hl
  | rbin _ a b iha ihb | ibin _ a b iha ihb | rcmp _ a b iha ihb | icmp _ a b iha ihb | and a b iha ihb
  | or a b iha ihb | vbin _ a b iha ihb | dot a b iha ihb | comp a b iha ihb =>
    intro hl; simp only [Expr.Loads] at hl; simp only [Expr.inst, Expr.Loads]; exact ⟨iha hl.1, ihb hl.2⟩
  | select k a b ihk iha ihb =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.inst, Expr.Loads]
    exact ⟨ihk hl.1, iha hl.2.1, ihb hl.2.2⟩
  | vofFn g ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.inst, Expr.Loads]
    exact fun j => ih j (hl j)
  | call fn xs ih =>
    intro hl
    simp only [Expr.Loads] at hl
    simp only [Expr.inst, Expr.Loads]
    exact fun j => ih j (hl j)

/-- The buffers that occur in an expression with renamed locals are those of the original. -/
theorem Expr.Internal.loads_rename_eq {Γ Γ' : List Ty} (r : {τ : Ty} → Var Γ τ → Var Γ' τ) {τ : Ty}
    (e : Expr S Γ τ) : (e.rename r).loads = e.loads := by
  induction e <;> simp only [Expr.rename, Expr.loads, *]

/-- A buffer that occurs in an instantiated expression occurs in the original or in the expression of a
local. -/
theorem Expr.Internal.mem_loads_inst {Γ Γ' : List Ty} (f : {τ : Ty} → Var Γ τ → Expr S Γ' τ) (L : List Nat)
    (hf : ∀ {τ : Ty} (v : Var Γ τ), ∀ b ∈ (f v).loads, b ∈ L) {τ : Ty} (e : Expr S Γ τ) :
    ∀ b ∈ (e.inst f).loads, b ∈ e.loads ∨ b ∈ L := by
  induction e with
  | var v => intro b hb; exact Or.inr (hf v b hb)
  | param _ | gid | len _ | dim _ _ | odim _ | gaxis _ _ | litInt _ | litNat _ | litSci _ _ _ | litBool _ =>
    intro b hb; simp only [Expr.inst, Expr.loads, List.not_mem_nil] at hb
  | load b' i ih | loadv b' _ i ih =>
    intro b hb
    simp only [Expr.inst, Expr.loads, List.mem_cons] at hb ⊢
    rcases hb with hb | hb
    · exact Or.inl (Or.inl hb)
    · exact (ih b hb).imp_left Or.inr
  | runa _ a ih | ineg a ih | not a ih | toReal a ih | vconst a ih | vuna _ a ih =>
    intro b hb; exact ih b hb
  | rbin _ x y ihx ihy | ibin _ x y ihx ihy | rcmp _ x y ihx ihy | icmp _ x y ihx ihy | and x y ihx ihy
  | or x y ihx ihy | vbin _ x y ihx ihy | dot x y ihx ihy | comp x y ihx ihy =>
    intro b hb
    simp only [Expr.inst, Expr.loads, List.mem_append] at hb ⊢
    rcases hb with hb | hb
    · exact (ihx b hb).imp_left Or.inl
    · exact (ihy b hb).imp_left Or.inr
  | select k x y ihk ihx ihy =>
    intro b hb
    simp only [Expr.inst, Expr.loads, List.mem_append] at hb ⊢
    rcases hb with (hb | hb) | hb
    · exact (ihk b hb).imp_left fun h => Or.inl (Or.inl h)
    · exact (ihx b hb).imp_left fun h => Or.inl (Or.inr h)
    · exact (ihy b hb).imp_left Or.inr
  | vofFn g ih | call _ g ih =>
    intro b hb
    simp only [Expr.inst, Expr.loads, List.mem_flatMap] at hb ⊢
    obtain ⟨j, hj, hb⟩ := hb
    exact (ih j b hb).imp_left fun h => ⟨j, hj, h⟩

/-- A buffer that occurs in a substituted expression is the renamed one of a buffer of the original, or
occurs in the expression of a parameter: `L` is a list with the first, by position, and the second. -/
theorem Expr.Internal.mem_loads_subst (σ : Subst S S' Δ) (L : List Nat)
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), ∀ b ∈ (σ.param v).loads, b ∈ L) {Γ : List Ty} {τ : Ty}
    (e : Expr S Γ τ) (hbuf : ∀ {τ : Ty} (b : Var S.bufs τ), b.idx ∈ e.loads → (σ.buf b).idx ∈ L) :
    ∀ b ∈ (e.subst σ).loads, b ∈ L := by
  induction e with
  | var _ | gid | len _ | dim _ _ | odim _ | gaxis _ _ | litInt _ | litNat _ | litSci _ _ _ | litBool _ =>
    intro b hb; simp only [Expr.subst, Expr.loads, List.not_mem_nil] at hb
  | param v =>
    intro b hb
    simp only [Expr.subst, Expr.Internal.loads_rename_eq] at hb
    exact hparam v b hb
  | load b' i ih | loadv b' _ i ih =>
    intro b hb
    simp only [Expr.subst, Expr.loads, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hbuf b' List.mem_cons_self
    · exact ih (fun b'' h => hbuf b'' (List.mem_cons_of_mem _ h)) b hb
  | runa _ a ih | ineg a ih | not a ih | toReal a ih | vconst a ih | vuna _ a ih =>
    intro b hb; exact ih hbuf b hb
  | rbin _ x y ihx ihy | ibin _ x y ihx ihy | rcmp _ x y ihx ihy | icmp _ x y ihx ihy | and x y ihx ihy
  | or x y ihx ihy | vbin _ x y ihx ihy | dot x y ihx ihy | comp x y ihx ihy =>
    intro b hb
    simp only [Expr.subst, Expr.loads, List.mem_append] at hb
    rcases hb with hb | hb
    · exact ihx (fun b'' h => hbuf b'' (List.mem_append_left _ h)) b hb
    · exact ihy (fun b'' h => hbuf b'' (List.mem_append_right _ h)) b hb
  | select k x y ihk ihx ihy =>
    intro b hb
    simp only [Expr.subst, Expr.loads, List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact ihk (fun b'' h => hbuf b'' (List.mem_append_left _ (List.mem_append_left _ h))) b hb
    · exact ihx (fun b'' h => hbuf b'' (List.mem_append_left _ (List.mem_append_right _ h))) b hb
    · exact ihy (fun b'' h => hbuf b'' (List.mem_append_right _ h)) b hb
  | vofFn g ih | call _ g ih =>
    intro b hb
    simp only [Expr.subst, Expr.loads, List.mem_flatMap] at hb
    obtain ⟨j, hj, hb⟩ := hb
    exact ih j (fun b'' h => hbuf b'' (List.mem_flatMap.mpr ⟨j, hj, h⟩)) b hb

/-- The value of the stride of an axis of a launch whose extents are expressions. -/
theorem Expr.Internal.eval_axisStrideOf {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (od : Nat → Expr S Γ .int)
    (dims : List Nat) (ho : ∀ k : Nat, (od k).eval c ρ = ((dims.getD k 1 : Nat) : Int)) (r k : Nat) :
    (Expr.axisStrideOf od r k).eval c ρ = ((axisStride dims r k : Nat) : Int) := by
  have key : ∀ (l : List Nat) (acc : Expr S Γ .int) (A : Nat), acc.eval c ρ = (A : Int) →
      (l.foldl (fun acc l => Expr.ibin .mul acc (od l)) acc).eval c ρ
        = ((l.foldl (fun acc l => acc * dims.getD l 1) A : Nat) : Int) := by
    intro l
    induction l with
    | nil => intro acc A h; exact h
    | cons a l ih =>
      intro acc A h
      refine ih _ _ ?_
      simp only [Expr.eval, IBin.eval, h, ho]
      push_cast
      rfl
  exact key _ _ 1 rfl

/-- The value of `Expr.gaxisOf`: the index along the axis `k` of the item at the position that `g` computes,
in the launch with the extents that `od` computes. -/
theorem Expr.Internal.eval_gaxisOf {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (g : Expr S Γ .int)
    (od : Nat → Expr S Γ .int) (i : Nat) (dims : List Nat) (hg : g.eval c ρ = (i : Int))
    (ho : ∀ k : Nat, (od k).eval c ρ = ((dims.getD k 1 : Nat) : Int)) (r k : Nat) :
    (Expr.gaxisOf g od r k).eval c ρ = ((axisIndex dims i r k : Nat) : Int) := by
  unfold Expr.gaxisOf axisIndex
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left hk]
    simp only [Expr.eval, IBin.eval, hg, Expr.Internal.eval_axisStrideOf c ρ od dims ho]
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
    norm_cast
  · rw [ite_eq_right hk, ite_eq_right hk]
    simp only [Expr.eval, IBin.eval, hg, ho, Expr.Internal.eval_axisStrideOf c ρ od dims ho]
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
    norm_cast

/-- The stride of an axis loads what the extents load. -/
theorem Expr.Internal.loads_axisStrideOf {Γ : List Ty} (P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop)
    (c : Ctx R S) (ρ : Env R Γ) (od : Nat → Expr S Γ .int) (ho : ∀ k : Nat, (od k).Loads P c ρ) (r k : Nat) :
    (Expr.axisStrideOf od r k).Loads P c ρ := by
  have key : ∀ (l : List Nat) (acc : Expr S Γ .int), acc.Loads P c ρ →
      (l.foldl (fun acc l => Expr.ibin .mul acc (od l)) acc).Loads P c ρ := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons a l ih => intro acc h; exact ih _ ⟨h, ho a⟩
  exact key _ _ trivial

/-- `Expr.gaxisOf` loads what the position and the extents load. -/
theorem Expr.Internal.loads_gaxisOf {Γ : List Ty} (P : {σ₁ : Ty} → Var S.bufs σ₁ → Int → Prop) (c : Ctx R S)
    (ρ : Env R Γ) (g : Expr S Γ .int) (od : Nat → Expr S Γ .int) (hg : g.Loads P c ρ)
    (ho : ∀ k : Nat, (od k).Loads P c ρ) (r k : Nat) : (Expr.gaxisOf g od r k).Loads P c ρ := by
  unfold Expr.gaxisOf
  split
  · exact ⟨hg, Expr.Internal.loads_axisStrideOf P c ρ od ho r k⟩
  · exact ⟨⟨hg, Expr.Internal.loads_axisStrideOf P c ρ od ho r k⟩, ho k⟩

/-- A buffer of the second of two tuples of buffers, read in both, is read in the second. -/
theorem Subst.Internal.bufs_get_append_inr {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] :
    ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var Δ τ) (a : Bufs R Γ) (b : Bufs R Δ),
      Bufs.get (Var.inr Γ v) (Bufs.append a b) = Bufs.get v b
  | [], _, _, _, _, _ => rfl
  | _ :: Γ, _, _, v, a, b => Subst.Internal.bufs_get_append_inr Γ v a.2 b

end NumLean.KernelLang
