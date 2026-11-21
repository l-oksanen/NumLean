module

public import NumLean.Kernel.Scatter.AccessPattern
public import NumLean.Kernel.Scatter.Internal.Relation
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.IR.SubstLemmas

/-!
# Access patterns: proofs

The proofs behind `Scatter/AccessPatternLemmas.lean`:

* the arithmetic of the grid shift on row-major positions (`Rel.Internal.shiftOkZ_encN`, `shiftValZ_encN`,
  `shiftFlatN_encN`, `shiftSlot_encN`, and the case of two axes `shiftFlatN_pair`, `shiftSlot_pair`);
* the values and the loads of the building blocks (`Expr.Internal.eval_slotCase`, `eval_shiftOk`,
  `eval_shiftVal`, `loads_slotCase`, `loads_shiftOk`, `loads_shiftVal`);
* `AccessPattern.Internal.identity_computes`, `shiftN_computes`, `shift2_computes`, `table_computes`, and the
  `…_readsOnly` statements;
* `AccessPattern.Internal.computes_relabel`, `block_computes`, `computes_lift`, `readsOnly_lift`: a pattern on
  a renamed relation, the block pattern, a pattern in another signature.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Rel

/-- The remainder of a row-major position by the extent of the last axis is the index along it. -/
theorem Internal.tmod_mul_add (A N x : Nat) (hx : x < N) : ((A * N + x : Nat) : Int).tmod (N : Int) = (x : Int) := by
  rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
  norm_cast
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

/-- The quotient of a row-major position by the extent of the last axis is the position on the other axes. -/
theorem Internal.tdiv_mul_add (A N x : Nat) (hx : x < N) : ((A * N + x : Nat) : Int).tdiv (N : Int) = (A : Int) := by
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
  norm_cast
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

/-- The shifted point exists exactly when the shifted index is inside the extent on every axis. -/
theorem Internal.shiftOkZ_encN : ∀ {d : Nat} (n m : Fin d → Nat) (off : Fin d → Int) (i : (a : Fin d) → Fin (n a)),
    shiftOkZ (fun a => (n a : Int)) (fun a => (m a : Int)) off (encN n i : Int) = true ↔
      ∀ a, 0 ≤ ((i a).val : Int) + off a ∧ ((i a).val : Int) + off a < m a
  | 0, _, _, _, _ => by
    simp only [shiftOkZ, true_iff]
    intro a
    exact a.elim0
  | d + 1, n, m, off, i => by
    have ih := shiftOkZ_encN (fun a => n a.castSucc) (fun a => m a.castSucc) (fun a => off a.castSucc)
      (fun a => i a.castSucc)
    have e1 := Internal.tmod_mul_add (encN (fun a => n a.castSucc) fun a => i a.castSucc) _ _ (i (Fin.last d)).isLt
    have e2 := Internal.tdiv_mul_add (encN (fun a => n a.castSucc) fun a => i a.castSucc) _ _ (i (Fin.last d)).isLt
    simp only [shiftOkZ, encN, Bool.and_eq_true, e1, e2, ih, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ a
      refine Fin.lastCases ?_ (fun a => ?_) a
      · exact ⟨h1, h2⟩
      · exact h3 a
    · intro h
      exact ⟨h (Fin.last d), fun a => h a.castSucc⟩

/-- The position of the shifted point, when it is the point `j`. -/
theorem Internal.shiftValZ_encN : ∀ {d : Nat} (n m : Fin d → Nat) (off : Fin d → Int)
    (i : (a : Fin d) → Fin (n a)) (j : (a : Fin d) → Fin (m a)),
    (∀ a, ((j a).val : Int) = ((i a).val : Int) + off a) →
      shiftValZ (fun a => (n a : Int)) (fun a => (m a : Int)) off (encN n i : Int) = (encN m j : Int)
  | 0, _, _, _, _, _, _ => rfl
  | d + 1, n, m, off, i, j, h => by
    have ih := shiftValZ_encN (fun a => n a.castSucc) (fun a => m a.castSucc) (fun a => off a.castSucc)
      (fun a => i a.castSucc) (fun a => j a.castSucc) (fun a => h a.castSucc)
    have e1 := Internal.tmod_mul_add (encN (fun a => n a.castSucc) fun a => i a.castSucc) _ _ (i (Fin.last d)).isLt
    have e2 := Internal.tdiv_mul_add (encN (fun a => n a.castSucc) fun a => i a.castSucc) _ _ (i (Fin.last d)).isLt
    simp only [shiftValZ, encN, e1, e2, ih, ← h (Fin.last d)]
    push_cast
    rfl

/-- **The grid shift on row-major positions is the grid shift on multi-indices**, encoded. -/
theorem Internal.shiftFlatN_encN {d : Nat} (n m : Fin d → Nat) (off : Fin d → Int) (i : (a : Fin d) → Fin (n a)) :
    shiftFlatN (fun a => (n a : Int)) (fun a => (m a : Int)) off (encN n i : Int)
      = encSrc (encN m) (shiftAxes m off fun a => (i a).val) := by
  unfold shiftFlatN shiftAxes
  by_cases h : ∀ a, 0 ≤ ((i a).val : Int) + off a ∧ ((i a).val : Int) + off a < m a
  · rw [ite_eq_left ⟨Int.natCast_nonneg _, (Internal.shiftOkZ_encN n m off i).mpr h⟩, dite_eq_left h]
    refine Internal.shiftValZ_encN n m off i _ fun a => ?_
    exact Int.toNat_of_nonneg (h a).1
  · rw [ite_eq_right fun hh => h ((Internal.shiftOkZ_encN n m off i).mp hh.2), dite_eq_right h]
    rfl

/-- **The backward form**: the position in a slot buffer of the shifted point with the slot `k`. -/
theorem Internal.shiftSlot_encN {d : Nat} (n m : Fin d → Nat) (off : Fin d → Int) (i : (a : Fin d) → Fin (n a))
    (s k : Nat) :
    (if 0 ≤ (encN n i : Int) ∧ shiftOkZ (fun a => (n a : Int)) (fun a => (m a : Int)) off (encN n i : Int) = true
      then shiftValZ (fun a => (n a : Int)) (fun a => (m a : Int)) off (encN n i : Int) * (s : Int) + (k : Int)
      else -1)
      = encSlot (encN m) s ((shiftAxes m off fun a => (i a).val).map fun j => (j, k)) := by
  unfold shiftAxes
  by_cases h : ∀ a, 0 ≤ ((i a).val : Int) + off a ∧ ((i a).val : Int) + off a < m a
  · rw [ite_eq_left ⟨Int.natCast_nonneg _, (Internal.shiftOkZ_encN n m off i).mpr h⟩, dite_eq_left h]
    simp only [Option.map_some, encSlot]
    rw [Internal.shiftValZ_encN n m off i (fun a => ⟨(((i a).val : Int) + off a).toNat, by have := h a; omega⟩)
      fun a => Int.toNat_of_nonneg (h a).1]
    push_cast
    rfl
  · rw [ite_eq_right fun hh => h ((Internal.shiftOkZ_encN n m off i).mp hh.2), dite_eq_right h]
    rfl

/-- The extent or offset of the last of two axes. -/
theorem Internal.pair2_last {α : Sort u} (y x : α) : AccessPattern.pair2 y x (Fin.last 1) = x := rfl

/-- The extent or offset of the first of two axes. -/
theorem Internal.pair2_first {α : Sort u} (y x : α) : AccessPattern.pair2 y x (Fin.last 0).castSucc = y := rfl

/-- The grid shift on row-major positions with two axes, unfolded. -/
theorem Internal.shiftOkZ_pair (ny nx my mx dy dx g : Int) :
    shiftOkZ (AccessPattern.pair2 ny nx) (AccessPattern.pair2 my mx) (AccessPattern.pair2 dy dx) g
      = ((decide (0 ≤ g.tmod nx + dx) && decide (g.tmod nx + dx < mx)) &&
          ((decide (0 ≤ (g.tdiv nx).tmod ny + dy) && decide ((g.tdiv nx).tmod ny + dy < my)) && true)) := rfl

/-- The position of the shifted point with two axes, unfolded. -/
theorem Internal.shiftValZ_pair (ny nx my mx dy dx g : Int) :
    shiftValZ (AccessPattern.pair2 ny nx) (AccessPattern.pair2 my mx) (AccessPattern.pair2 dy dx) g
      = (0 * my + ((g.tdiv nx).tmod ny + dy)) * mx + (g.tmod nx + dx) := rfl

/-- The shifted point of a grid with two axes exists when both indices are inside, and then its position is the
row-major position of the point. -/
theorem Internal.shift_pair (ny nx my mx : Nat) (dy dx : Int) (i : Fin ny × Fin nx) :
    (shiftOkZ (AccessPattern.pair2 (ny : Int) (nx : Int)) (AccessPattern.pair2 (my : Int) (mx : Int))
        (AccessPattern.pair2 dy dx) (encPt nx i : Int) = true ↔
      (0 ≤ (i.1.val : Int) + dy ∧ (i.1.val : Int) + dy < my) ∧ (0 ≤ (i.2.val : Int) + dx ∧ (i.2.val : Int) + dx < mx)) ∧
    shiftValZ (AccessPattern.pair2 (ny : Int) (nx : Int)) (AccessPattern.pair2 (my : Int) (mx : Int))
        (AccessPattern.pair2 dy dx) (encPt nx i : Int)
      = ((i.1.val : Int) + dy) * mx + ((i.2.val : Int) + dx) := by
  have e1 := Internal.tmod_mul_add i.1.val nx i.2.val i.2.isLt
  have e2 := Internal.tdiv_mul_add i.1.val nx i.2.val i.2.isLt
  have e3 : (i.1.val : Int).tmod (ny : Int) = (i.1.val : Int) := by
    rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast i.1.isLt)
  rw [Internal.shiftOkZ_pair, Internal.shiftValZ_pair]
  simp only [encPt, e1, e2, e3, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Int.zero_mul, Int.zero_add]
  exact ⟨⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩, trivial⟩

/-- **The grid shift on row-major positions, two axes, is the grid shift on points**, encoded. -/
theorem Internal.shiftFlatN_pair (ny nx my mx : Nat) (dy dx : Int) (i : Fin ny × Fin nx) :
    shiftFlatN (AccessPattern.pair2 (ny : Int) (nx : Int)) (AccessPattern.pair2 (my : Int) (mx : Int))
        (AccessPattern.pair2 dy dx) (encPt nx i : Int)
      = encSrc (encPt mx) (shiftPt my mx dy dx i.1.val i.2.val) := by
  obtain ⟨hok, hval⟩ := Internal.shift_pair ny nx my mx dy dx i
  unfold shiftFlatN shiftPt shift1
  by_cases hy : 0 ≤ (i.1.val : Int) + dy ∧ (i.1.val : Int) + dy < my
  · by_cases hx : 0 ≤ (i.2.val : Int) + dx ∧ (i.2.val : Int) + dx < mx
    · rw [ite_eq_left ⟨Int.natCast_nonneg _, hok.mpr ⟨hy, hx⟩⟩, hval, dite_eq_left hy, dite_eq_left hx]
      simp only [Option.bind_some, Option.map_some, encSrc, encPt]
      push_cast
      rw [Int.toNat_of_nonneg hy.1, Int.toNat_of_nonneg hx.1]
    · rw [ite_eq_right fun h => hx (hok.mp h.2).2, dite_eq_left hy, dite_eq_right hx]
      rfl
  · rw [ite_eq_right fun h => hy (hok.mp h.2).1, dite_eq_right hy]
    rfl

/-- **The backward form, two axes**: the position in a slot buffer of the shifted point with the slot `k`. -/
theorem Internal.shiftSlot_pair (ny nx my mx : Nat) (dy dx : Int) (i : Fin ny × Fin nx) (s k : Nat) :
    (if 0 ≤ (encPt nx i : Int) ∧
        shiftOkZ (AccessPattern.pair2 (ny : Int) (nx : Int)) (AccessPattern.pair2 (my : Int) (mx : Int))
          (AccessPattern.pair2 dy dx) (encPt nx i : Int) = true
      then shiftValZ (AccessPattern.pair2 (ny : Int) (nx : Int)) (AccessPattern.pair2 (my : Int) (mx : Int))
          (AccessPattern.pair2 dy dx) (encPt nx i : Int) * (s : Int) + (k : Int)
      else -1)
      = encSlot (encPt mx) s ((shiftPt my mx dy dx i.1.val i.2.val).map fun j => (j, k)) := by
  obtain ⟨hok, hval⟩ := Internal.shift_pair ny nx my mx dy dx i
  unfold shiftPt shift1
  by_cases hy : 0 ≤ (i.1.val : Int) + dy ∧ (i.1.val : Int) + dy < my
  · by_cases hx : 0 ≤ (i.2.val : Int) + dx ∧ (i.2.val : Int) + dx < mx
    · rw [ite_eq_left ⟨Int.natCast_nonneg _, hok.mpr ⟨hy, hx⟩⟩, hval, dite_eq_left hy, dite_eq_left hx]
      simp only [Option.bind_some, Option.map_some, encSlot, encPt]
      push_cast
      rw [Int.toNat_of_nonneg hy.1, Int.toNat_of_nonneg hx.1]
    · rw [ite_eq_right fun h => hx (hok.mp h.2).2, dite_eq_left hy, dite_eq_right hx]
      rfl
  · rw [ite_eq_right fun h => hy (hok.mp h.2).1, dite_eq_right hy]
    rfl

/-- The selection of an entry of a connectivity: the entry when it is a source, else `-1`. -/
theorem Internal.encSrc_dec (n : Nat) (v : Int) :
    (bif decide (0 ≤ v) && decide (v < (n : Int)) then v else -1) = encSrc Fin.val (dec n v) := by
  unfold dec
  by_cases hv : 0 ≤ v ∧ v < n
  · rw [dite_eq_left hv]
    simp only [hv.1, hv.2, decide_true, Bool.and_self, Bool.cond_true, encSrc]
    exact (Int.toNat_of_nonneg hv.1).symm
  · rw [dite_eq_right hv]
    have : (decide (0 ≤ v) && decide (v < (n : Int))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    rw [this]
    rfl

/-- The selection of an item of the transpose of a table: the item when it is a position of the table, else
`-1`. -/
theorem Internal.encSlot_item (s m : Nat) (v : Int) :
    (bif decide (0 ≤ v) && decide (v < ((s * m : Nat) : Int)) then v else -1)
      = encSlot Fin.val s (if h : 0 ≤ v ∧ v.toNat < s * m then
          some ((⟨v.toNat / s, Nat.div_lt_of_lt_mul h.2⟩ : Fin m), v.toNat % s) else none) := by
  by_cases hv : 0 ≤ v ∧ v.toNat < s * m
  · rw [dite_eq_left hv]
    have hv' : v < ((s * m : Nat) : Int) := by omega
    simp only [hv.1, hv', decide_true, Bool.and_self, Bool.cond_true, encSlot]
    rw [Nat.div_add_mod']
    exact (Int.toNat_of_nonneg hv.1).symm
  · rw [dite_eq_right hv]
    have : (decide (0 ≤ v) && decide (v < ((s * m : Nat) : Int))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    rw [this]
    rfl

end Rel

/-! ### The building blocks -/

section Blocks

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {Γ : List Ty}

/-- The value chosen by a slot: `f q` when the slot evaluates to `q`. -/
theorem Expr.Internal.eval_slotCase (c : Ctx R S) (ρ : Env R Γ) (s : Nat) (f : Fin s → Expr S Γ .int)
    (k : Expr S Γ .int) (q : Fin s) (hk : k.eval c ρ = (q.val : Int)) :
    (Expr.slotCase s f k).eval c ρ = (f q).eval c ρ := by
  have key : ∀ l : List (Fin s), q ∈ l →
      (l.foldr (fun a acc => Expr.select (.icmp .eq k (.litInt (a.val : Int))) (f a) acc) (.litInt 0)).eval c ρ
        = (f q).eval c ρ := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a l ih =>
      intro h
      simp only [List.foldr_cons, Expr.eval, Cmp.evalInt, hk]
      by_cases e : a = q
      · subst e
        simp
      · have hne : ((q.val : Int) == (a.val : Int)) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq, Int.natCast_inj]
          exact fun h' => e (Fin.ext h'.symm)
        rw [hne]
        exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
  exact key _ (List.mem_finRange q)

/-- The value of `Expr.shiftOk`. -/
theorem Expr.Internal.eval_shiftOk (c : Ctx R S) (ρ : Env R Γ) :
    ∀ {d : Nat} (n m off : Fin d → Expr S Γ .int) (g : Expr S Γ .int),
      (Expr.shiftOk n m off g).eval c ρ
        = Rel.shiftOkZ (fun a => (n a).eval c ρ) (fun a => (m a).eval c ρ) (fun a => (off a).eval c ρ) (g.eval c ρ)
  | 0, _, _, _, _ => rfl
  | d + 1, n, m, off, g => by
    simp only [Expr.shiftOk, Rel.shiftOkZ, Expr.eval, IBin.eval, Cmp.evalInt,
      eval_shiftOk c ρ (fun a => n a.castSucc) (fun a => m a.castSucc) (fun a => off a.castSucc)]
    rfl

/-- The value of `Expr.shiftVal`. -/
theorem Expr.Internal.eval_shiftVal (c : Ctx R S) (ρ : Env R Γ) :
    ∀ {d : Nat} (n m off : Fin d → Expr S Γ .int) (g : Expr S Γ .int),
      (Expr.shiftVal n m off g).eval c ρ
        = Rel.shiftValZ (fun a => (n a).eval c ρ) (fun a => (m a).eval c ρ) (fun a => (off a).eval c ρ) (g.eval c ρ)
  | 0, _, _, _, _ => rfl
  | d + 1, n, m, off, g => by
    simp only [Expr.shiftVal, Rel.shiftValZ, Expr.eval, IBin.eval,
      eval_shiftVal c ρ (fun a => n a.castSucc) (fun a => m a.castSucc) (fun a => off a.castSucc)]

/-- The value of `Expr.shiftFlatN`. -/
theorem Expr.Internal.eval_shiftFlatN (c : Ctx R S) (ρ : Env R Γ) {d : Nat} (n m off : Fin d → Expr S Γ .int)
    (g : Expr S Γ .int) :
    (Expr.shiftFlatN n m off g).eval c ρ
      = Rel.shiftFlatN (fun a => (n a).eval c ρ) (fun a => (m a).eval c ρ) (fun a => (off a).eval c ρ)
          (g.eval c ρ) := by
  simp only [Expr.shiftFlatN, Rel.shiftFlatN, Expr.eval, Cmp.evalInt, Expr.Internal.eval_shiftOk,
    Expr.Internal.eval_shiftVal]
  by_cases h : 0 ≤ g.eval c ρ ∧
      Rel.shiftOkZ (fun a => (n a).eval c ρ) (fun a => (m a).eval c ρ) (fun a => (off a).eval c ρ) (g.eval c ρ) = true
  · rw [ite_eq_left h]
    simp [h.1, h.2]
  · rw [ite_eq_right h]
    by_cases h0 : 0 ≤ g.eval c ρ
    · have h1 : Rel.shiftOkZ (fun a => (n a).eval c ρ) (fun a => (m a).eval c ρ) (fun a => (off a).eval c ρ)
          (g.eval c ρ) = false := by
        cases hh : Rel.shiftOkZ (fun a => (n a).eval c ρ) (fun a => (m a).eval c ρ) (fun a => (off a).eval c ρ)
          (g.eval c ρ) with
        | false => rfl
        | true => exact absurd ⟨h0, hh⟩ h
      simp [h1]
    · simp [h0]

/-- The buffers that occur in a value chosen by a slot. -/
theorem Expr.Internal.loads_slotCase (s : Nat) (f : Fin s → Expr S Γ .int) (k : Expr S Γ .int) :
    ∀ b ∈ (Expr.slotCase s f k).loads, b ∈ k.loads ∨ ∃ q, b ∈ (f q).loads := by
  have key : ∀ l : List (Fin s), ∀ b ∈
      (l.foldr (fun a acc => Expr.select (.icmp .eq k (.litInt (a.val : Int))) (f a) acc) (.litInt 0)).loads,
      b ∈ k.loads ∨ ∃ q, b ∈ (f q).loads := by
    intro l
    induction l with
    | nil => intro b hb; cases hb
    | cons a l ih =>
      intro b hb
      simp only [List.foldr_cons, Expr.loads, List.append_nil, List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · exact Or.inl hb
      · exact Or.inr ⟨a, hb⟩
      · exact ih b hb
  exact key _

/-- The buffers that occur in `Expr.shiftOk`. -/
theorem Expr.Internal.loads_shiftOk : ∀ {d : Nat} (n m off : Fin d → Expr S Γ .int) (g : Expr S Γ .int),
    ∀ b ∈ (Expr.shiftOk n m off g).loads,
      b ∈ g.loads ∨ (∃ a, b ∈ (n a).loads) ∨ (∃ a, b ∈ (m a).loads) ∨ ∃ a, b ∈ (off a).loads
  | 0, _, _, _, _ => fun b hb => by cases hb
  | d + 1, n, m, off, g => fun b hb => by
    have ih := loads_shiftOk (fun a => n a.castSucc) (fun a => m a.castSucc) (fun a => off a.castSucc)
      (.ibin .div g (n (Fin.last d))) b
    simp only [Expr.shiftOk, Expr.loads, List.nil_append, List.mem_append] at hb ih
    rcases hb with ((((hb | hb) | hb) | (((hb | hb) | hb) | hb)) | hb)
    · exact Or.inl hb
    · exact Or.inr (Or.inl ⟨_, hb⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨_, hb⟩))
    · exact Or.inl hb
    · exact Or.inr (Or.inl ⟨_, hb⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨_, hb⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨_, hb⟩))
    · rcases ih hb with (h | h) | ⟨a, h⟩ | ⟨a, h⟩ | ⟨a, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨_, h⟩)
      · exact Or.inr (Or.inl ⟨_, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨_, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, h⟩))

/-- The buffers that occur in `Expr.shiftVal`. -/
theorem Expr.Internal.loads_shiftVal : ∀ {d : Nat} (n m off : Fin d → Expr S Γ .int) (g : Expr S Γ .int),
    ∀ b ∈ (Expr.shiftVal n m off g).loads,
      b ∈ g.loads ∨ (∃ a, b ∈ (n a).loads) ∨ (∃ a, b ∈ (m a).loads) ∨ ∃ a, b ∈ (off a).loads
  | 0, _, _, _, _ => fun b hb => by cases hb
  | d + 1, n, m, off, g => fun b hb => by
    have ih := loads_shiftVal (fun a => n a.castSucc) (fun a => m a.castSucc) (fun a => off a.castSucc)
      (.ibin .div g (n (Fin.last d))) b
    simp only [Expr.shiftVal, Expr.loads, List.mem_append] at hb ih
    rcases hb with ((hb | hb) | ((hb | hb) | hb))
    · rcases ih hb with (h | h) | ⟨a, h⟩ | ⟨a, h⟩ | ⟨a, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨_, h⟩)
      · exact Or.inr (Or.inl ⟨_, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨_, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨_, hb⟩))
    · exact Or.inl hb
    · exact Or.inr (Or.inl ⟨_, hb⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨_, hb⟩))

end Blocks

/-! ### The instances -/

namespace AccessPattern

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- The identity pattern computes the identity relation, for every numbering of the items. -/
theorem Internal.identity_computes {I : Type} (encI : I → Nat) (c : Ctx R S) :
    (identity S).Computes (Rel.identity I) encI encI c where
  transposed := Rel.Lemmas.ofSlots_transposed _ _ _ fun _ _ i j => by
    simp only [Option.some.injEq]
    exact eq_comm
  fcount_le _ := Nat.le_refl 1
  eval_fcount _ _ _ _ := rfl
  eval_fwd _ _ _ _ _ hi _ _ := hi
  eval_bcount _ _ _ _ := rfl
  eval_bwd ρ je ke j k' hj _ hlt := by
    have hk : k' = 0 := Nat.lt_one_iff.mp hlt
    subst hk
    show je.eval c ρ = ((encI j * 1 + 0 : Nat) : Int)
    rw [hj, Nat.mul_one, Nat.add_zero]

/-- The grid shift pattern computes `Rel.shiftN`, when the extents and the offsets evaluate to those of the
relation. -/
theorem Internal.shiftN_computes {d : Nat} (nE mE : Fin d → IntExpr S) (s : Nat) (offE : Fin s → Fin d → IntExpr S)
    (n m : Fin d → Nat) (off : Nat → Fin d → Int) (c : Ctx R S)
    (hn : ∀ (a : Fin d) {Γ : List Ty} (ρ : Env R Γ), (nE a (Γ := Γ)).eval c ρ = (n a : Int))
    (hm : ∀ (a : Fin d) {Γ : List Ty} (ρ : Env R Γ), (mE a (Γ := Γ)).eval c ρ = (m a : Int))
    (hoff : ∀ (q : Fin s) (a : Fin d) {Γ : List Ty} (ρ : Env R Γ), (offE q a (Γ := Γ)).eval c ρ = off q.val a) :
    (shiftN nE mE s offE).Computes (Rel.shiftN n m s off) (Rel.encN n) (Rel.encN m) c where
  transposed := Rel.Lemmas.shiftN_transposed n m s off
  fcount_le _ := Nat.le_refl s
  eval_fcount _ _ _ _ := rfl
  eval_fwd {Γ} ρ ie ke i k hi hk hlt := by
    have hlt' : k < s := hlt
    have ho : (fun a : Fin d => (Expr.slotCase s (fun q => offE q a (Γ := Γ)) ke).eval c ρ) = off k := by
      funext a
      rw [Expr.Internal.eval_slotCase c ρ s _ ke ⟨k, hlt'⟩ hk, hoff]
    show (Expr.shiftFlatN (fun a => nE a) (fun a => mE a) (fun a => Expr.slotCase s (fun q => offE q a) ke) ie).eval c ρ
      = Rel.encSrc (Rel.encN m) (Rel.shiftAxes m (off k) fun a => (i a).val)
    rw [Expr.Internal.eval_shiftFlatN, ho, hi, funext fun a => hn a ρ, funext fun a => hm a ρ]
    exact Rel.Internal.shiftFlatN_encN n m (off k) i
  eval_bcount _ _ _ _ := rfl
  eval_bwd {Γ} ρ je ke j k' hj hk hlt := by
    have hlt' : k' < s := hlt
    have ho : (fun a : Fin d => -(Expr.slotCase s (fun q => offE q a (Γ := Γ)) ke).eval c ρ)
        = fun a => -off k' a := by
      funext a
      rw [Expr.Internal.eval_slotCase c ρ s _ ke ⟨k', hlt'⟩ hk, hoff]
    have key := Rel.Internal.shiftSlot_encN m n (fun a => -off k' a) j s k'
    show (Expr.select
        (.and (.icmp .le (.litInt 0) je)
          (Expr.shiftOk (fun a => mE a) (fun a => nE a) (fun a => .ineg (Expr.slotCase s (fun q => offE q a) ke)) je))
        (.ibin .add
          (.ibin .mul
            (Expr.shiftVal (fun a => mE a) (fun a => nE a)
              (fun a => .ineg (Expr.slotCase s (fun q => offE q a) ke)) je)
            (.litInt (s : Int)))
          ke)
        (.litInt (-1))).eval c ρ
      = Rel.encSlot (Rel.encN n) s ((Rel.shiftAxes n (fun a => -off k' a) fun a => (j a).val).map fun i => (i, k'))
    rw [← key]
    simp only [Expr.eval, Cmp.evalInt, IBin.eval, Expr.Internal.eval_shiftOk, Expr.Internal.eval_shiftVal, ho, hj,
      hk, funext fun a => hn a ρ, funext fun a => hm a ρ]
    cases hh : Rel.shiftOkZ (fun a => (m a : Int)) (fun a => (n a : Int)) (fun a => -off k' a) (Rel.encN m j : Int) <;>
      simp

/-- The values of a pair of expressions are the pair of the values. -/
theorem Internal.eval_pair2 (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) (y x : IntExpr S) (vy vx : Int)
    (hy : (y (Γ := Γ)).eval c ρ = vy) (hx : (x (Γ := Γ)).eval c ρ = vx) :
    (fun a : Fin 2 => (pair2 (α := IntExpr S) y x a (Γ := Γ)).eval c ρ) = pair2 vy vx := by
  funext a
  match a with
  | ⟨0, _⟩ => exact hy
  | ⟨1, _⟩ => exact hx

/-- The grid shift pattern with two axes computes `Rel.shift2`, when the extents and the offsets evaluate to
those of the relation. -/
theorem Internal.shift2_computes (nyE nxE myE mxE : IntExpr S) (s : Nat) (dyE dxE : Fin s → IntExpr S)
    (ny nx my mx : Nat) (off : Nat → Int × Int) (c : Ctx R S)
    (hny : ∀ {Γ : List Ty} (ρ : Env R Γ), (nyE (Γ := Γ)).eval c ρ = (ny : Int))
    (hnx : ∀ {Γ : List Ty} (ρ : Env R Γ), (nxE (Γ := Γ)).eval c ρ = (nx : Int))
    (hmy : ∀ {Γ : List Ty} (ρ : Env R Γ), (myE (Γ := Γ)).eval c ρ = (my : Int))
    (hmx : ∀ {Γ : List Ty} (ρ : Env R Γ), (mxE (Γ := Γ)).eval c ρ = (mx : Int))
    (hdy : ∀ (q : Fin s) {Γ : List Ty} (ρ : Env R Γ), (dyE q (Γ := Γ)).eval c ρ = (off q.val).1)
    (hdx : ∀ (q : Fin s) {Γ : List Ty} (ρ : Env R Γ), (dxE q (Γ := Γ)).eval c ρ = (off q.val).2) :
    (shift2 nyE nxE myE mxE s dyE dxE).Computes (Rel.shift2 ny nx my mx s off) (Rel.encPt nx) (Rel.encPt mx) c where
  transposed := Rel.Lemmas.shift2_transposed ny nx my mx s off
  fcount_le _ := Nat.le_refl s
  eval_fcount _ _ _ _ := rfl
  eval_fwd {Γ} ρ ie ke i k hi hk hlt := by
    have hlt' : k < s := hlt
    have ho : (fun a : Fin 2 => (Expr.slotCase s (fun q => pair2 (α := IntExpr S) (dyE q) (dxE q) a (Γ := Γ)) ke).eval c ρ)
        = pair2 (off k).1 (off k).2 := by
      funext a
      rw [Expr.Internal.eval_slotCase c ρ s _ ke ⟨k, hlt'⟩ hk]
      exact congrFun (Internal.eval_pair2 c ρ _ _ _ _ (hdy ⟨k, hlt'⟩ ρ) (hdx ⟨k, hlt'⟩ ρ)) a
    show (Expr.shiftFlatN (fun a => pair2 (α := IntExpr S) nyE nxE a) (fun a => pair2 (α := IntExpr S) myE mxE a)
        (fun a => Expr.slotCase s (fun q => pair2 (α := IntExpr S) (dyE q) (dxE q) a) ke) ie).eval c ρ
      = Rel.encSrc (Rel.encPt mx) (Rel.shiftPt my mx (off k).1 (off k).2 i.1.val i.2.val)
    rw [Expr.Internal.eval_shiftFlatN, ho, hi, Internal.eval_pair2 c ρ _ _ _ _ (hny ρ) (hnx ρ),
      Internal.eval_pair2 c ρ _ _ _ _ (hmy ρ) (hmx ρ)]
    exact Rel.Internal.shiftFlatN_pair ny nx my mx (off k).1 (off k).2 i
  eval_bcount _ _ _ _ := rfl
  eval_bwd {Γ} ρ je ke j k' hj hk hlt := by
    have hlt' : k' < s := hlt
    have ho : (fun a : Fin 2 =>
        -(Expr.slotCase s (fun q => pair2 (α := IntExpr S) (dyE q) (dxE q) a (Γ := Γ)) ke).eval c ρ)
        = pair2 (-(off k').1) (-(off k').2) := by
      funext a
      rw [Expr.Internal.eval_slotCase c ρ s _ ke ⟨k', hlt'⟩ hk,
        congrFun (Internal.eval_pair2 c ρ _ _ _ _ (hdy ⟨k', hlt'⟩ ρ) (hdx ⟨k', hlt'⟩ ρ)) a]
      match a with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    have key := Rel.Internal.shiftSlot_pair my mx ny nx (-(off k').1) (-(off k').2) j s k'
    show (Expr.select
        (.and (.icmp .le (.litInt 0) je)
          (Expr.shiftOk (fun a => pair2 (α := IntExpr S) myE mxE a) (fun a => pair2 (α := IntExpr S) nyE nxE a)
            (fun a => .ineg (Expr.slotCase s (fun q => pair2 (α := IntExpr S) (dyE q) (dxE q) a) ke)) je))
        (.ibin .add
          (.ibin .mul
            (Expr.shiftVal (fun a => pair2 (α := IntExpr S) myE mxE a) (fun a => pair2 (α := IntExpr S) nyE nxE a)
              (fun a => .ineg (Expr.slotCase s (fun q => pair2 (α := IntExpr S) (dyE q) (dxE q) a) ke)) je)
            (.litInt (s : Int)))
          ke)
        (.litInt (-1))).eval c ρ
      = Rel.encSlot (Rel.encPt nx) s
          ((Rel.shiftPt ny nx (-(off k').1) (-(off k').2) j.1.val j.2.val).map fun i => (i, k'))
    rw [← key]
    simp only [Expr.eval, Cmp.evalInt, IBin.eval, Expr.Internal.eval_shiftOk, Expr.Internal.eval_shiftVal, ho, hj,
      hk, Internal.eval_pair2 c ρ _ _ _ _ (hny ρ) (hnx ρ), Internal.eval_pair2 c ρ _ _ _ _ (hmy ρ) (hmx ρ)]
    cases hh : Rel.shiftOkZ (pair2 (my : Int) (mx : Int)) (pair2 (ny : Int) (nx : Int))
        (pair2 (-(off k').1) (-(off k').2)) (Rel.encPt mx j : Int) <;>
      simp

/-- The table pattern computes `Rel.table` of the contents of its three buffers, when they pass the check and
the two numbers evaluate to the numbers of items and of sources. -/
theorem Internal.table_computes (s : Nat) (mE nE : IntExpr S) (conn ptr items : Var S.bufs .int) (m n : Nat)
    (c : Ctx R S)
    (hm : ∀ {Γ : List Ty} (ρ : Env R Γ), (mE (Γ := Γ)).eval c ρ = (m : Int))
    (hn : ∀ {Γ : List Ty} (ρ : Env R Γ), (nE (Γ := Γ)).eval c ρ = (n : Int))
    (hok : Rel.TableOk m s n (fun p => (c.bufs.get conn).read (p : Int)) (fun j => (c.bufs.get ptr).read (j : Int))
      (fun q => (c.bufs.get items).read (q : Int))) :
    (table s mE nE conn ptr items).Computes
      (Rel.table m s n (fun p => (c.bufs.get conn).read (p : Int)) (fun j => (c.bufs.get ptr).read (j : Int))
        (fun q => (c.bufs.get items).read (q : Int))) Fin.val Fin.val c where
  transposed := Rel.Lemmas.table_transposed _ _ _ _ _ _ hok
  fcount_le _ := Nat.le_refl s
  eval_fcount _ _ _ _ := rfl
  eval_fwd {Γ} ρ ie ke i k hi hk hlt := by
    have hlt' : k < s := hlt
    have hidx : ie.eval c ρ * (s : Int) + ke.eval c ρ = ((i.val * s + k : Nat) : Int) := by
      rw [hi, hk]
      push_cast
      rfl
    simp only [table, Expr.eval, IBin.eval, Cmp.evalInt, hidx, hn ρ, Rel.table, hlt', ↓reduceIte]
    exact Rel.Internal.encSrc_dec n _
  eval_bcount {Γ} ρ je j hj := by
    have h1 : (j.val : Int) + 1 = ((j.val + 1 : Nat) : Int) := by
      push_cast
      rfl
    simp only [table, Expr.eval, IBin.eval, hj, h1, Rel.table]
    split
    · next h => rw [Int.toNat_of_nonpos (Int.le_of_lt h)]; rfl
    · next h => exact (Int.toNat_of_nonneg (Int.not_lt.mp h)).symm
  eval_bwd {Γ} ρ je ke j k' hj hk hlt := by
    have hp0 : 0 ≤ (c.bufs.get ptr).read (j.val : Int) := hok.2.2.2 j.val j.isLt
    have hidx : (c.bufs.get ptr).read (je.eval c ρ) + ke.eval c ρ
        = ((((c.bufs.get ptr).read (j.val : Int)).toNat + k' : Nat) : Int) := by
      rw [hj, hk]
      push_cast
      rw [Int.toNat_of_nonneg hp0]
    have hsm : (s : Int) * (m : Int) = ((s * m : Nat) : Int) := by push_cast; rfl
    simp only [table, Expr.eval, IBin.eval, Cmp.evalInt, hidx, hm ρ, Rel.table, hsm]
    exact Rel.Internal.encSlot_item s m _

/-! ### The buffers the instances read -/

/-- The identity pattern reads no buffer. -/
theorem Internal.identity_readsOnly : (identity S).ReadsOnly [] where
  fcount _ _ hb := by cases hb
  fwd _ _ _ hb := Or.inl hb
  bcount _ _ hb := by cases hb
  bwd _ _ _ hb := Or.inl hb

/-- The buffers in the two parts of a grid shift whose extents load nothing and whose offsets load what the slot
loads. -/
theorem Internal.shift_loads {Γ : List Ty} {d : Nat} (nE mE offs : Fin d → Expr S Γ .int) (g k : Expr S Γ .int)
    (hn : ∀ a, (nE a).loads = []) (hm : ∀ a, (mE a).loads = []) (ho : ∀ a, ∀ b ∈ (offs a).loads, b ∈ k.loads)
    (b : Nat) :
    (b ∈ (Expr.shiftOk nE mE offs g).loads → b ∈ g.loads ∨ b ∈ k.loads) ∧
      (b ∈ (Expr.shiftVal nE mE offs g).loads → b ∈ g.loads ∨ b ∈ k.loads) := by
  have fin : b ∈ g.loads ∨ (∃ a, b ∈ (nE a).loads) ∨ (∃ a, b ∈ (mE a).loads) ∨ (∃ a, b ∈ (offs a).loads) →
      b ∈ g.loads ∨ b ∈ k.loads := by
    rintro (h | ⟨a, h⟩ | ⟨a, h⟩ | ⟨a, h⟩)
    · exact Or.inl h
    · rw [hn a] at h; cases h
    · rw [hm a] at h; cases h
    · exact Or.inr (ho a b h)
  exact ⟨fun h => fin (Expr.Internal.loads_shiftOk nE mE offs g b h),
    fun h => fin (Expr.Internal.loads_shiftVal nE mE offs g b h)⟩

/-- The offsets chosen by a slot load what the slot loads, when the offsets load nothing. -/
theorem Internal.slotCase_loads {Γ : List Ty} (s : Nat) (f : Fin s → Expr S Γ .int) (k : Expr S Γ .int)
    (hf : ∀ q, (f q).loads = []) : ∀ b ∈ (Expr.slotCase s f k).loads, b ∈ k.loads := by
  intro b hb
  rcases Expr.Internal.loads_slotCase s f k b hb with h | ⟨q, h⟩
  · exact h
  · rw [hf q] at h; cases h

/-- The grid shift pattern reads no buffer, when its extents and offsets read none. -/
theorem Internal.shiftN_readsOnly {d : Nat} (nE mE : Fin d → IntExpr S) (s : Nat) (offE : Fin s → Fin d → IntExpr S)
    (hn : ∀ (a : Fin d) {Γ : List Ty}, (nE a (Γ := Γ)).loads = [])
    (hm : ∀ (a : Fin d) {Γ : List Ty}, (mE a (Γ := Γ)).loads = [])
    (hoff : ∀ (q : Fin s) (a : Fin d) {Γ : List Ty}, (offE q a (Γ := Γ)).loads = []) :
    (shiftN nE mE s offE).ReadsOnly [] where
  fcount _ _ hb := by cases hb
  fwd {Γ} i k b hb := by
    have aux := Internal.shift_loads (fun a => nE a (Γ := Γ)) (fun a => mE a) (fun a => Expr.slotCase s (fun q => offE q a) k) i k
      (fun a => hn a) (fun a => hm a) (fun a => Internal.slotCase_loads s _ k fun q => hoff q a) b
    simp only [shiftN, Expr.shiftFlatN, Expr.loads, List.nil_append, List.append_nil, List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact Or.inl hb
    · rcases aux.1 hb with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases aux.2 hb with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  bcount _ _ hb := by cases hb
  bwd {Γ} j k b hb := by
    have aux := Internal.shift_loads (fun a => mE a (Γ := Γ)) (fun a => nE a)
      (fun a => .ineg (Expr.slotCase s (fun q => offE q a) k)) j k
      (fun a => hm a) (fun a => hn a) (fun a => Internal.slotCase_loads s _ k fun q => hoff q a) b
    simp only [shiftN, Expr.loads, List.nil_append, List.append_nil, List.mem_append] at hb
    rcases hb with (hb | hb) | hb | hb
    · exact Or.inl hb
    · rcases aux.1 hb with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases aux.2 hb with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl hb)

/-- The grid shift pattern with two axes reads no buffer, when its extents and offsets read none. -/
theorem Internal.shift2_readsOnly (nyE nxE myE mxE : IntExpr S) (s : Nat) (dyE dxE : Fin s → IntExpr S)
    (hny : ∀ {Γ : List Ty}, (nyE (Γ := Γ)).loads = []) (hnx : ∀ {Γ : List Ty}, (nxE (Γ := Γ)).loads = [])
    (hmy : ∀ {Γ : List Ty}, (myE (Γ := Γ)).loads = []) (hmx : ∀ {Γ : List Ty}, (mxE (Γ := Γ)).loads = [])
    (hdy : ∀ (q : Fin s) {Γ : List Ty}, (dyE q (Γ := Γ)).loads = [])
    (hdx : ∀ (q : Fin s) {Γ : List Ty}, (dxE q (Γ := Γ)).loads = []) :
    (shift2 nyE nxE myE mxE s dyE dxE).ReadsOnly [] :=
  Internal.shiftN_readsOnly _ _ s _
    (fun a {Γ} => by
      match a with
      | ⟨0, _⟩ => exact hny (Γ := Γ)
      | ⟨1, _⟩ => exact hnx (Γ := Γ))
    (fun a {Γ} => by
      match a with
      | ⟨0, _⟩ => exact hmy (Γ := Γ)
      | ⟨1, _⟩ => exact hmx (Γ := Γ))
    (fun q a {Γ} => by
      match a with
      | ⟨0, _⟩ => exact hdy q (Γ := Γ)
      | ⟨1, _⟩ => exact hdx q (Γ := Γ))

/-- The table pattern reads its three buffers only, when the two numbers read none. -/
theorem Internal.table_readsOnly (s : Nat) (mE nE : IntExpr S) (conn ptr items : Var S.bufs .int)
    (hm : ∀ {Γ : List Ty}, (mE (Γ := Γ)).loads = []) (hn : ∀ {Γ : List Ty}, (nE (Γ := Γ)).loads = []) :
    (table s mE nE conn ptr items).ReadsOnly [conn.idx, ptr.idx, items.idx] where
  fcount _ _ hb := by cases hb
  fwd i k b hb := by
    simp only [table, Expr.loads, hn, List.nil_append, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hb ⊢
    tauto
  bcount j b hb := by
    simp only [table, Expr.loads, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hb ⊢
    tauto
  bwd j k b hb := by
    simp only [table, Expr.loads, hm, List.nil_append, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hb ⊢
    tauto

/-! ### Renamed relations, the block, another signature -/

/-- A pattern that computes a relation computes the renamed relation, with the numberings composed. -/
theorem Internal.computes_relabel {I J I' J' : Type} {p : AccessPattern S} {r : KernelLang.Rel I' J'}
    {encI' : I' → Nat} {encJ' : J' → Nat} {c : Ctx R S} (h : p.Computes r encI' encJ' c) (eI : I ≃ I')
    (eJ : J ≃ J') (encI : I → Nat) (encJ : J → Nat) (hI : ∀ i, encI i = encI' (eI i))
    (hJ : ∀ j, encJ j = encJ' (eJ j)) : p.Computes (r.relabel eI eJ) encI encJ c where
  transposed := Rel.Lemmas.relabel_transposed h.transposed eI eJ
  fcount_le i := h.fcount_le (eI i)
  eval_fcount ρ ie i hi := h.eval_fcount ρ ie (eI i) (by rw [hi, hI])
  eval_fwd ρ ie ke i k hi hk hlt := by
    rw [h.eval_fwd ρ ie ke (eI i) k (by rw [hi, hI]) hk hlt]
    show Rel.encSrc encJ' (r.fwd (eI i) k) = Rel.encSrc encJ ((r.fwd (eI i) k).map eJ.symm)
    cases r.fwd (eI i) k with
    | none => rfl
    | some j => simp [Rel.encSrc, hJ]
  eval_bcount ρ je j hj := h.eval_bcount ρ je (eJ j) (by rw [hj, hJ])
  eval_bwd ρ je ke j k' hj hk hlt := by
    rw [h.eval_bwd ρ je ke (eJ j) k' (by rw [hj, hJ]) hk hlt]
    show Rel.encSlot encI' p.slots (r.bwd (eJ j) k')
      = Rel.encSlot encI p.slots ((r.bwd (eJ j) k').map fun q => (eI.symm q.1, q.2))
    cases r.bwd (eJ j) k' with
    | none => rfl
    | some q => simp [Rel.encSlot, hI]

/-- The block pattern computes the block relation. -/
theorem Internal.block_computes (m s : Nat) (c : Ctx R S) :
    (block S s).Computes (Rel.block m s) Fin.val Fin.val c where
  transposed := Rel.Lemmas.block_transposed m s
  fcount_le _ := Nat.le_refl _
  eval_fcount _ _ _ _ := rfl
  eval_fwd ρ ie ke i k hi hk hlt := by
    have hlt' : k < s := hlt
    show ie.eval c ρ * (s : Int) + ke.eval c ρ = Rel.encSrc Fin.val ((Rel.block m s).fwd i k)
    simp only [Rel.block, hlt', ↓reduceDIte, Rel.encSrc, hi, hk]
    push_cast
    rfl
  eval_bcount _ _ _ _ := rfl
  eval_bwd ρ je ke j k' hj _ _ := by
    show je.eval c ρ = Rel.encSlot Fin.val s ((Rel.block m s).bwd j k')
    simp only [Rel.block, Rel.encSlot, hj]
    exact_mod_cast (Nat.div_add_mod' j.val s).symm

/-- The value of the one argument. -/
theorem Internal.eval_arg1 {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (i : Expr S Γ .int) :
    ∀ {τ : Ty} (v : Var [.int] τ), (arg1 i v).eval c ρ = Env.get v ((i.eval c ρ, ()) : Env R [.int])
  | _, .here => rfl

/-- The values of the two arguments. -/
theorem Internal.eval_arg2 {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (i k : Expr S Γ .int) :
    ∀ {τ : Ty} (v : Var [.int, .int] τ),
      (arg2 i k v).eval c ρ = Env.get v ((i.eval c ρ, k.eval c ρ, ()) : Env R [.int, .int])
  | _, .here => rfl
  | _, .there .here => rfl

/-- A pattern in another signature computes, in a context that agrees along the substitution, what the pattern
computes. -/
theorem Internal.computes_lift {I J : Type} {S' : Sig} {p : AccessPattern S} {r : KernelLang.Rel I J}
    {encI : I → Nat} {encJ : J → Nat} {c : Ctx R S} {c' : Ctx R S'} {σ : Subst S S' []}
    (h : p.Computes r encI encJ c) (ha : σ.Agree c c' ()) : (p.lift σ).Computes r encI encJ c' where
  transposed := h.transposed
  fcount_le := h.fcount_le
  eval_fcount ρ ie i hi := by
    show (((p.fcount (Γ := [.int]) (.var .here)).subst σ).inst (arg1 ie)).eval c' ρ = _
    rw [Expr.Lemmas.eval_inst (ρ := ((ie.eval c' ρ, ()) : Env R [.int])) (Internal.eval_arg1 c' ρ ie)]
    have e := Expr.Lemmas.eval_subst ha (Γ := [.int]) (ie.eval c' ρ, ()) (p.fcount (Γ := [.int]) (.var .here))
    exact e.trans
      (h.eval_fcount (Γ := [.int]) (ie.eval c' ρ, ()) (.var .here) i hi)
  eval_fwd ρ ie ke i k hi hk hlt := by
    show (((p.fwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).subst σ).inst (arg2 ie ke)).eval c' ρ = _
    rw [Expr.Lemmas.eval_inst (ρ := ((ie.eval c' ρ, ke.eval c' ρ, ()) : Env R [.int, .int]))
      (Internal.eval_arg2 c' ρ ie ke)]
    have e := Expr.Lemmas.eval_subst ha (Γ := [.int, .int]) (ie.eval c' ρ, ke.eval c' ρ, ())
      (p.fwd (Γ := [.int, .int]) (.var .here) (.var (.there .here)))
    exact e.trans
      (h.eval_fwd (Γ := [.int, .int]) (ie.eval c' ρ, ke.eval c' ρ, ()) (.var .here) (.var (.there .here)) i k hi hk hlt)
  eval_bcount ρ je j hj := by
    show (((p.bcount (Γ := [.int]) (.var .here)).subst σ).inst (arg1 je)).eval c' ρ = _
    rw [Expr.Lemmas.eval_inst (ρ := ((je.eval c' ρ, ()) : Env R [.int])) (Internal.eval_arg1 c' ρ je)]
    have e := Expr.Lemmas.eval_subst ha (Γ := [.int]) (je.eval c' ρ, ()) (p.bcount (Γ := [.int]) (.var .here))
    exact e.trans
      (h.eval_bcount (Γ := [.int]) (je.eval c' ρ, ()) (.var .here) j hj)
  eval_bwd ρ je ke j k' hj hk hlt := by
    show (((p.bwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).subst σ).inst (arg2 je ke)).eval c' ρ = _
    rw [Expr.Lemmas.eval_inst (ρ := ((je.eval c' ρ, ke.eval c' ρ, ()) : Env R [.int, .int]))
      (Internal.eval_arg2 c' ρ je ke)]
    have e := Expr.Lemmas.eval_subst ha (Γ := [.int, .int]) (je.eval c' ρ, ke.eval c' ρ, ())
      (p.bwd (Γ := [.int, .int]) (.var .here) (.var (.there .here)))
    exact e.trans
      (h.eval_bwd (Γ := [.int, .int]) (je.eval c' ρ, ke.eval c' ρ, ()) (.var .here) (.var (.there .here)) j k' hj hk
        hlt)

omit [ROps R] [SmallTensorOps R Rt] in
/-- A pattern in another signature loads from the renamed buffers of the pattern and from the buffers of the
expressions of the parameters only. -/
theorem Internal.readsOnly_lift {S' : Sig} {p : AccessPattern S} {bufs : List Nat} (h : p.ReadsOnly bufs)
    (σ : Subst S S' []) (bufs' : List Nat)
    (hbuf : ∀ {τ : Ty} (b : Var S.bufs τ), b.idx ∈ bufs → (σ.buf b).idx ∈ bufs')
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), ∀ b ∈ (σ.param v).loads, b ∈ bufs') :
    (p.lift σ).ReadsOnly bufs' where
  fcount i b hb := by
    rcases Expr.Lemmas.mem_loads_inst (arg1 i) i.loads (fun v b hb => by
        cases v with
        | here => exact hb
        | there w => nomatch w) _ b hb
      with hb | hb
    · exact Or.inr (Expr.Lemmas.mem_loads_subst σ bufs' hparam _
        (fun b' hb' => hbuf b' ((h.fcount (.var .here) _ hb').resolve_left List.not_mem_nil)) b hb)
    · exact Or.inl hb
  fwd i k b hb := by
    rcases Expr.Lemmas.mem_loads_inst (arg2 i k) (i.loads ++ k.loads) (fun v b hb => by
        cases v with
        | here => exact List.mem_append_left _ hb
        | there w => cases w with
          | here => exact List.mem_append_right _ hb
          | there u => nomatch u) _ b hb with hb | hb
    · refine Or.inr (Or.inr (Expr.Lemmas.mem_loads_subst σ bufs' hparam _ (fun b' hb' => hbuf b' ?_) b hb))
      rcases h.fwd (.var .here) (.var (.there .here)) _ hb' with h1 | h1 | h1
      · exact absurd h1 List.not_mem_nil
      · exact absurd h1 List.not_mem_nil
      · exact h1
    · exact (List.mem_append.mp hb).elim Or.inl fun h' => Or.inr (Or.inl h')
  bcount j b hb := by
    rcases Expr.Lemmas.mem_loads_inst (arg1 j) j.loads (fun v b hb => by
        cases v with
        | here => exact hb
        | there w => nomatch w) _ b hb
      with hb | hb
    · exact Or.inr (Expr.Lemmas.mem_loads_subst σ bufs' hparam _
        (fun b' hb' => hbuf b' ((h.bcount (.var .here) _ hb').resolve_left List.not_mem_nil)) b hb)
    · exact Or.inl hb
  bwd j k b hb := by
    rcases Expr.Lemmas.mem_loads_inst (arg2 j k) (j.loads ++ k.loads) (fun v b hb => by
        cases v with
        | here => exact List.mem_append_left _ hb
        | there w => cases w with
          | here => exact List.mem_append_right _ hb
          | there u => nomatch u) _ b hb with hb | hb
    · refine Or.inr (Or.inr (Expr.Lemmas.mem_loads_subst σ bufs' hparam _ (fun b' hb' => hbuf b' ?_) b hb))
      rcases h.bwd (.var .here) (.var (.there .here)) _ hb' with h1 | h1 | h1
      · exact absurd h1 List.not_mem_nil
      · exact absurd h1 List.not_mem_nil
      · exact h1
    · exact (List.mem_append.mp hb).elim Or.inl fun h' => Or.inr (Or.inl h')

end AccessPattern

end NumLean.KernelLang
