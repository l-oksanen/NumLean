/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Relation.Rel
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.IR.MatrixLemmas

/-!
# Proofs: relations and their transposes

The long proofs behind `Relation/RelLemmas.lean`, in the namespace `Rel.Internal`: `Transposed.sum_eq` (the
sum over the forward slots is the sum over the backward slots), `table_transposed` and `TableOk.congr` (a checked
table), `block_transposed` (the block relation).
-/

@[expose] public section

namespace NumLean.KernelLang

namespace Rel

variable {I J : Type}

open Classical in
/-- **The sum over the forward enumeration is the sum over the backward enumeration.** This is the adjoint
identity of every gather through the relation. -/
theorem Internal.Transposed.sum_eq [Fintype I] [Fintype J] {M : Type} [AddCommMonoid M] {r : Rel I J} (h : r.Transposed)
    (φ : I → Nat → J → M) :
    ∑ i, ∑ k ∈ Finset.range (r.fcount i), r.fterm φ i k = ∑ j, ∑ k' ∈ Finset.range (r.bcount j), r.bterm φ j k' := by
  -- both are the sum over the pairs of slots that the backward enumeration links
  have hL : ∀ i, ∀ k ∈ Finset.range (r.fcount i), r.fterm φ i k
      = ∑ j, ∑ k' ∈ Finset.range (r.bcount j), if r.bwd j k' = some (i, k) then φ i k j else 0 := by
    intro i k hk
    have hk := Finset.mem_range.mp hk
    unfold fterm
    cases hf : r.fwd i k with
    | none =>
      symm
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k' hk' => ?_
      rw [ite_eq_right]
      intro hb
      have := (h.sound j k' i k (Finset.mem_range.mp hk') hb).2
      rw [hf] at this
      nomatch this
    | some j₀ =>
      obtain ⟨k₀, hk₀, hb₀⟩ := h.complete i k j₀ hk hf
      symm
      rw [Finset.sum_eq_single j₀, Finset.sum_eq_single k₀, ite_eq_left hb₀]
      · intro k' hk' hne
        rw [ite_eq_right]
        intro hb
        exact hne (h.inj j₀ k' k₀ (i, k) (Finset.mem_range.mp hk') hk₀ hb hb₀)
      · intro hn
        exact absurd (Finset.mem_range.mpr hk₀) hn
      · intro j _ hne
        refine Finset.sum_eq_zero fun k' hk' => ?_
        rw [ite_eq_right]
        intro hb
        have := (h.sound j k' i k (Finset.mem_range.mp hk') hb).2
        rw [hf] at this
        exact hne (Option.some.inj this).symm
      · intro hn
        exact absurd (Finset.mem_univ _) hn
  have hR : ∀ j, ∀ k' ∈ Finset.range (r.bcount j), r.bterm φ j k'
      = ∑ i, ∑ k ∈ Finset.range (r.fcount i), if r.bwd j k' = some (i, k) then φ i k j else 0 := by
    intro j k' hk'
    have hk' := Finset.mem_range.mp hk'
    unfold bterm
    cases hb : r.bwd j k' with
    | none =>
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right]
      exact fun hh => nomatch hh
    | some p =>
      obtain ⟨i₀, k₀⟩ := p
      have hk₀ := (h.sound j k' i₀ k₀ hk' hb).1
      symm
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single k₀, ite_eq_left rfl]
      · intro k _ hne
        rw [ite_eq_right]
        intro hh
        exact hne (Prod.mk.inj (Option.some.inj hh)).2.symm
      · intro hn
        exact absurd (Finset.mem_range.mpr hk₀) hn
      · intro i _ hne
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [ite_eq_right]
        intro hh
        exact hne (Prod.mk.inj (Option.some.inj hh)).1.symm
      · intro hn
        exact absurd (Finset.mem_univ _) hn
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hL i),
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl (hR j)]
  calc ∑ i, ∑ k ∈ Finset.range (r.fcount i), ∑ j, ∑ k' ∈ Finset.range (r.bcount j),
        (if r.bwd j k' = some (i, k) then φ i k j else 0)
      = ∑ p ∈ Finset.univ.sigma fun i => Finset.range (r.fcount i),
          ∑ q ∈ Finset.univ.sigma fun j => Finset.range (r.bcount j),
            (if r.bwd q.1 q.2 = some (p.1, p.2) then φ p.1 p.2 q.1 else 0) := by
        rw [Finset.sum_sigma']
        exact Finset.sum_congr rfl fun p _ => by rw [Finset.sum_sigma']
    _ = ∑ q ∈ Finset.univ.sigma fun j => Finset.range (r.bcount j),
          ∑ p ∈ Finset.univ.sigma fun i => Finset.range (r.fcount i),
            (if r.bwd q.1 q.2 = some (p.1, p.2) then φ p.1 p.2 q.1 else 0) := Finset.sum_comm
    _ = _ := by
        symm
        rw [Finset.sum_sigma']
        exact Finset.sum_congr rfl fun q _ => by rw [Finset.sum_sigma']

/-- **The transposition law of a table that passes the check.** -/
theorem Internal.table_transposed (m s n : Nat) (conn ptr items : Nat → Int) (h : TableOk m s n conn ptr items) :
    (table m s n conn ptr items).Transposed where
  sound j k' i k hk' hb := by
    obtain ⟨⟨hp0, hpm⟩, hc⟩ := h.1 j.val j.isLt k' hk'
    simp only [table] at hb
    rw [dite_eq_left ⟨hp0, hpm⟩, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hs : 0 < s := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpm
    refine ⟨Nat.mod_lt _ hs, ?_⟩
    simp only [table, Nat.mod_lt _ hs, ↓reduceIte, Nat.div_add_mod', hc, dec]
    rw [dite_eq_left ⟨by omega, by have := j.isLt; omega⟩]
    simp
  complete i k j hk hf := by
    have hk : k < s := hk
    have hf : (if k < s then dec n (conn (i.val * s + k)) else none) = some j := hf
    rw [ite_eq_left hk] at hf
    unfold dec at hf
    split at hf
    next hv =>
      obtain ⟨k', hk', hi⟩ := h.2.1 i.val i.isLt k hk hv.1 hv.2
      have hj : (conn (i.val * s + k)).toNat = j.val := by rw [← Option.some.inj hf]
      rw [hj] at hk' hi
      refine ⟨k', hk', ?_⟩
      have hlt : i.val * s + k < s * m := by
        calc i.val * s + k < i.val * s + s := by omega
          _ = s * (i.val + 1) := by ring
          _ ≤ s * m := Nat.mul_le_mul_left _ i.isLt
      simp only [table, hi, Int.toNat_natCast]
      rw [dite_eq_left ⟨Int.natCast_nonneg _, hlt⟩]
      have hs : 0 < s := by omega
      simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
      refine ⟨?_, ?_⟩
      · rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hk, Nat.add_zero]
      · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    next => nomatch hf
  inj j k₁ k₂ p hk₁ hk₂ h₁ h₂ := by
    -- the two items are the same position of `conn`
    have key : items ((ptr j.val).toNat + k₁) = items ((ptr j.val).toNat + k₂) := by
      obtain ⟨⟨a0, am⟩, _⟩ := h.1 j.val j.isLt k₁ hk₁
      obtain ⟨⟨b0, bm⟩, _⟩ := h.1 j.val j.isLt k₂ hk₂
      simp only [table] at h₁ h₂
      rw [dite_eq_left ⟨a0, am⟩] at h₁
      rw [dite_eq_left ⟨b0, bm⟩] at h₂
      have e := h₁.trans h₂.symm
      rw [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at e
      have := Nat.div_add_mod (items ((ptr j.val).toNat + k₁)).toNat s
      have := Nat.div_add_mod (items ((ptr j.val).toNat + k₂)).toNat s
      simp only at e
      have e3 : (items ((ptr j.val).toNat + k₁)).toNat = (items ((ptr j.val).toNat + k₂)).toNat := by
        rw [← Nat.div_add_mod (items ((ptr j.val).toNat + k₁)).toNat s,
          ← Nat.div_add_mod (items ((ptr j.val).toNat + k₂)).toNat s, e.1, e.2]
      omega
    rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exact absurd key.symm (h.2.2.1 j.val j.isLt k₂ hk₂ k₁ hlt)
    · exact heq
    · exact absurd key (h.2.2.1 j.val j.isLt k₁ hk₁ k₂ hgt)

/-- The check looks at `conn` below `s * m`, at `ptr` up to `n` and at the items of the rows: arrays that agree
there pass it together. (The buffers of a kernel read zero beyond their length, the arrays of `Table.rel` read
their defaults.) -/
theorem Internal.TableOk.congr {m s n : Nat} {conn ptr items conn' ptr' items' : Nat → Int}
    (h : TableOk m s n conn ptr items) (hc : ∀ p, p < s * m → conn' p = conn p) (hp : ∀ j, j ≤ n → ptr' j = ptr j)
    (hi : ∀ j, j < n → ∀ k', k' < (ptr (j + 1) - ptr j).toNat →
      items' ((ptr j).toNat + k') = items ((ptr j).toNat + k')) :
    TableOk m s n conn' ptr' items' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj k' hk'
    rw [hp (j + 1) hj, hp j (Nat.le_of_lt hj)] at hk'
    rw [hp j (Nat.le_of_lt hj), hi j hj k' hk']
    obtain ⟨hr, hcn⟩ := h.1 j hj k' hk'
    exact ⟨hr, by rw [hc _ hr.2]; exact hcn⟩
  · intro i hi' k hk h0 hn
    have hlt : i * s + k < s * m := by
      calc i * s + k < i * s + s := by omega
        _ = s * (i + 1) := by ring
        _ ≤ s * m := Nat.mul_le_mul_left _ hi'
    rw [hc _ hlt] at h0 hn ⊢
    obtain ⟨k', hk', e⟩ := h.2.1 i hi' k hk h0 hn
    have hcn : (conn (i * s + k)).toNat < n := by omega
    rw [hp _ hcn, hp _ (Nat.le_of_lt hcn)]
    exact ⟨k', hk', by rw [hi _ hcn k' hk']; exact e⟩
  · intro j hj k₁ hk₁ k₂ hk₂
    rw [hp (j + 1) hj, hp j (Nat.le_of_lt hj)] at hk₁
    rw [hp j (Nat.le_of_lt hj), hi j hj k₁ hk₁, hi j hj k₂ (by omega)]
    exact h.2.2.1 j hj k₁ hk₁ k₂ hk₂
  · intro j hj
    rw [hp j (Nat.le_of_lt hj)]
    exact h.2.2.2 j hj

/-- The block relation is a relation with its transpose. -/
theorem Internal.block_transposed (m s : Nat) : (block m s).Transposed where
  sound j k' i k _ hb := by
    have hpos : 0 < m * s := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hs : 0 < s := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.mul_zero] at hpos
      exact Nat.lt_irrefl _ hpos
    simp only [block, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨Nat.mod_lt _ hs, ?_⟩
    simp only [block, Nat.mod_lt _ hs, ↓reduceDIte, Option.some.injEq]
    exact Fin.ext (Nat.div_add_mod' j.val s)
  complete i k j hk hf := by
    have hk : k < s := hk
    simp only [block, hk, ↓reduceDIte, Option.some.injEq] at hf
    subst hf
    refine ⟨0, Nat.one_pos, ?_⟩
    have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
    have e1 : (i.val * s + k) / s = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hk, Nat.zero_add]
    have e2 : (i.val * s + k) % s = k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    simp only [block, Option.some.injEq, Prod.mk.injEq]
    exact ⟨Fin.ext e1, e2⟩
  inj _ k₁ k₂ _ h1 h2 _ _ := by
    have e1 : k₁ = 0 := Nat.lt_one_iff.mp h1
    have e2 : k₂ = 0 := Nat.lt_one_iff.mp h2
    rw [e1, e2]

end Rel

end NumLean.KernelLang
