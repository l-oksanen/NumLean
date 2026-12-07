/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ring.Internal.ReduceBound
public import NumLean.Kernel.Lib.Reduce.RealLemmas
public import NumLean.Kernel.Lib.Reduce.RunLemmas
public import NumLean.Rounding.FusedLemmas

/-!
# The invariants of a padded reduction through the lanes and the halving tree

For a scalar with `LawfulRoundingROps` where adding a zero is exact (`AddZeroExact`), and a family of invariants
kept by additions (`AddClosed`: `SumBound`, `DotBound`, `Ring/Internal/ReduceBound.lean`):

* `add_bound`: an addition of the scalar keeps the invariant;
* `accSum_bound`, `laneLoop_bound`: the loop of a lane, `acc := acc + rd (p + i P)` from `0`;
* `fmaSum_dotBound`: a fused lane is a `DotBound` of its count;
* `tree_bound`, `tree_bound_sum`: the halving tree over `2 ^ lg` lanes;
* `lanes_tree_bound`: the tree over the lanes `v, v + L, …` of `n` entries has the invariant of `n` entries;
* `groups_bound`: the launch `sumPartials 1` over the values of `G` groups, each the tree over its lanes of
  `G 2 ^ 8` lanes over `n` entries, has the invariant of `n` entries.
-/

@[expose] public section

namespace NumLean.KernelLang.Reduce.Internal

open NumLean.Tensor NumLean.Rounding NumLean.LawfulRoundingROps

variable {R : Type} [ROps R] [ToReal R] [LawfulRoundingROps R] {P : ℕ → ℝ → ℝ → ℝ → Prop}

/-- An addition of the scalar keeps an invariant of the family. -/
theorem add_bound (h0 : AddZeroExact R) (hP : AddClosed (unitRoundoff R) P) {a b : R} {m₁ m₂ : ℕ}
    {S₁ S₂ T₁ T₂ : ℝ} (hfin : ROps.IsFinite (a + b)) (ha : P m₁ (toReal a) S₁ T₁) (hb : P m₂ (toReal b) S₂ T₂) :
    P (m₁ + m₂) (toReal (a + b)) (S₁ + S₂) (T₁ + T₂) :=
  hP.add ha hb (add_error_le hfin) (h0 a b hfin).1 (h0 a b hfin).2

/-- **The loop `acc := acc + r k` from `0`**: the counts of the terms add. -/
theorem accSum_bound (h0 : AddZeroExact R) (hP : AddClosed (unitRoundoff R) P) (r : ℕ → R) (c : ℕ → ℕ)
    (S T : ℕ → ℝ) : ∀ n : ℕ, (∀ k, k < n → ROps.IsFinite (r k) → P (c k) (toReal (r k)) (S k) (T k)) →
    ROps.IsFinite (accSum 0 r n) →
    P (∑ k ∈ Finset.range n, c k) (toReal (accSum 0 r n)) (∑ k ∈ Finset.range n, S k) (∑ k ∈ Finset.range n, T k)
  | 0, _, _ => by
    simpa [toReal_zero] using hP.zero
  | n + 1, hleaf, hfin => by
    rw [Lemmas.accSum_succ] at hfin ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    obtain ⟨h1, h2⟩ := isFinite_add hfin
    exact add_bound h0 hP hfin (accSum_bound h0 hP r c S T n (fun k hk => hleaf k (by omega)) h1)
      (hleaf n (by omega) h2)

/-- The entries of a lane are below `n`. -/
theorem lane_pos_lt {n PP p k : ℕ} (hp : p < PP) (hk : k < laneCount (n : Int) (PP : Int) (p : Int)) :
    p + k * PP < n := by
  rw [Reduce.Lemmas.laneCount_nat n PP p hp] at hk
  have h2 := Nat.div_mul_le_self (n + PP - 1 - p) PP
  have h3 : (k + 1) * PP ≤ (n + PP - 1 - p) / PP * PP := Nat.mul_le_mul_right _ hk
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

/-- **The loop of a lane**, `acc := acc + rd (p + i P)` from `0` over the entries `p, p + P, …` below `n`: the
counts of the entries add. -/
theorem laneLoop_bound (h0 : AddZeroExact R) (hP : AddClosed (unitRoundoff R) P) (n PP p : ℕ) (hp : p < PP)
    (rd : Int → R) (c : Int → ℕ) (S T : Int → ℝ)
    (hleaf : ∀ e : ℕ, e < n → ROps.IsFinite (rd (e : Int)) → P (c e) (toReal (rd e)) (S e) (T e))
    (hfin : ROps.IsFinite (forLoop 0 (laneCount (n : Int) (PP : Int) (p : Int))
      (fun i acc => acc + rd ((p : Int) + i * (PP : Int))) 0)) :
    P (∑ k ∈ Finset.range (laneCount (n : Int) (PP : Int) (p : Int)), c ((p : Int) + (k : Int) * (PP : Int)))
      (toReal (forLoop 0 (laneCount (n : Int) (PP : Int) (p : Int))
        (fun i acc => acc + rd ((p : Int) + i * (PP : Int))) 0))
      (∑ k ∈ Finset.range (laneCount (n : Int) (PP : Int) (p : Int)), S ((p : Int) + (k : Int) * (PP : Int)))
      (∑ k ∈ Finset.range (laneCount (n : Int) (PP : Int) (p : Int)), T ((p : Int) + (k : Int) * (PP : Int))) := by
  rw [NumLean.KernelLang.Lemmas.forLoop_acc] at hfin ⊢
  simp only [zero_add] at hfin ⊢
  refine accSum_bound h0 hP (fun k => rd ((p : Int) + (k : Int) * (PP : Int)))
    (fun k => c ((p : Int) + (k : Int) * (PP : Int))) (fun k => S ((p : Int) + (k : Int) * (PP : Int)))
    (fun k => T ((p : Int) + (k : Int) * (PP : Int))) _ (fun k hk hf => ?_) hfin
  have e : (p : Int) + (k : Int) * (PP : Int) = ((p + k * PP : ℕ) : Int) := by push_cast; rfl
  simp only [e] at hf ⊢
  exact hleaf _ (lane_pos_lt hp hk) hf

/-- **A fused lane**, `Rounding.fmaSum a b 0 m`, is a `DotBound` of its `m` products. -/
theorem fmaSum_dotBound (a b : ℕ → R) (m : ℕ) (hfin : ROps.IsFinite (Rounding.fmaSum a b 0 m)) :
    DotBound (unitRoundoff R) (underflowBound R) m (toReal (Rounding.fmaSum a b 0 m))
      (∑ k ∈ Finset.range m, toReal (a k) * toReal (b k)) (∑ k ∈ Finset.range m, |toReal (a k) * toReal (b k)|) := by
  refine ⟨?_, Finset.abs_sum_le_sum_abs _ _, fun hv => Rounding.Lemmas.fmaSum_zero_error_le a b m hfin hv⟩
  rintro rfl
  exact ⟨toReal_zero, by simp, by simp⟩

/-- **The halving tree**, after `k` levels at the lane `v`: the counts of the lanes it adds, added by the same
tree. -/
theorem tree_bound (h0 : AddZeroExact R) (hP : AddClosed (unitRoundoff R) P) (lg : ℕ) (f : ℕ → R) (c : ℕ → ℕ)
    (S T : ℕ → ℝ) (hleaf : ∀ v, v < 2 ^ lg → ROps.IsFinite (f v) → P (c v) (toReal (f v)) (S v) (T v)) :
    ∀ (k : ℕ), k ≤ lg → ∀ v, v < 2 ^ (lg - k) → ROps.IsFinite (tree lg f k v) →
      ∃ m : ℕ, (m : ℝ) = tree lg (fun v => (c v : ℝ)) k v ∧
        P m (toReal (tree lg f k v)) (tree lg S k v) (tree lg T k v)
  | 0, _, v, hv, hfin => ⟨c v, rfl, hleaf v (by simpa using hv) hfin⟩
  | k + 1, hk, v, hv, hfin => by
    have hs : lg - (k + 1) = lg - 1 - k := by omega
    have h2 : 2 ^ (lg - k) = 2 * 2 ^ (lg - 1 - k) := by rw [← Nat.pow_succ']; congr 1; omega
    rw [hs] at hv
    have e : ∀ {α : Type} [ROps α] (g : ℕ → α),
        tree lg g (k + 1) v = tree lg g k v + tree lg g k (v + 2 ^ (lg - 1 - k)) := by
      intro α _ g
      show (if v < 2 ^ (lg - 1 - k) then tree lg g k v + tree lg g k (v + 2 ^ (lg - 1 - k)) else tree lg g k v) = _
      rw [ite_eq_left hv]
    rw [e f] at hfin
    obtain ⟨h1, h2'⟩ := isFinite_add hfin
    obtain ⟨m₁, hm₁, b₁⟩ := tree_bound h0 hP lg f c S T hleaf k (by omega) v (by omega) h1
    obtain ⟨m₂, hm₂, b₂⟩ := tree_bound h0 hP lg f c S T hleaf k (by omega) (v + 2 ^ (lg - 1 - k)) (by omega) h2'
    refine ⟨m₁ + m₂, ?_, ?_⟩
    · rw [e (fun v => (c v : ℝ)), ← hm₁, ← hm₂]
      push_cast
      rfl
    · rw [e f, e S, e T]
      exact add_bound h0 hP hfin b₁ b₂

/-- **The halving tree over `2 ^ lg` lanes**: the counts, the exact values and the sums of the lanes add. -/
theorem tree_bound_sum (h0 : AddZeroExact R) (hP : AddClosed (unitRoundoff R) P) (lg : ℕ) (f : ℕ → R) (c : ℕ → ℕ)
    (S T : ℕ → ℝ) (hleaf : ∀ v, v < 2 ^ lg → ROps.IsFinite (f v) → P (c v) (toReal (f v)) (S v) (T v))
    (hfin : ROps.IsFinite (tree lg f lg 0)) :
    P (∑ v ∈ Finset.range (2 ^ lg), c v) (toReal (tree lg f lg 0)) (∑ v ∈ Finset.range (2 ^ lg), S v)
      (∑ v ∈ Finset.range (2 ^ lg), T v) := by
  obtain ⟨m, hm, b⟩ := tree_bound h0 hP lg f c S T hleaf lg (Nat.le_refl _) 0 (by simp) hfin
  rw [Reduce.Lemmas.tree_eq_sum] at hm b
  rw [Reduce.Lemmas.tree_eq_sum] at b
  have : m = ∑ v ∈ Finset.range (2 ^ lg), c v := by
    apply Nat.cast_injective (R := ℝ)
    rw [hm]
    push_cast
    rfl
  rw [← this]
  exact b

/-- The lanes partition the row-major positions, for counts. -/
theorem sum_laneT_nat (c : Int → ℕ) (n PP : ℕ) (hPP : 0 < PP) :
    ∑ p ∈ Finset.range PP, ∑ j ∈ Finset.range (laneCount (n : Int) (PP : Int) (p : Int)),
        c ((p : Int) + (j : Int) * (PP : Int))
      = ∑ i ∈ Finset.range n, c (i : Int) := by
  apply Nat.cast_injective (R := ℝ)
  push_cast
  exact Reduce.Lemmas.sum_laneT (fun z => (c z : ℝ)) n PP hPP

/-- **The tree over the lanes `v, v + L, …` (`L = 2 ^ lg`) of `n` entries**: lanes with the invariant of their
entries give the tree the invariant of the `n` entries. -/
theorem lanes_tree_bound (h0 : AddZeroExact R) (hP : AddClosed (unitRoundoff R) P) (n lg : ℕ) (lane : ℕ → R)
    (c : Int → ℕ) (τS τT : Int → ℝ)
    (hlane : ∀ v, v < 2 ^ lg → ROps.IsFinite (lane v) →
      P (∑ k ∈ Finset.range (laneCount (n : Int) ((2 ^ lg : ℕ) : Int) (v : Int)), c ((v : Int) + (k : Int) * ((2 ^ lg : ℕ) : Int)))
        (toReal (lane v))
        (∑ k ∈ Finset.range (laneCount (n : Int) ((2 ^ lg : ℕ) : Int) (v : Int)), τS ((v : Int) + (k : Int) * ((2 ^ lg : ℕ) : Int)))
        (∑ k ∈ Finset.range (laneCount (n : Int) ((2 ^ lg : ℕ) : Int) (v : Int)), τT ((v : Int) + (k : Int) * ((2 ^ lg : ℕ) : Int))))
    (hfin : ROps.IsFinite (tree lg lane lg 0)) :
    P (∑ i ∈ Finset.range n, c (i : Int)) (toReal (tree lg lane lg 0)) (∑ i ∈ Finset.range n, τS (i : Int))
      (∑ i ∈ Finset.range n, τT (i : Int)) := by
  have key := tree_bound_sum h0 hP lg lane _ _ _ hlane hfin
  rwa [sum_laneT_nat c n (2 ^ lg) (by positivity), Reduce.Lemmas.sum_laneT τS n (2 ^ lg) (by positivity),
    Reduce.Lemmas.sum_laneT τT n (2 ^ lg) (by positivity)] at key

/-- The lanes of `G` groups of `2 ^ 8` lanes partition the row-major positions. -/
theorem sum_groups_lanes (τ : Int → ℝ) (n G : ℕ) (hG : 0 < G) :
    ∑ g ∈ Finset.range G, ∑ v ∈ Finset.range (2 ^ 8),
        ∑ k ∈ Finset.range (laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) ((g * 2 ^ 8 + v : ℕ) : Int)),
          τ (((g * 2 ^ 8 + v : ℕ) : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int))
      = ∑ i ∈ Finset.range n, τ (i : Int) := by
  rw [Reduce.Lemmas.sum_range_mul (fun p => ∑ k ∈ Finset.range (laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int)),
      τ ((p : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int))) (2 ^ 8) G,
    Reduce.Lemmas.sum_laneT τ n (G * 2 ^ 8) (by positivity)]

/-- The lanes of `G` groups of `2 ^ 8` lanes partition the row-major positions, for counts. -/
theorem sum_groups_lanes_nat (c : Int → ℕ) (n G : ℕ) (hG : 0 < G) :
    ∑ g ∈ Finset.range G, ∑ v ∈ Finset.range (2 ^ 8),
        ∑ k ∈ Finset.range (laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) ((g * 2 ^ 8 + v : ℕ) : Int)),
          c (((g * 2 ^ 8 + v : ℕ) : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int))
      = ∑ i ∈ Finset.range n, c (i : Int) := by
  apply Nat.cast_injective (R := ℝ)
  push_cast
  have := sum_groups_lanes (fun z => (c z : ℝ)) n G hG
  push_cast at this
  exact this

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The two launches of a reduction**: `G` groups, each the tree over its `2 ^ 8` lanes of the `G 2 ^ 8` lanes
over `n` entries, then `sumPartials 1` over the values of the groups. Lanes with the invariant of their entries
give the result the invariant of the `n` entries. -/
theorem groups_bound (h0 : AddZeroExact R) (hP : AddClosed (unitRoundoff R) P) {G : ℕ} (hG : 0 < G) (n : ℕ)
    (lane : ℕ → R) (c : Int → ℕ) (τS τT : Int → ℝ)
    (hlane : ∀ p, p < G * 2 ^ 8 → ROps.IsFinite (lane p) →
      P (∑ k ∈ Finset.range (laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int)), c ((p : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int)))
        (toReal (lane p))
        (∑ k ∈ Finset.range (laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int)), τS ((p : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int)))
        (∑ k ∈ Finset.range (laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int)), τT ((p : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int))))
    (part : R^[G]) (hpart : ∀ g : Fin G, part[g] = tree 8 (fun v => lane (g.val * 2 ^ 8 + v)) 8 0)
    (zero1 : R^[1]) (hfin : ROps.IsFinite (sumPartials 1 part zero1)[(0 : Fin 1)]) :
    P (∑ i ∈ Finset.range n, c (i : Int)) (toReal (sumPartials 1 part zero1)[(0 : Fin 1)])
      (∑ i ∈ Finset.range n, τS (i : Int)) (∑ i ∈ Finset.range n, τT (i : Int)) := by
  -- the first launch: the value of a group
  have stage1 : ∀ g : Fin G, ROps.IsFinite part[g] →
      P (∑ v ∈ Finset.range (2 ^ 8),
          ∑ k ∈ Finset.range (laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) ((g.val * 2 ^ 8 + v : ℕ) : Int)),
            c (((g.val * 2 ^ 8 + v : ℕ) : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int)))
        (toReal part[g])
        (∑ v ∈ Finset.range (2 ^ 8),
          ∑ k ∈ Finset.range (laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) ((g.val * 2 ^ 8 + v : ℕ) : Int)),
            τS (((g.val * 2 ^ 8 + v : ℕ) : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int)))
        (∑ v ∈ Finset.range (2 ^ 8),
          ∑ k ∈ Finset.range (laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) ((g.val * 2 ^ 8 + v : ℕ) : Int)),
            τT (((g.val * 2 ^ 8 + v : ℕ) : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int))) := by
    intro g hf
    rw [hpart g] at hf ⊢
    refine tree_bound_sum h0 hP 8 _ _ _ _ (fun v hv hfv => hlane (g.val * 2 ^ 8 + v) ?_ hfv) hf
    have := g.isLt
    have h1 : (g.val + 1) * 2 ^ 8 ≤ G * 2 ^ 8 := Nat.mul_le_mul_right _ (by omega)
    omega
  -- the second launch: one group over the values of the groups
  rw [Reduce.Lemmas.getElem_sumPartials 1 part zero1 0] at hfin ⊢
  have e1 : (((1 * 2 ^ 8 : ℕ)) : Int) = ((2 ^ 8 : ℕ) : Int) := by norm_num
  have e2 : ∀ v : ℕ, (((0 : Fin 1).val : Int)) * 2 ^ 8 + (v : Int) = (v : Int) := fun v => by simp
  simp only [e1, e2] at hfin ⊢
  let c2 : Int → ℕ := fun z => ∑ v ∈ Finset.range (2 ^ 8),
      ∑ k ∈ Finset.range (laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) ((z.toNat * 2 ^ 8 + v : ℕ) : Int)),
        c (((z.toNat * 2 ^ 8 + v : ℕ) : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int))
  let S2 : Int → ℝ := fun z => ∑ v ∈ Finset.range (2 ^ 8),
      ∑ k ∈ Finset.range (laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) ((z.toNat * 2 ^ 8 + v : ℕ) : Int)),
        τS (((z.toNat * 2 ^ 8 + v : ℕ) : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int))
  let T2 : Int → ℝ := fun z => ∑ v ∈ Finset.range (2 ^ 8),
      ∑ k ∈ Finset.range (laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) ((z.toNat * 2 ^ 8 + v : ℕ) : Int)),
        τT (((z.toNat * 2 ^ 8 + v : ℕ) : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int))
  have leaf : ∀ e : ℕ, e < G → ROps.IsFinite ((AnyBuf.ofTensor part).view.read (e : Int)) →
      P (c2 e) (toReal ((AnyBuf.ofTensor part).view.read (e : Int))) (S2 e) (T2 e) := by
    intro e he hfe
    rw [AnyBuf.Lemmas.read_ofTensor part ⟨e, he⟩] at hfe ⊢
    simp only [c2, S2, T2, Int.toNat_natCast]
    exact stage1 ⟨e, he⟩ hfe
  have key := lanes_tree_bound h0 hP G 8
    (fun v => Reduce.laneSum (AnyBuf.ofTensor part).view (G : Int) ((2 ^ 8 : ℕ) : Int) (v : Int)) c2 S2 T2
    (fun v hv hfv => laneLoop_bound h0 hP G (2 ^ 8) v hv (fun e => (AnyBuf.ofTensor part).view.read e) c2 S2 T2
      leaf hfv) hfin
  simp only [c2, S2, T2, Int.toNat_natCast] at key
  rwa [sum_groups_lanes_nat c n G hG, sum_groups_lanes τS n G hG, sum_groups_lanes τT n G hG] at key

end NumLean.KernelLang.Reduce.Internal
