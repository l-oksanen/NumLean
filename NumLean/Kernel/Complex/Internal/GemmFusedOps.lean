/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Ops.GemmFused
public import NumLean.Kernel.Complex.Internal.FusedBound
public import NumLean.Kernel.Complex.Internal.GemmTiledOps
public import NumLean.Kernel.Complex.Internal.LanesRounding
public import NumLean.Kernel.Complex.Internal.Products

/-!
# The batched complex product with fused sums: its entries and its rounding errors

The proofs of the theorems of `Complex/Ops/GemmFusedLemmas.lean`:

* `Cx.RegBF.Internal.getElem_regBFused`: the entry `e` of the launch `Cx.regBFused` is `alpha` times `Cx.Fused.entry` of
  the entry `(e / (I J), e / J % I, e % J)` (from the stores of `Cx.RegBF.Lemmas.store_mem`);
* `Ops.Internal.getElem_cgemmNewFusedPairs`: the entry at the row-major position of `(b, i, j)` reads the operands gathered
  through their layouts (`Ops.operandPairs` reads them so inside the shape);
* `Ops.Internal.fusedEntry_approx`: that entry before `alpha` is within the bound of a sum of `N` complex products
  of the exact sum `Σ op(A[b, i, k]) op(B[b, k, j])` (`Cx.Internal.fusedDot_error_le`, the reads turned into the
  entries of the layouts);
* `Ops.Internal.cgemmNewFused_error_le`, `cgemmFused_error_le`: the bounds of `tensorGemmNew_error_le` and
  `tensorGemm_error_le` (`Cx.Internal.norm_scaled_mul_error_le_of_approx`, `norm_affine_mul_error_le_of_approx`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor NumLean.Rounding

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entries of the fused launch**: the entry `e` is `alpha` times `Cx.Fused.entry` of the entry
`(e / (I J), e / J % I, e % J)` of the batched product, for `N ≤ nb I J`. -/
theorem Cx.RegBF.Internal.getElem_regBFused (t : Nat) (ht : 0 < t) (conjA conjB : Bool) (nb I J K : Nat)
    (alpha : SmallTensor R h(2)) (A B : AnyBuf R (.vec 2)) {N : Nat} (hN : N ≤ nb * (I * J)) (e : Fin N) :
    (Cx.regBFused t ht conjA conjB nb I J K alpha A B N)[e]
      = Cx.mul alpha (Cx.Fused.entry conjA conjB A.view B.view I J K (e.val / (I * J)) (e.val / J % I) (e.val % J)
          K) := by
  have he : e.val < nb * (I * J) := Nat.lt_of_lt_of_le e.isLt hN
  have hIJ : 0 < I * J := Nat.pos_of_ne_zero (fun h => by rw [h] at he; simp at he)
  have hI : 0 < I := Nat.pos_of_ne_zero (fun h => by rw [h] at hIJ; simp at hIJ)
  have hJ : 0 < J := Nat.pos_of_ne_zero (fun h => by rw [h] at hIJ; simp at hIJ)
  have hb : e.val / (I * J) < nb := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
  have hi : e.val / J % I < I := Nat.mod_lt _ hI
  have hj : e.val % J < J := Nat.mod_lt _ hJ
  have hpos : (e.val / (I * J) * I + e.val / J % I) * J + e.val % J = e.val := by
    have h1 : e.val / (I * J) = e.val / J / I := by rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
    rw [h1, Nat.div_add_mod' (e.val / J) I, Nat.div_add_mod' e.val J]
  have hb16 : 0 < 16 * t := by omega
  have hmem : ∀ c : Nat, c < 2 →
      (((2 * e.val + c : Nat) : Int),
        Cx.part c (Cx.mul alpha (Cx.Fused.entry conjA conjB A.view B.view I J K (e.val / (I * J)) (e.val / J % I)
          (e.val % J) K)))
      ∈ (cgemmRegBF conjA conjB 16 16 t t 8).outStores (R := R)
          (Cx.RegB.params I J K (Cx.blocks (16 * t) I) alpha) (A.view, (B.view, ()))
          [nb * Cx.blocks (16 * t) I, Cx.blocks (16 * t) J] 0 := by
    intro c hc
    have h := Cx.RegBF.Lemmas.store_mem conjA conjB 16 16 t t 8 (by decide) I J K (Cx.blocks (16 * t) I) nb
      (Cx.blocks (16 * t) J) alpha A.view B.view (e.val / (I * J)) (e.val / J % I) (e.val % J) c hb hi hj
      (Nat.lt_of_lt_of_le hi (Cx.Lemmas.le_blocks hb16 I)) (Nat.lt_of_lt_of_le hj (Cx.Lemmas.le_blocks hb16 J)) hc
    rw [hpos] at h
    have ec : ((2 * e.val + c : Nat) : Int) = (2 : Int) * ((e.val : Nat) : Int) + (c : Int) := by push_cast; rfl
    rw [ec]
    exact h
  have hnew : Cx.regBFused t ht conjA conjB nb I J K alpha A B N
      = Cx.pairsOfFlat ((cgemmRegBFt t conjA conjB).runNew (Cx.RegB.params I J K (Cx.blocks (16 * t) I) alpha)
          (A, (B, ())) [nb * Cx.blocks (16 * t) I, Cx.blocks (16 * t) J] (N * 2)
          (Cx.RegBF.Lemmas.independent conjA conjB 16 16 t t 8 (by decide) I J K _ alpha _ _ _ _ (N * 2))) := by
    unfold Cx.regBFused
    split
    · exact congrArg Cx.pairsOfFlat (Kernel.Lemmas.runNewCovered_eq_runNew _ _ _ _ _ _ _)
    · rfl
  rw [hnew, Cx.Lemmas.getElem_pairsOfFlat]
  have h0 := Kernel.Lemmas.getElem_runNew_of_store (cgemmRegBF conjA conjB 16 16 t t 8)
    (Cx.RegB.params I J K (Cx.blocks (16 * t) I) alpha) (A, (B, ())) [nb * Cx.blocks (16 * t) I, Cx.blocks (16 * t) J]
    (N * 2) (Cx.RegBF.Lemmas.independent conjA conjB 16 16 t t 8 (by decide) I J K _ alpha _ _ _ _ (N * 2))
    (2 * e.val + 0) _ (by have := e.isLt; omega) (hmem 0 (by decide))
  have h1 := Kernel.Lemmas.getElem_runNew_of_store (cgemmRegBF conjA conjB 16 16 t t 8)
    (Cx.RegB.params I J K (Cx.blocks (16 * t) I) alpha) (A, (B, ())) [nb * Cx.blocks (16 * t) I, Cx.blocks (16 * t) J]
    (N * 2) (Cx.RegBF.Lemmas.independent conjA conjB 16 16 t t 8 (by decide) I J K _ alpha _ _ _ _ (N * 2))
    (2 * e.val + 1) _ (by have := e.isLt; omega) (hmem 1 (by decide))
  refine (congrArg₂ Cx.mk h0 h1).trans ?_
  exact Cx.Lemmas.mk_re_im _

end Pairs

namespace Cx.Internal

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A fused sum depends on its first `n` terms only. -/
theorem fmaSum_congr {f g f' g' : ℕ → R} (init : R) : ∀ (n : ℕ), (∀ k < n, f k = f' k ∧ g k = g' k) →
    Rounding.fmaSum f g init n = Rounding.fmaSum f' g' init n
  | 0, _ => rfl
  | n + 1, h => by
    show ROps.fma (f n) (g n) (Rounding.fmaSum f g init n) = ROps.fma (f' n) (g' n) (Rounding.fmaSum f' g' init n)
    rw [(h n (Nat.lt_succ_self n)).1, (h n (Nat.lt_succ_self n)).2,
      fmaSum_congr init n (fun k hk => h k (Nat.lt_succ_of_lt hk))]

/-- `Cx.fusedDot` depends on its first `n` terms only. -/
theorem fusedDot_congr {a b a' b' : ℕ → SmallTensor R h(2)} (n : ℕ) (h : ∀ k < n, a k = a' k ∧ b k = b' k) :
    fusedDot a b n = fusedDot a' b' n := by
  unfold fusedDot
  have e : ∀ (p q : SmallTensor R h(2) → R), Rounding.fmaSum (fun k => p (a k)) (fun k => q (b k)) 0 n
      = Rounding.fmaSum (fun k => p (a' k)) (fun k => q (b' k)) 0 n :=
    fun p q => fmaSum_congr 0 n fun k hk => ⟨by rw [(h k hk).1], by rw [(h k hk).2]⟩
  rw [e re re, e im im, e re im, e im re]

end Cx.Internal

namespace Ops.Internal

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- The gathered pairs of an operand, as a buffer of `real[2]`. -/
@[jit_unfold]
abbrev gview {q : Rank} {shape : Shape q} {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    BufView R (.vec 2) :=
  (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) xs) xmap)).view

/-- **The entries of the fresh product with fused sums**: at the row-major position of `(b, i, j)`, `alpha` times
the fused sums of the terms read from the operands gathered through their layouts. -/
theorem getElem_cgemmNewFusedPairs {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tune : DeviceTune) (tb : FinHTuple bs) (ti : FinHTuple is)
    (tj : FinHTuple js) :
    (cgemmNewFusedPairs (R := R) conjA conjB alpha A amap B bmap tune)[IndexType.toFin (tb.prod (ti.prod tj))]
      = Cx.mul (Cx.toPair alpha) (Cx.Fused.entry conjA conjB (gview (R := R) A amap) (gview (R := R) B bmap)
          is.numel js.numel ks.numel (IndexType.toFin tb).val (IndexType.toFin ti).val (IndexType.toFin tj).val
          ks.numel) := by
  unfold cgemmNewFusedPairs Cx.gemmFused
  rw [Cx.RegBF.Internal.getElem_regBFused _ _ conjA conjB bs.numel is.numel js.numel ks.numel _ _ _
    (N := (bs.prod (is.prod js)).numel) (Nat.le_refl _)]
  have hi' := (IndexType.toFin ti).isLt
  have hj' := (IndexType.toFin tj).isLt
  have hg : (IndexType.toFin (tb.prod (ti.prod tj))).val
      = (IndexType.toFin tj).val + js.numel * ((IndexType.toFin ti).val + is.numel * (IndexType.toFin tb).val) := by
    rw [Axes.Lemmas.toFin_prod, Axes.Lemmas.toFin_prod]
    show _ + is.numel * js.numel * _ = _
    ring
  have hJ : 0 < js.numel := by omega
  have hI : 0 < is.numel := by omega
  have d3 : (IndexType.toFin (tb.prod (ti.prod tj))).val % js.numel = (IndexType.toFin tj).val := by
    rw [hg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj']
  have dq : (IndexType.toFin (tb.prod (ti.prod tj))).val / js.numel
      = (IndexType.toFin ti).val + is.numel * (IndexType.toFin tb).val := by
    rw [hg, Nat.add_mul_div_left _ _ hJ, Nat.div_eq_of_lt hj', Nat.zero_add]
  have d2 : (IndexType.toFin (tb.prod (ti.prod tj))).val / js.numel % is.numel = (IndexType.toFin ti).val := by
    rw [dq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
  have d1 : (IndexType.toFin (tb.prod (ti.prod tj))).val / (is.numel * js.numel) = (IndexType.toFin tb).val := by
    rw [Nat.mul_comm is.numel, ← Nat.div_div_eq_div_mul, dq, Nat.add_mul_div_left _ _ hI, Nat.div_eq_of_lt hi',
      Nat.zero_add]
  rw [d1, d2, d3]
  congr 1
  refine Cx.Internal.fusedDot_congr _ fun k hk => ⟨?_, ?_⟩
  · congr 1
    have hp := Gemm.Lemmas.slot_lt (IndexType.toFin tb).isLt (Gemm.Lemmas.slot_lt hi' hk)
    rw [← Nat.add_assoc] at hp
    exact read_operandPairs A amap _ hp
  · congr 1
    have hp := Gemm.Lemmas.slot_lt (IndexType.toFin tb).isLt (Gemm.Lemmas.slot_lt hk hj')
    rw [← Nat.add_assoc] at hp
    exact read_operandPairs B bmap _ hp

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] [ComplexPairArith R K]

omit [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] [ComplexPairArith R K] in
/-- A term of the fused entry read from a gathered operand: the pair of the entry of the layout, conjugated under
the flag. -/
theorem gview_read_A {an : Nat} (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (tb : FinHTuple bs) (ti : FinHTuple is) (k : Nat) (hk : k < ks.numel) :
    (gview (R := R) A amap).read
        ((((IndexType.toFin tb).val * (is.numel * ks.numel) + (IndexType.toFin ti).val * ks.numel + k : Nat)) : Int)
      = Cx.toPair (A.atLayout amap (tb.prod (ti.prod (IndexType.fromFin (I := FinHTuple ks) ⟨k, hk⟩)))) := by
  have pa : (IndexType.toFin tb).val * (is.numel * ks.numel) + (IndexType.toFin ti).val * ks.numel + k
      = (IndexType.toFin (tb.prod (ti.prod (IndexType.fromFin (I := FinHTuple ks) ⟨k, hk⟩)))).val := by
    rw [Axes.Lemmas.toFin_prod, Axes.Lemmas.toFin_prod, IndexType.toFin_fromFin]
    show _ = _ + is.numel * ks.numel * _
    ring
  rw [pa, Cx.Internal.read_gather, atLayout_toPairs]

omit [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] [ComplexPairArith R K] in
/-- A term of the fused entry read from a gathered `B`. -/
theorem gview_read_B {bn : Nat} (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (tb : FinHTuple bs) (tj : FinHTuple js) (k : Nat) (hk : k < ks.numel) :
    (gview (R := R) B bmap).read
        ((((IndexType.toFin tb).val * (ks.numel * js.numel) + k * js.numel + (IndexType.toFin tj).val : Nat)) : Int)
      = Cx.toPair (B.atLayout bmap (tb.prod ((IndexType.fromFin (I := FinHTuple ks) ⟨k, hk⟩).prod tj))) := by
  have pb : (IndexType.toFin tb).val * (ks.numel * js.numel) + k * js.numel + (IndexType.toFin tj).val
      = (IndexType.toFin (tb.prod ((IndexType.fromFin (I := FinHTuple ks) ⟨k, hk⟩).prod tj))).val := by
    rw [Axes.Lemmas.toFin_prod, Axes.Lemmas.toFin_prod, IndexType.toFin_fromFin]
    show _ = _ + ks.numel * js.numel * _
    ring
  rw [pb, Cx.Internal.read_gather, atLayout_toPairs]

omit [LawfulRoundingRCOps K] [ComplexPairArith R K] in
/-- A conjugated pair of a scalar, finite in its imaginary part, represents the conjugated value. -/
theorem toC_conjIf_toPair (c : Bool) (z : K) (h : ROps.IsFinite (Cx.im (Cx.conjIf c (Cx.toPair (R := R) z)))) :
    Cx.toC (Cx.conjIf c (Cx.toPair (R := R) z)) = starIf c (RCOps.toComplex z) := by
  rw [Cx.Internal.toC_conjIf c _ (Cx.Internal.isFinite_im_of_conjIf c _ h), Cx.Internal.toC_toPair]

omit [LawfulRoundingRCOps K] in
/-- **The fused entry before `alpha` approximates the exact sum** of its `N = ks.numel` products within the bound
of a sum of `N` complex products, when it is finite; and the norm of the exact sum is at most the sum of the norms. -/
theorem fusedEntry_approx {an bn : Nat} (conjA conjB : Bool) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tb : FinHTuple bs) (ti : FinHTuple is) (tj : FinHTuple js)
    (hn : GammaValid (unitRoundoff R) (ks.numel + 2)) :
    let A' := fun k : FinHTuple ks => starIf conjA (RCOps.toComplex (A.atLayout amap (tb.prod (ti.prod k))))
    let B' := fun k : FinHTuple ks => starIf conjB (RCOps.toComplex (B.atLayout bmap (tb.prod (k.prod tj))))
    let D : K := Cx.ofPair (Cx.Fused.entry conjA conjB (gview (R := R) A amap) (gview (R := R) B bmap)
      is.numel js.numel ks.numel (IndexType.toFin tb).val (IndexType.toFin ti).val (IndexType.toFin tj).val
      ks.numel)
    ‖∑ k : FinHTuple ks, A' k * B' k‖ ≤ ∑ k : FinHTuple ks, ‖A' k‖ * ‖B' k‖ ∧
    (RCOps.IsFinite D → ‖RCOps.toComplex D - ∑ k : FinHTuple ks, A' k * B' k‖
      ≤ Real.sqrt 2 * gamma (unitRoundoff R) (ks.numel + 1) * (∑ k : FinHTuple ks, ‖A' k‖ * ‖B' k‖)
        + cdotAbsErr R ks.numel) := by
  intro A' B' D
  refine ⟨(norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _)), fun hfin => ?_⟩
  have hfin' := (Cx.Internal.isFinite_ofPair _).mp hfin
  rw [Cx.Internal.toComplex_ofPair]
  have key := Cx.Internal.fusedDot_error_le _ _ ks.numel hfin' hn
  have hterms := Cx.Internal.isFinite_terms_of_fusedDot _ _ ks.numel hfin'
  -- the terms, read from the gathered operands, are the conjugated entries of the layouts
  have ha : ∀ (k : Nat) (hk : k < ks.numel),
      Cx.toC (Cx.conjIf conjA ((gview (R := R) A amap).read
        ((((IndexType.toFin tb).val * (is.numel * ks.numel) + (IndexType.toFin ti).val * ks.numel + k : Nat))
          : Int))) = A' (IndexType.fromFin ⟨k, hk⟩) := by
    intro k hk
    have hf := (hterms k hk).1.2
    rw [gview_read_A A amap tb ti k hk] at hf ⊢
    exact toC_conjIf_toPair conjA _ hf
  have hb : ∀ (k : Nat) (hk : k < ks.numel),
      Cx.toC (Cx.conjIf conjB ((gview (R := R) B bmap).read
        ((((IndexType.toFin tb).val * (ks.numel * js.numel) + k * js.numel + (IndexType.toFin tj).val : Nat))
          : Int))) = B' (IndexType.fromFin ⟨k, hk⟩) := by
    intro k hk
    have hf := (hterms k hk).2.2
    rw [gview_read_B B bmap tb tj k hk] at hf ⊢
    exact toC_conjIf_toPair conjB _ hf
  have hS := FinHTuple.Lemmas.sum_range_numel ks (fun k : Nat =>
      Cx.toC (Cx.conjIf conjA ((gview (R := R) A amap).read
        ((((IndexType.toFin tb).val * (is.numel * ks.numel) + (IndexType.toFin ti).val * ks.numel + k : Nat))
          : Int))) *
      Cx.toC (Cx.conjIf conjB ((gview (R := R) B bmap).read
        ((((IndexType.toFin tb).val * (ks.numel * js.numel) + k * js.numel + (IndexType.toFin tj).val : Nat))
          : Int))))
    (fun k => A' k * B' k) (fun k hk => by rw [ha k hk, hb k hk])
  have hT := FinHTuple.Lemmas.sum_range_numel ks (fun k : Nat =>
      ‖Cx.toC (Cx.conjIf conjA ((gview (R := R) A amap).read
        ((((IndexType.toFin tb).val * (is.numel * ks.numel) + (IndexType.toFin ti).val * ks.numel + k : Nat))
          : Int)))‖ *
      ‖Cx.toC (Cx.conjIf conjB ((gview (R := R) B bmap).read
        ((((IndexType.toFin tb).val * (ks.numel * js.numel) + k * js.numel + (IndexType.toFin tj).val : Nat))
          : Int)))‖)
    (fun k => ‖A' k‖ * ‖B' k‖) (fun k hk => by rw [ha k hk, hb k hk])
  rw [hS, hT] at key
  exact key

omit [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
/-- The pair of the fresh product with fused sums at the row-major position of an index is the pair of `alpha`
times the fused entry. -/
theorem getElem_cgemmNewFusedPairs_ofPair {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tune : DeviceTune) (tb : FinHTuple bs) (ti : FinHTuple is)
    (tj : FinHTuple js) :
    Cx.ofPair (cgemmNewFusedPairs (R := R) conjA conjB alpha A amap B bmap tune)[IndexType.toFin (tb.prod (ti.prod tj))]
      = alpha * (Cx.ofPair (Cx.Fused.entry conjA conjB (gview (R := R) A amap) (gview (R := R) B bmap)
          is.numel js.numel ks.numel (IndexType.toFin tb).val (IndexType.toFin ti).val (IndexType.toFin tj).val
          ks.numel) : K) := by
  rw [getElem_cgemmNewFusedPairs, Cx.Lemmas.ofPair_mul, Cx.Lemmas.ofPair_toPair]

/-- **`cgemmNewFused`**: the bound of `LawfulRoundingComplexTensorRingOps.tensorGemmNew_error_le` at the row-major
position of `(b, i, j)`, with `N = ks.numel`. -/
theorem cgemmNewFused_error_le {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js)
    (tune : DeviceTune := {}) :
    let N := ks.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let out := (cgemmNewFused (R := R) conjA conjB alpha A amap B bmap tune)[IndexType.toFin (b.prod (i.prod j))]
    let α' := RCOps.toComplex alpha
    let A' := fun k : FinHTuple ks =>
      starIf conjA (RCOps.toComplex (A.atLayout amap (b.prod (i.prod k))))
    let B' := fun k : FinHTuple ks =>
      starIf conjB (RCOps.toComplex (B.atLayout bmap (b.prod (k.prod j))))
    RCOps.IsFinite out → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex out - α' * ∑ k : FinHTuple ks, A' k * B' k‖ ≤
      ((1 + u) * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) - 1) * ‖α'‖ *
          ∑ k : FinHTuple ks, ‖A' k‖ * ‖B' k‖ +
        (1 + u) * ((1 + μ) * ‖α'‖ * cdotAbsErr R N + 2 * κ) := by
  intro N u γ μ κ out α' A' B' hfin hn
  have e : out = alpha * (Cx.ofPair (Cx.Fused.entry conjA conjB (gview (R := R) A amap) (gview (R := R) B bmap)
      is.numel js.numel ks.numel (IndexType.toFin b).val (IndexType.toFin i).val (IndexType.toFin j).val
      ks.numel) : K) := by
    show (Cx.ofPairs (cgemmNewFusedPairs conjA conjB alpha A amap B bmap tune))[IndexType.toFin (b.prod (i.prod j))] = _
    rw [Cx.Lemmas.getElem_ofPairs, getElem_cgemmNewFusedPairs_ofPair]
  rw [e] at hfin ⊢
  obtain ⟨hST, hD⟩ := fusedEntry_approx (R := R) conjA conjB A amap B bmap b i j hn
  exact Cx.Internal.norm_scaled_mul_error_le_of_approx _ alpha _ _ N hST hD hfin hn

/-- **`cgemmFused`**: the bound of `LawfulRoundingComplexTensorRingOps.tensorGemm_error_le` at the entry `(b, i, j)`
of the destination layout, with `N = ks.numel`; `beta = none` is the value `β = 0`. -/
theorem cgemmFused_error_le {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hcmap : cmap.Injective) (b : FinHTuple bs) (i : FinHTuple is)
    (j : FinHTuple js) (tune : DeviceTune := {}) :
    let N := ks.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let out := (cgemmFused (R := R) conjA conjB alpha beta A amap B bmap C cmap hcmap tune).atLayout cmap
      (b.prod (i.prod j))
    let α' := RCOps.toComplex alpha
    let β' := (beta.map RCOps.toComplex).getD 0
    let A' := fun k : FinHTuple ks =>
      starIf conjA (RCOps.toComplex (A.atLayout amap (b.prod (i.prod k))))
    let B' := fun k : FinHTuple ks =>
      starIf conjB (RCOps.toComplex (B.atLayout bmap (b.prod (k.prod j))))
    let C' := RCOps.toComplex (C.atLayout cmap (b.prod (i.prod j)))
    RCOps.IsFinite out → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex out - (α' * ∑ k : FinHTuple ks, A' k * B' k + β' * C')‖ ≤
      ((1 + u) * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) - 1) * ‖α'‖ *
          ∑ k : FinHTuple ks, ‖A' k‖ * ‖B' k‖ +
        ((1 + u) * (1 + μ) - 1) * ‖β'‖ * ‖C'‖ +
        (1 + u) * ((1 + μ) * ‖α'‖ * cdotAbsErr R N + 2 * κ) := by
  intro N u γ μ κ out α' β' A' B' C' hfin hn
  obtain ⟨hST, hD⟩ := fusedEntry_approx (R := R) conjA conjB A amap B bmap b i j hn
  cases beta with
  | none =>
    have e : out = alpha * (Cx.ofPair (Cx.Fused.entry conjA conjB (gview (R := R) A amap)
        (gview (R := R) B bmap) is.numel js.numel ks.numel (IndexType.toFin b).val (IndexType.toFin i).val
        (IndexType.toFin j).val ks.numel) : K) := by
      show (cscatterOpt none (cgemmNewFusedPairs conjA conjB alpha A amap B bmap tune) C cmap hcmap).atLayout cmap
        (b.prod (i.prod j)) = _
      rw [atLayout_cscatterOpt]
      exact getElem_cgemmNewFusedPairs_ofPair conjA conjB alpha A amap B bmap tune b i j
    rw [e] at hfin ⊢
    have key := Cx.Internal.norm_scaled_mul_error_le_of_approx _ alpha _ _ N hST hD hfin hn
    simpa [β'] using key
  | some β =>
    have e : out = alpha * (Cx.ofPair (Cx.Fused.entry conjA conjB (gview (R := R) A amap)
        (gview (R := R) B bmap) is.numel js.numel ks.numel (IndexType.toFin b).val (IndexType.toFin i).val
        (IndexType.toFin j).val ks.numel) : K) + β * C.atLayout cmap (b.prod (i.prod j)) := by
      show (cscatterOpt (some β) (cgemmNewFusedPairs conjA conjB alpha A amap B bmap tune) C cmap hcmap).atLayout cmap
        (b.prod (i.prod j)) = _
      rw [atLayout_cscatterOpt]
      show Cx.ofPair (Cx.muladd _ _ _) = _
      rw [Cx.Lemmas.ofPair_muladd, getElem_cgemmNewFusedPairs_ofPair, Cx.Lemmas.ofPair_toPair, Cx.Lemmas.ofPair_toPair]
    rw [e] at hfin ⊢
    exact Cx.Internal.norm_affine_mul_error_le_of_approx _ alpha β _ _ _ N hST hD hfin hn

end Ops.Internal

end NumLean.KernelLang
