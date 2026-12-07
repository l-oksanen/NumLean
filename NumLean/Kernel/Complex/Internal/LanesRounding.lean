/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.LanesBound
public import NumLean.Kernel.Complex.Internal.LanesOps
public import NumLean.Rounding.ComplexInterface

/-!
# The rounding errors of the complex lane operations

For a complex scalar `K` over a real scalar `R` with `LawfulRoundingROps R`, `LawfulRoundingRCOps K`, that
computes on pairs (`ComplexPairArith R K`), where adding a zero is exact (`AddZeroExact R`: the floats, the exact
models): the bounds of `LawfulRoundingComplexTensorRingOps` for the operations of `Complex/Ops/Lanes.lean`, each
with the statement of the field of the class. `Complex/TensorRingOpsLemmas.lean` lists the theorems.

The operations compute the specifications on pairs of `Complex/Lib/Lanes.lean` (`Complex/Internal/LanesOps.lean`),
whose error is bounded in `Complex/Internal/LanesBound.lean`; what is done here is the passage between the
row-major positions the lanes read and the indices of the shape.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor NumLean.Rounding IndexType

attribute [local irreducible] Cx.tree

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]

section Scatter

variable {q : Rank} {shape : Shape q} [KernelOps R]

/-- **The entry of `cscatterOpt` at the image of an index under the destination layout**: the complex scalar of
the operand there (`none`), or of `operand + β * old` on pairs (`some β`). In every model. -/
theorem atLayout_cscatterOpt {m : Nat} (beta : Option K) (P : Tensor (SmallTensor R h(2)) (Fin shape.numel))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) (i : FinHTuple shape) :
    (cscatterOpt beta P ys ymap hymap).atLayout ymap i =
      match beta with
      | none => Cx.ofPair P[IndexType.toFin i]
      | some β => Cx.ofPair (Cx.muladd P[IndexType.toFin i] (Cx.toPair β) (Cx.toPair (ys.atLayout ymap i))) := by
  rw [Tensor.Lemmas.atLayout_def, Tensor.Lemmas.atLayout_def, getElem_cscatterOpt]
  have hmem : (ymap i : Nat) ∈ ymap.rangeNat := FinHTupleMap.Lemmas.mem_rangeNat_of_eval_eq ymap i rfl
  rw [dite_eq_left hmem, FinHTupleMap.Lemmas.rangeNatInv_eq_of_eval_eq ymap hymap i rfl hmem]
  rfl

end Scatter

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] [ComplexPairArith R K]

section Reduce

variable {q : Rank} {shape : Shape q} [KernelOps R]

omit [LawfulRoundingRCOps K] in
/-- **`csumByLanes`, for every number of groups**: `‖fl(Σ xⱼ) - Σ xⱼ‖ ≤ γ (N - 1) Σ ‖xⱼ‖`, `N` the number of entries:
the statement of `LawfulRoundingComplexTensorRingOps.tensorSum_error_le`. -/
theorem csumByLanes_error_le (h0 : AddZeroExact R) (G : Nat) (hG : 0 < G) {n : Nat} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) :
    let N := shape.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let s := csumByLanes G xs xmap
    let x' := fun j : FinHTuple shape => RCOps.toComplex (xs.atLayout xmap j)
    RCOps.IsFinite s → Rounding.GammaValid u (N - 1) →
    ‖RCOps.toComplex s - ∑ j : FinHTuple shape, x' j‖ ≤ γ (N - 1) * ∑ j : FinHTuple shape, ‖x' j‖ := by
  intro N u γ s x' hfin hn
  have e : s = _ := csumByLanes_eq_reduceL (R := R) G xs xmap
  rw [e] at hfin ⊢
  rw [Cx.Internal.toComplex_ofPair]
  have key := Cx.Internal.reduceL_sum_error_le h0 hG shape.numel _ ((Cx.Internal.isFinite_ofPair _).mp hfin) hn
  have hS := FinHTuple.Lemmas.sum_range_numel shape (fun k : Nat => Cx.toC ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view.read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (k : Int)))) x'
    (fun k hk => by rw [read_pairs_pos xs xmap k hk, Cx.Internal.toC_toPair])
  have hT := FinHTuple.Lemmas.sum_range_numel shape (fun k : Nat => ‖Cx.toC ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view.read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (k : Int)))‖)
    (fun j => ‖x' j‖) (fun k hk => by rw [read_pairs_pos xs xmap k hk, Cx.Internal.toC_toPair])
  rw [hS, hT] at key
  exact key

/-- **`cdotByLanes`, for every number of groups**:
`‖fl(Σ conj xⱼ yⱼ) - Σ conj xⱼ yⱼ‖ ≤ √2 γ (N + 1) Σ ‖xⱼ‖ ‖yⱼ‖ + cdotAbsErr R N`: the statement of
`LawfulRoundingComplexTensorRingOps.tensorDot_error_le`. -/
theorem cdotByLanes_error_le (h0 : AddZeroExact R) (G : Nat) (hG : 0 < G) {n m : Nat} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    let N := shape.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let s := cdotByLanes G xs xmap ys ymap
    let x' := fun j : FinHTuple shape => RCOps.toComplex (xs.atLayout xmap j)
    let y' := fun j : FinHTuple shape => RCOps.toComplex (ys.atLayout ymap j)
    RCOps.IsFinite s → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex s - ∑ j : FinHTuple shape, (starRingEnd ℂ) (x' j) * y' j‖ ≤
      Real.sqrt 2 * γ (N + 1) * ∑ j : FinHTuple shape, ‖x' j‖ * ‖y' j‖ +
        cdotAbsErr R N := by
  intro N u γ s x' y' hfin hn
  have e : s = _ := cdotByLanes_eq_reduceL (R := R) G xs xmap ys ymap
  rw [e] at hfin ⊢
  rw [Cx.Internal.toComplex_ofPair]
  have key := Cx.Internal.reduceL_dot_error_le K h0 hG shape.numel true _ _
    ((Cx.Internal.isFinite_ofPair _).mp hfin) hn
  have hS := FinHTuple.Lemmas.sum_range_numel shape (fun k : Nat =>
      starIf true (Cx.toC ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view.read
        (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length) (k : Int)))) *
      Cx.toC ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) ys)).view.read
        (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1) (k : Int))))
    (fun j => (starRingEnd ℂ) (x' j) * y' j)
    (fun k hk => by
      rw [read_pairs_dotX xs xmap ymap k hk, read_pairs_dotY xmap ys ymap k hk, Cx.Internal.toC_toPair,
        Cx.Internal.toC_toPair]
      rfl)
  have hT := FinHTuple.Lemmas.sum_range_numel shape (fun k : Nat =>
      ‖Cx.toC ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view.read
        (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length) (k : Int)))‖ *
      ‖Cx.toC ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) ys)).view.read
        (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1) (k : Int)))‖)
    (fun j => ‖x' j‖ * ‖y' j‖)
    (fun k hk => by
      rw [read_pairs_dotX xs xmap ymap k hk, read_pairs_dotY xmap ys ymap k hk, Cx.Internal.toC_toPair,
        Cx.Internal.toC_toPair])
  rw [hS, hT] at key
  exact key

end Reduce

section Gemv

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} [KernelOps R]

omit [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
/-- The pair of the fresh product by lanes at a row is the pair of `alpha` times the row. -/
theorem getElem_cgemvNewByLanesPairs_row {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (i : FinHTuple rows) (lg : Nat := 8) :
    Cx.ofPair (cgemvNewByLanesPairs conjA alpha A amap x xmap lg)[IndexType.toFin i]
      = alpha * cgemvRowL (R := R) conjA A amap x xmap i lg := by
  rw [getElem_cgemvNewByLanesPairs (lg := lg), Cx.Lemmas.ofPair_mul, Cx.Lemmas.ofPair_toPair]
  rfl

omit [KernelOps R] in
/-- **A row of the product by lanes approximates the sum of its `N = cols.numel` products** within the bound of a
sum of `N` complex products, when it is finite; and the norm of the exact sum is at most the sum of the norms. -/
theorem cgemvRowL_approx (h0 : AddZeroExact R) {an xn : Nat} (conjA : Bool) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (i : FinHTuple rows) (hn : GammaValid (unitRoundoff R) (cols.numel + 2)) (lg : Nat := 8) :
    let A' := fun j : FinHTuple cols => starIf conjA (RCOps.toComplex (A.atLayout amap (i.prod j)))
    let x' := fun j : FinHTuple cols => RCOps.toComplex (x.atLayout xmap j)
    ‖∑ j : FinHTuple cols, A' j * x' j‖ ≤ ∑ j : FinHTuple cols, ‖A' j‖ * ‖x' j‖ ∧
    (RCOps.IsFinite (cgemvRowL (R := R) conjA A amap x xmap i lg) →
      ‖RCOps.toComplex (cgemvRowL (R := R) conjA A amap x xmap i lg) - ∑ j : FinHTuple cols, A' j * x' j‖
        ≤ Real.sqrt 2 * gamma (unitRoundoff R) (cols.numel + 1) * (∑ j : FinHTuple cols, ‖A' j‖ * ‖x' j‖)
          + cdotAbsErr R cols.numel) := by
  intro A' x'
  refine ⟨(norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _)), fun hfin => ?_⟩
  unfold cgemvRowL at hfin ⊢
  rw [Cx.Internal.toComplex_ofPair]
  have key := Cx.Internal.tree_dot_error_le K h0 cols.numel lg conjA _ _ ((Cx.Internal.isFinite_ofPair _).mp hfin) hn
  have hA : ∀ (k : Nat) (hk : k < cols.numel),
      (AnyBuf.ofTensorArr (Cx.toPairs (R := R) A)).view.read
        (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length)
          (((IndexType.toFin i).val : Int) * (cols.numel : Int) + (k : Int)))
      = Cx.toPair (A.atLayout amap (i.prod (IndexType.fromFin ⟨k, hk⟩))) := by
    intro k hk
    have hkk : (IndexType.toFin (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩)).val = k := by
      rw [IndexType.toFin_fromFin]
    have pa : ((IndexType.toFin i).val : Int) * (cols.numel : Int) + (k : Int)
        = (((IndexType.toFin (i.prod (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩))).val : Nat) : Int) := by
      rw [Axes.Lemmas.toFin_prod, hkk]; push_cast; ring
    have hlt := (IndexType.toFin (i.prod (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩))).isLt
    rw [pa, read_pairs_pos A amap _ hlt]
    have hft : IndexType.fromFin (I := FinHTuple (rows.prod cols))
        ⟨(IndexType.toFin (i.prod (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩))).val, hlt⟩
        = i.prod (IndexType.fromFin (I := FinHTuple cols) ⟨k, hk⟩) := IndexType.fromFin_toFin _
    rw [hft]
  have hS := FinHTuple.Lemmas.sum_range_numel cols (fun k : Nat =>
      starIf conjA (Cx.toC ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) A)).view.read
        (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length)
          (((IndexType.toFin i).val : Int) * (cols.numel : Int) + (k : Int))))) *
      Cx.toC ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) x)).view.read
        (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (k : Int))))
    (fun j => A' j * x' j)
    (fun k hk => by rw [hA k hk, read_pairs_pos x xmap k hk, Cx.Internal.toC_toPair, Cx.Internal.toC_toPair])
  have hT := FinHTuple.Lemmas.sum_range_numel cols (fun k : Nat =>
      ‖Cx.toC ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) A)).view.read
        (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length)
          (((IndexType.toFin i).val : Int) * (cols.numel : Int) + (k : Int))))‖ *
      ‖Cx.toC ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) x)).view.read
        (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (k : Int)))‖)
    (fun j => ‖A' j‖ * ‖x' j‖)
    (fun k hk => by
      rw [hA k hk, read_pairs_pos x xmap k hk, Cx.Internal.toC_toPair, Cx.Internal.toC_toPair]
      cases conjA <;> simp [starIf, A', x'])
  rw [hS, hT] at key
  exact key

/-- **`cgemvNewByLanes`**: the bound of `LawfulRoundingComplexTensorRingOps.tensorGemvNew_error_le` at the row-major
position of the index `i`, with `N = cols.numel`. -/
theorem cgemvNewByLanes_error_le (h0 : AddZeroExact R) {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (i : FinHTuple rows) (lg : Nat := 8) :
    let N := cols.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let out := (cgemvNewByLanes conjA alpha A amap x xmap lg)[toFin i]
    let α' := RCOps.toComplex alpha
    let A' := fun j : FinHTuple cols => starIf conjA (RCOps.toComplex (A.atLayout amap (i.prod j)))
    let x' := fun j : FinHTuple cols => RCOps.toComplex (x.atLayout xmap j)
    RCOps.IsFinite out → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex out - α' * ∑ j : FinHTuple cols, A' j * x' j‖ ≤
      ((1 + u) * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) - 1) * ‖α'‖ *
          ∑ j : FinHTuple cols, ‖A' j‖ * ‖x' j‖ +
        (1 + u) * ((1 + μ) * ‖α'‖ * cdotAbsErr R N + 2 * κ) := by
  intro N u γ μ κ out α' A' x' hfin hn
  have e : out = alpha * cgemvRowL (R := R) conjA A amap x xmap i lg := by
    show (Cx.ofPairs (cgemvNewByLanesPairs conjA alpha A amap x xmap lg))[toFin i] = _
    rw [Cx.Lemmas.getElem_ofPairs, getElem_cgemvNewByLanesPairs_row (lg := lg)]
  rw [e] at hfin ⊢
  obtain ⟨hST, hD⟩ := cgemvRowL_approx h0 conjA A amap x xmap i hn lg
  exact Cx.Internal.norm_scaled_mul_error_le_of_approx _ alpha _ _ N hST hD hfin hn

/-- **`cgemvByLanes`**: the bound of `LawfulRoundingComplexTensorRingOps.tensorGemv_error_le` at the entry `i` of the
destination layout, with `N = cols.numel`; `beta = none` is the value `β = 0`. -/
theorem cgemvByLanes_error_le (h0 : AddZeroExact R) {an xn yn : Nat} (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn))
    (xmap : Layout cols h(xn)) (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn)) (hymap : ymap.Injective)
    (i : FinHTuple rows) (lg : Nat := 8) :
    let N := cols.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let out := (cgemvByLanes conjA alpha beta A amap x xmap y ymap hymap lg).atLayout ymap i
    let α' := RCOps.toComplex alpha
    let β' := (beta.map RCOps.toComplex).getD 0
    let A' := fun j : FinHTuple cols => starIf conjA (RCOps.toComplex (A.atLayout amap (i.prod j)))
    let x' := fun j : FinHTuple cols => RCOps.toComplex (x.atLayout xmap j)
    let y' := RCOps.toComplex (y.atLayout ymap i)
    RCOps.IsFinite out → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex out - (α' * ∑ j : FinHTuple cols, A' j * x' j + β' * y')‖ ≤
      ((1 + u) * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) - 1) * ‖α'‖ *
          ∑ j : FinHTuple cols, ‖A' j‖ * ‖x' j‖ +
        ((1 + u) * (1 + μ) - 1) * ‖β'‖ * ‖y'‖ +
        (1 + u) * ((1 + μ) * ‖α'‖ * cdotAbsErr R N + 2 * κ) := by
  intro N u γ μ κ out α' β' A' x' y' hfin hn
  obtain ⟨hST, hD⟩ := cgemvRowL_approx h0 conjA A amap x xmap i hn lg
  cases beta with
  | none =>
    have e : out = alpha * cgemvRowL (R := R) conjA A amap x xmap i lg := by
      show (cscatterOpt none (cgemvNewByLanesPairs conjA alpha A amap x xmap lg) y ymap hymap).atLayout ymap i = _
      rw [atLayout_cscatterOpt]
      exact getElem_cgemvNewByLanesPairs_row conjA alpha A amap x xmap i lg
    rw [e] at hfin ⊢
    have key := Cx.Internal.norm_scaled_mul_error_le_of_approx _ alpha _ _ N hST hD hfin hn
    simpa [β'] using key
  | some β =>
    have e : out = alpha * cgemvRowL (R := R) conjA A amap x xmap i lg + β * y.atLayout ymap i := by
      show (cscatterOpt (some β) (cgemvNewByLanesPairs conjA alpha A amap x xmap lg) y ymap hymap).atLayout ymap i = _
      rw [atLayout_cscatterOpt]
      show Cx.ofPair (Cx.muladd _ _ _) = _
      rw [Cx.Lemmas.ofPair_muladd, getElem_cgemvNewByLanesPairs_row (lg := lg), Cx.Lemmas.ofPair_toPair,
        Cx.Lemmas.ofPair_toPair]
    rw [e] at hfin ⊢
    exact Cx.Internal.norm_affine_mul_error_le_of_approx _ alpha β _ _ _ N hST hD hfin hn

end Gemv

end NumLean.KernelLang.Ops.Internal
