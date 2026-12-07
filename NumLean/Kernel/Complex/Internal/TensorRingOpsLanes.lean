/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.GemmTiledOps
public import NumLean.Kernel.Complex.Internal.LanesRounding
public import NumLean.Kernel.Complex.Internal.GemmFusedOps
public import NumLean.Kernel.Complex.Internal.TensorRingOps
public import NumLean.Kernel.Ring.TensorRingOpsLemmas
public import NumLean.Rounding.Instances
public import NumLean.Rounding.Internal.ComplexHost
public import NumLean.Scalar.RealLemmas

/-!
# The complex kernels as `TensorRingOps`: the proofs of the rounding laws

The proofs of the rounding theorems of `Complex/TensorRingOpsLemmas.lean`.

* `Cx.Internal.lawfulRoundingComplexTensorRingOps_exact`: the exact-order structure `Cx.tensorRingOps` satisfies
  the rounding law (it is NumLean's generic instance, which does);
* `Cx.Internal.lawfulRoundingComplexTensorRingOpsLanes`: **the rounding law for `Cx.tensorRingOpsLanes`**: the
  fields of the sum, the dot product and the matrix-vector products from `Complex/Internal/LanesRounding.lean`,
  the others from the exact-order structure, whose methods they are;
* `Ops.Internal.csumByLanes_eq_tensorSum`, …: over `ℂ` the lane operations are NumLean's methods (the rounding bounds
  with unit roundoff `0`);
* `Cx.Internal.tensorRingOpsLanes_complex_eq`: over `ℂ` the structure is every lawful `TensorRingOps`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx.Internal

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] [ComplexPairArith R K]

/-- **The exact-order complex kernels satisfy the rounding law** `LawfulRoundingComplexTensorRingOps`: they are
the generic instance. -/
theorem lawfulRoundingComplexTensorRingOps_exact :
    @LawfulRoundingComplexTensorRingOps Ks K R _ _ _ _ _ (tensorRingOps (R := R)) :=
  tensorRingOps_eq_generic (R := R) (Ks := Ks) (K := K) ▸ ArrayType.lawfulRoundingComplexTensorRingOps

/-- **The rounding law of the complex kernels by lanes**: `LawfulRoundingComplexTensorRingOps Ks K` for
`Cx.tensorRingOpsLanes`, every field as the class states it, where adding a zero is exact. -/
theorem lawfulRoundingComplexTensorRingOpsLanes (h0 : AddZeroExact R) (tune : DeviceTune := {})
    (fused : Bool := false) :
    @LawfulRoundingComplexTensorRingOps Ks K R _ _ _ _ _ (tensorRingOpsLanes (R := R) tune fused) :=
  have L := lawfulRoundingComplexTensorRingOps_exact (R := R) (K := K) (Ks := Ks)
  letI : TensorRingOps Ks K := tensorRingOpsLanes (R := R) tune fused
  { tensorSum_error_le := fun {_ _ shape} xs xmap =>
      Ops.Internal.csumByLanes_error_le h0 _ (KernelLang.Lemmas.reduceGroups_pos _ shape.numel) xs xmap
    tensorDot_error_le := fun {_ _ _ shape} xs xmap ys ymap =>
      Ops.Internal.cdotByLanes_error_le h0 _ (KernelLang.Lemmas.reduceGroups_pos _ shape.numel) xs xmap ys ymap
    tensorScal_error_le := fun a xs xmap hxmap i => L.tensorScal_error_le a xs xmap hxmap i
    tensorMul_error_le := fun xs xmap ys ymap hymap i => L.tensorMul_error_le xs xmap ys ymap hymap i
    tensorAxpy_error_le := fun a xs xmap ys ymap hymap i => L.tensorAxpy_error_le a xs xmap ys ymap hymap i
    tensorAxpySelf_error_le := fun a data srcMap dstMap hdst h i =>
      L.tensorAxpySelf_error_le a data srcMap dstMap hdst h i
    tensorGer_error_le := fun alpha x xmap y ymap A amap hamap i j => by
      -- the launch over the entries is `cger`, the update of the exact-order structure
      have e : (TensorRingOps.tensorGer (Ks := Ks) alpha x xmap y ymap A amap hamap)
          = Ops.cger alpha x xmap y ymap A amap hamap :=
        Ops.Internal.cgerByEntry_eq alpha x xmap y ymap A amap hamap
      intro u μ κ out
      rw [show out = (Ops.cger alpha x xmap y ymap A amap hamap).atLayout amap (i.prod j) from
        congrArg (fun T => T.atLayout amap (i.prod j)) e]
      exact L.tensorGer_error_le alpha x xmap y ymap A amap hamap i j
    tensorGemv_error_le := fun {_ _ _ _ _ rows _} conjA alpha beta A amap x xmap y ymap hymap i =>
      Ops.Internal.cgemvByLanes_error_le h0 conjA alpha beta A amap x xmap y ymap hymap i
        (Ops.gemvLanesD rows.numel tune)
    tensorGemm_error_le := fun conjA conjB alpha beta A amap B bmap C cmap hcmap b i j => by
      cases fused
      swap
      · exact Ops.Internal.cgemmFused_error_le conjA conjB alpha beta A amap B bmap C cmap hcmap b i j tune
      intro N u γ μ κ out
      have e : out = (Ops.cgemm conjA conjB alpha beta A amap B bmap C cmap hcmap).atLayout cmap
          (b.prod (i.prod j)) :=
        congrArg (fun T => T.atLayout cmap (b.prod (i.prod j)))
          (Ops.Internal.cgemmByTiles_eq_cgemm (R := R) conjA conjB alpha beta A amap B bmap C cmap hcmap tune)
      rw [e]
      exact L.tensorGemm_error_le conjA conjB alpha beta A amap B bmap C cmap hcmap b i j
    tensorGemvNew_error_le := fun {_ _ _ _ rows _} conjA alpha A amap x xmap i =>
      Ops.Internal.cgemvNewByLanes_error_le h0 conjA alpha A amap x xmap i (Ops.gemvLanesD rows.numel tune)
    tensorGemmNew_error_le := fun conjA conjB alpha A amap B bmap b i j => by
      cases fused
      swap
      · exact Ops.Internal.cgemmNewFused_error_le conjA conjB alpha A amap B bmap b i j tune
      intro N u γ μ κ out
      have e : out = (Ops.cgemmNew conjA conjB alpha A amap B bmap)[IndexType.toFin (b.prod (i.prod j))] :=
        congrArg (fun T => T[IndexType.toFin (b.prod (i.prod j))])
          (Ops.Internal.cgemmNewByTiles_eq_cgemmNew (R := R) conjA conjB alpha A amap B bmap tune)
      rw [e]
      exact L.tensorGemmNew_error_le conjA conjB alpha A amap B bmap b i j }

end Cx.Internal

/-! ### The exact model -/

namespace Ops.Internal

open NumLean.KernelLang.Ops.Lemmas NumLean.KernelLang.Ops.Internal

variable {Rs Ks : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [ArrayType Rs ℝ] [ArrayType Ks ℂ]
  [HasDefaultFlatRepr ℝ Rs] [HasDefaultFlatRepr ℂ Ks] [PairStorage ℝ ℂ Rs Ks] [KernelOps ℝ]

/-- Adding a zero is exact over `ℝ`. -/
theorem addZeroExact_real : AddZeroExact ℝ :=
  AddZeroExact.of_unitRoundoff_eq_zero unitRoundoff_real

/-- Every complex number is finite. -/
theorem isFinite_complex (z : ℂ) : RCOps.IsFinite z := ⟨LawfulROps.isFinite _, LawfulROps.isFinite _⟩

/-- The bounds of a sum are valid over `ℝ`: the unit roundoff is `0`. -/
theorem gammaValid_real (k : ℕ) : Rounding.GammaValid (unitRoundoff ℝ) k := by
  simp [Rounding.GammaValid, unitRoundoff_real]

/-- A tensor read through a layout at the index a position of the range comes from: the entry at the position. -/
theorem atLayout_rangeNatInv {q : Rank} {shape : Shape q} {n : Nat} (T : Tensor ℂ (Fin n)) (ymap : Layout shape h(n))
    (idx : Nat) (h : idx ∈ ymap.rangeNat) (hidx : idx < n) :
    T.atLayout ymap (ymap.rangeNatInv idx h) = T[idx] := by
  simp only [Tensor.Lemmas.atLayout_def, FinHTupleMap.Lemmas.eval_rangeNatInv]

variable [TensorRingOps Ks ℂ] [LawfulTensorRingOps Ks ℂ]

section Reduce

variable {q : Rank} {shape : Shape q}

/-- **Over `ℂ`, `csumByLanes` is NumLean's `tensorSum`**, for a layout of any shape and every number of groups. -/
theorem csumByLanes_eq_tensorSum (G : Nat) (hG : 0 < G) {n : Nat} (xs : Tensor ℂ (Fin n)) (xmap : Layout shape h(n)) :
    csumByLanes G xs xmap = TensorRingOps.tensorSum (Ks := Ks) xs xmap := by
  have key := csumByLanes_error_le (R := ℝ) (K := ℂ) addZeroExact_real G hG xs xmap (isFinite_complex _)
    (gammaValid_real _)
  simp only [unitRoundoff_real, Rounding.gamma_zero_left, zero_mul, RCOps.toComplex_eq_self] at key
  rw [eq_of_sub_eq_zero (norm_le_zero_iff.mp key), TensorRingOps.tensorSum_eq_sum]
  rfl

/-- **Over `ℂ`, `cdotByLanes` is NumLean's `tensorDot`**, for layouts of any shape and every number of groups. -/
theorem cdotByLanes_eq_tensorDot (G : Nat) (hG : 0 < G) {n m : Nat} (xs : Tensor ℂ (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor ℂ (Fin m)) (ymap : Layout shape h(m)) :
    cdotByLanes G xs xmap ys ymap = TensorRingOps.tensorDot (Ks := Ks) xs xmap ys ymap := by
  have key := cdotByLanes_error_le (R := ℝ) (K := ℂ) addZeroExact_real G hG xs xmap ys ymap (isFinite_complex _)
    (gammaValid_real _)
  simp only [unitRoundoff_real, underflowBound_real, Rounding.gamma_zero_left, zero_mul, mul_zero, add_zero,
    RCOps.toComplex_eq_self, cdotAbsErr, Rounding.loopUnderflow] at key
  rw [eq_of_sub_eq_zero (norm_le_zero_iff.mp key), TensorRingOps.tensorDot_eq_sum]
  rfl

end Reduce

section Gemv

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **Over `ℂ`, `cgemvNewByLanes` is NumLean's `tensorGemvNew`**, for layouts over groups of axes of any rank and either
conjugation flag. -/
theorem cgemvNewByLanes_eq_tensorGemvNew {an xn : Nat} (conjA : Bool) (alpha : ℂ) (A : Tensor ℂ (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor ℂ (Fin xn)) (xmap : Layout cols h(xn)) (lg : Nat := 8) :
    cgemvNewByLanes conjA alpha A amap x xmap lg = TensorRingOps.tensorGemvNew (Ks := Ks) conjA alpha A amap x xmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  obtain ⟨t, rfl⟩ : ∃ t : FinHTuple rows, g = IndexType.toFin t :=
    ⟨IndexType.fromFin g, (IndexType.toFin_fromFin g).symm⟩
  have key := cgemvNewByLanes_error_le (R := ℝ) (K := ℂ) addZeroExact_real conjA alpha A amap x xmap t lg
    (isFinite_complex _) (gammaValid_real _)
  simp only [unitRoundoff_real, underflowBound_real, Rounding.gamma_zero_left, zero_mul, mul_zero, add_zero,
    mul_one, sub_self, RCOps.toComplex_eq_self, cdotAbsErr, cmulRelErr, cmulAbsErr, Rounding.loopUnderflow] at key
  rw [eq_of_sub_eq_zero (norm_le_zero_iff.mp key), TensorRingOps.getElem_tensorGemvNew]
  rfl

open Classical in
/-- **Over `ℂ`, `cgemvByLanes` is NumLean's `tensorGemv`**, for layouts of any rank, either conjugation flag, and
`beta` given or not. -/
theorem cgemvByLanes_eq_tensorGemv {an xn yn : Nat} (conjA : Bool) (alpha : ℂ) (beta : Option ℂ) (A : Tensor ℂ (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor ℂ (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor ℂ (Fin yn)) (ymap : Layout rows h(yn)) (hy : ymap.Injective) (lg : Nat := 8) :
    cgemvByLanes conjA alpha beta A amap x xmap y ymap hy lg
      = TensorRingOps.tensorGemv (Ks := Ks) conjA alpha beta A amap x xmap y ymap hy := by
  refine Tensor.Lemmas.ext fun j => ?_
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat,
    TensorRingOps.getElem_tensorGemv]
  by_cases h : j.val ∈ ymap.rangeNat
  · rw [dite_eq_left h, ← atLayout_rangeNatInv (cgemvByLanes conjA alpha beta A amap x xmap y ymap hy lg) ymap j.val h
      j.isLt]
    have key := cgemvByLanes_error_le (R := ℝ) (K := ℂ) addZeroExact_real conjA alpha beta A amap x xmap y ymap hy
      (ymap.rangeNatInv j.val h) lg (isFinite_complex _) (gammaValid_real _)
    simp only [unitRoundoff_real, underflowBound_real, Rounding.gamma_zero_left, zero_mul, mul_zero, add_zero,
      mul_one, sub_self, RCOps.toComplex_eq_self, cdotAbsErr, cmulRelErr, cmulAbsErr, Rounding.loopUnderflow] at key
    rw [eq_of_sub_eq_zero (norm_le_zero_iff.mp key), atLayout_rangeNatInv y ymap j.val h j.isLt]
    cases beta with
    | none =>
      simp only [Option.map_none, Option.getD_none, zero_mul, add_zero]
      rfl
    | some β => rfl
  · rw [dite_eq_right h]
    unfold cgemvByLanes
    rw [getElem_cscatterOpt, dite_eq_right h]

end Gemv

end Ops.Internal

namespace Cx.Internal

variable {Rs Ks : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [ArrayType Rs ℝ] [ArrayType Ks ℂ]
  [HasDefaultFlatRepr ℝ Rs] [HasDefaultFlatRepr ℂ Ks] [PairStorage ℝ ℂ Rs Ks] [KernelOps ℝ]

/-- **Over `ℂ` the structure of the lane kernels is every lawful `TensorRingOps`**: equal to it, field by field. -/
theorem tensorRingOpsLanes_complex_eq (tune : DeviceTune := {}) [inst : TensorRingOps Ks ℂ]
    [LawfulTensorRingOps Ks ℂ] :
    (tensorRingOpsLanes (R := ℝ) tune : TensorRingOps Ks ℂ) = inst := by
  refine TensorRingOps.Lemmas.ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · funext r n shape xs xmap
    exact Ops.Internal.csumByLanes_eq_tensorSum _ (KernelLang.Lemmas.reduceGroups_pos _ shape.numel) xs xmap
  · funext r m n shape a xs xmap ys ymap hymap
    exact Ops.Internal.caxpy_eq_tensorAxpy a xs xmap ys ymap hymap
  · funext r n shape a data srcMap dstMap hdst h
    exact Ops.Internal.caxpySelf_eq_tensorAxpySelf a data srcMap dstMap hdst h
  · funext r n shape a xs xmap hxmap
    exact Ops.Internal.cscal_eq_tensorScal a xs xmap hxmap
  · funext r m n shape xs xmap ys ymap
    exact Ops.Internal.cdotByLanes_eq_tensorDot _ (KernelLang.Lemmas.reduceGroups_pos _ shape.numel) xs xmap ys ymap
  · funext r m n shape xs xmap ys ymap hymap
    exact Ops.Internal.cmul_eq_tensorMul xs xmap ys ymap hymap
  · funext an xn yn ra rc rows cols conjA alpha beta A amap x xmap y ymap hymap
    exact Ops.Internal.cgemvByLanes_eq_tensorGemv conjA alpha beta A amap x xmap y ymap hymap _
  · funext an xn yn rr rc rows cols alpha x xmap y ymap A amap hamap
    exact (Ops.Internal.cgerByEntry_eq alpha x xmap y ymap A amap hamap).trans
      (Ops.Internal.cger_eq_tensorGer alpha x xmap y ymap A amap hamap)
  · funext an bn cn rb ri rj rk bs is js ks conjA conjB alpha beta A amap B bmap C cmap hcmap
    exact (Ops.Internal.cgemmByTiles_eq_cgemm (R := ℝ) conjA conjB alpha beta A amap B bmap C cmap hcmap tune).trans
      (Ops.Internal.cgemm_eq_tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap)
  · funext an xn ra rc rows cols conjA alpha A amap x xmap
    exact Ops.Internal.cgemvNewByLanes_eq_tensorGemvNew conjA alpha A amap x xmap _
  · funext an bn rb ri rj rk bs is js ks conjA conjB alpha A amap B bmap
    exact (Ops.Internal.cgemmNewByTiles_eq_cgemmNew (R := ℝ) conjA conjB alpha A amap B bmap tune).trans
      (Ops.Internal.cgemmNew_eq_tensorGemmNew conjA conjB alpha A amap B bmap)

end Cx.Internal

end NumLean.KernelLang
