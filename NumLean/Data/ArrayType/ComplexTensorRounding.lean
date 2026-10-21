module

public import NumLean.Data.ArrayType.TensorAlgebra
public import NumLean.Data.Vector.TensorAlgebra.Foldl
public import NumLean.Interfaces.Rounding.ComplexTensorRingOps
public import NumLean.Interfaces.Rounding.RCOpsLoop

@[expose] public section

/-!
# Complex kernel bounds of the generic `ArrayType` kernels (norm form)

The statements of the fields `tensorSum_error_le`, `tensorDot_error_le`, `tensorScal_error_le`,
`tensorMul_error_le`, `tensorAxpy_error_le`, `tensorAxpySelf_error_le`, `tensorGer_error_le`,
`tensorGemv_error_le` and `tensorGemm_error_le` of
`LawfulRoundingComplexTensorRingOps`, for the generic definitions `ArrayType.tensorSum`, … (the
logical bodies of the generic `TensorRingOps` instance and of the `Complex64` native kernels).
The sum and dot are left folds (`Vector.tensorSum_eq_foldl`, `Vector.tensorDot_eq_foldl`) bounded
by the complex list lemmas of `RCOpsLoop`; the elementwise kernels are rewritten with the
tuple-indexed `Vector.getElem_tensor*_eval` and bounded by the scalar norm lemmas of `RCOpsNorm`;
the gemv/gemm entries are `Vector.getElem_tensorGemv_eq_foldl`/`getElem_tensorGemm_eq_foldl` and
`LawfulRoundingRCOps.norm_affine_foldl_mul_error_le`.
`tensorDot` needs no `hstar`: it is sesquilinear, with exact value `∑ conj x̃ᵢ ỹᵢ`.
-/

namespace NumLean

namespace ArrayType

open Tensor Interfaces Algebra IndexType

variable {Ks : Type} {K : Type} {R : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [ROps R]
  [ToReal R] [RCOps R K] [LawfulRoundingROps R] [LawfulRoundingRCOps K]

theorem tensorSum_norm_error_le {r : Rank} {n : Nat} {shape : Shape r}
  (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
  (ROps.isFinite (RCOps.re (ArrayType.tensorSum xs xmap)) = true ∧
    ROps.isFinite (RCOps.im (ArrayType.tensorSum xs xmap)) = true) →
  (((shape.numel - 1 : ℕ) : ℝ) * unitRoundoff R < 1) →
  ‖RCOps.toComplex (ArrayType.tensorSum xs xmap) -
      ∑ j : Fin shape.numel,
        let j := fromFin (I := FinHTuple shape) j
        RCOps.toComplex (xs[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ ≤
    Rounding.gamma (unitRoundoff R) (shape.numel - 1) *
      ∑ j : Fin shape.numel,
        let j := fromFin (I := FinHTuple shape) j
        ‖RCOps.toComplex (xs[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ := by
  intro hfin hn
  obtain ⟨hre, him⟩ := hfin
  rw [ArrayType.tensorSum_eq, Vector.tensorSum_eq_foldl] at hre him ⊢
  have key := LawfulRoundingRCOps.norm_foldl_zero_add_error_le
    (NumLean.entries ((0 : Shape r)...shape)) (fun i => xs.toVector[xmap i.1]) hre him
    (by rwa [FinHTuple.length_entries_zeroRange])
  rw [FinHTuple.length_entries_zeroRange] at key
  rw [FinHTuple.sum_map_entries_zeroRange shape
    (fun i => RCOps.toComplex (xs.toVector[xmap i.1]))] at key
  rw [FinHTuple.sum_map_entries_zeroRange shape
    (fun i => ‖RCOps.toComplex (xs.toVector[xmap i.1])‖)] at key
  convert key using 4
  · exact congrArg RCOps.toComplex (Tensor.getElem_nat_eq_getElem_toVector xs _ _)
  · exact congrArg (fun z => ‖RCOps.toComplex z‖) (Tensor.getElem_nat_eq_getElem_toVector xs _ _)

theorem tensorDot_norm_error_le {r : Rank} {m n : Nat} {shape : Shape r}
  (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
  (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
  (ROps.isFinite (RCOps.re (ArrayType.tensorDot xs xmap ys ymap)) = true ∧
    ROps.isFinite (RCOps.im (ArrayType.tensorDot xs xmap ys ymap)) =
      true) →
  (((shape.numel + 2 : ℕ) : ℝ) * unitRoundoff R < 1) →
  ‖RCOps.toComplex (ArrayType.tensorDot xs xmap ys ymap) -
      ∑ j : Fin shape.numel,
        let j := fromFin (I := FinHTuple shape) j
        (starRingEnd ℂ) (RCOps.toComplex (xs[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) *
          RCOps.toComplex (ys[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ ≤
    Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (shape.numel + 1) *
        (∑ j : Fin shape.numel,
          let j := fromFin (I := FinHTuple shape) j
          ‖RCOps.toComplex (xs[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ *
            ‖RCOps.toComplex (ys[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖) +
      Real.sqrt 2 * ((1 + Rounding.gamma (unitRoundoff R) (shape.numel - 1)) * shape.numel *
        (2 * (1 + unitRoundoff R) * underflowBound R)) := by
  intro hfin hn
  obtain ⟨hre, him⟩ := hfin
  rw [ArrayType.tensorDot_eq, Vector.tensorDot_eq_foldl] at hre him ⊢
  have key := LawfulRoundingRCOps.norm_foldl_zero_add_star_mul_error_le
    (NumLean.entries ((0 : Shape r)...shape)) (fun i => xs.toVector[xmap i.1])
    (fun i => ys.toVector[ymap i.1]) hre him (by rwa [FinHTuple.length_entries_zeroRange])
  rw [FinHTuple.length_entries_zeroRange] at key
  rw [FinHTuple.sum_map_entries_zeroRange shape
    (fun i => (starRingEnd ℂ) (RCOps.toComplex (xs.toVector[xmap i.1])) *
      RCOps.toComplex (ys.toVector[ymap i.1]))] at key
  rw [FinHTuple.sum_map_entries_zeroRange shape
    (fun i => ‖RCOps.toComplex (xs.toVector[xmap i.1])‖ *
      ‖RCOps.toComplex (ys.toVector[ymap i.1])‖)] at key
  convert key using 4
  · exact congrArg₂ (fun a b => (starRingEnd ℂ) (RCOps.toComplex a) * RCOps.toComplex b)
      (Tensor.getElem_nat_eq_getElem_toVector xs _ _) (Tensor.getElem_nat_eq_getElem_toVector ys _ _)
  · exact congrArg₂ (fun a b => ‖RCOps.toComplex a‖ * ‖RCOps.toComplex b‖)
      (Tensor.getElem_nat_eq_getElem_toVector xs _ _) (Tensor.getElem_nat_eq_getElem_toVector ys _ _)

theorem tensorScal_norm_error_le {r : Rank} {n : Nat} {shape : Shape r} (a : K)
  (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
  (i : FinHTuple shape) :
  (ROps.isFinite (RCOps.re ((ArrayType.tensorScal a xs xmap
      hxmap)[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true ∧
    ROps.isFinite (RCOps.im ((ArrayType.tensorScal a xs xmap
      hxmap)[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true) →
  (2 * unitRoundoff R < 1) →
  ‖RCOps.toComplex ((ArrayType.tensorScal a xs xmap
      hxmap)[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
      RCOps.toComplex a * RCOps.toComplex (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ ≤
    Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2 * ‖RCOps.toComplex a‖ *
        ‖RCOps.toComplex (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
      Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R) := by
  intro hfin hu2
  obtain ⟨hre, him⟩ := hfin
  have e : (ArrayType.tensorScal a xs xmap hxmap)[(xmap i : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)
      = a * xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
    rw [Tensor.getElem_nat_eq_getElem_toVector, ArrayType.toVector_tensorScal,
      Vector.getElem_tensorScal_eval, Tensor.getElem_nat_eq_getElem_toVector]
  rw [e] at hre him ⊢
  exact LawfulRoundingRCOps.norm_mul_error_le _ _ hre him hu2

theorem tensorMul_norm_error_le {r : Rank} {m n : Nat} {shape : Shape r}
  (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
  (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
  (i : FinHTuple shape) :
  (ROps.isFinite (RCOps.re ((ArrayType.tensorMul xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true ∧
    ROps.isFinite (RCOps.im ((ArrayType.tensorMul xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true) →
  (2 * unitRoundoff R < 1) →
  ‖RCOps.toComplex ((ArrayType.tensorMul xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
      RCOps.toComplex (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
        RCOps.toComplex (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ ≤
    Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2 *
        ‖RCOps.toComplex (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ *
        ‖RCOps.toComplex (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
      Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R) := by
  intro hfin hu2
  obtain ⟨hre, him⟩ := hfin
  have e : (ArrayType.tensorMul xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
      = ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
        * xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
    rw [Tensor.getElem_nat_eq_getElem_toVector, ArrayType.toVector_tensorMul,
      Vector.getElem_tensorMul_eval, Tensor.getElem_nat_eq_getElem_toVector,
      Tensor.getElem_nat_eq_getElem_toVector]
  rw [e] at hre him ⊢
  exact LawfulRoundingRCOps.norm_mul_error_le _ _ hre him hu2

theorem tensorAxpy_norm_error_le {r : Rank} {m n : Nat} {shape : Shape r} (a : K)
  (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
  (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
  (i : FinHTuple shape) :
  (ROps.isFinite (RCOps.re ((ArrayType.tensorAxpy a xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true ∧
    ROps.isFinite (RCOps.im ((ArrayType.tensorAxpy a xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true) →
  (2 * unitRoundoff R < 1) →
  ‖RCOps.toComplex ((ArrayType.tensorAxpy a xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
      (RCOps.toComplex (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) +
        RCOps.toComplex a * RCOps.toComplex (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))‖ ≤
    ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) - 1) *
        ‖RCOps.toComplex a‖ *
        ‖RCOps.toComplex (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
      unitRoundoff R * ‖RCOps.toComplex (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
      (1 + unitRoundoff R) * (Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R)) := by
  intro hfin hu2
  obtain ⟨hre, him⟩ := hfin
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have e : (ArrayType.tensorAxpy a xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
      = ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
        + a * xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
    rw [Tensor.getElem_nat_eq_getElem_toVector, ArrayType.toVector_tensorAxpy,
      Vector.getElem_tensorAxpy_eval, Tensor.getElem_nat_eq_getElem_toVector,
      Tensor.getElem_nat_eq_getElem_toVector]
  rw [e] at hre him ⊢
  have hre2 := (LawfulRoundingROps.isFinite_add (by rwa [LawfulRoundingRCOps.re_add] at hre)).2
  have him2 := (LawfulRoundingROps.isFinite_add (by rwa [LawfulRoundingRCOps.im_add] at him)).2
  have h1 := LawfulRoundingRCOps.norm_mul_error_le _ _ hre2 him2 hu2
  have h2 := LawfulRoundingRCOps.norm_add_error_le_of_approx_right _ _
    (RCOps.toComplex (a) * RCOps.toComplex (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) hre him
  have h3 : ‖RCOps.toComplex (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) + RCOps.toComplex (a) * RCOps.toComplex (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ ≤
      ‖RCOps.toComplex (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ + ‖RCOps.toComplex (a)‖ * ‖RCOps.toComplex (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
  have hμ : 0 ≤ Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2 :=
    mul_nonneg (Real.sqrt_nonneg _) (Rounding.gamma_nonneg hu (n := 2) (by simpa using hu2))
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + unitRoundoff R),
    mul_le_mul_of_nonneg_left h3 hu]

theorem tensorAxpySelf_norm_error_le {r : Rank} {n : Nat} {shape : Shape r} (a : K)
  (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
  (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
  (i : FinHTuple shape) :
  (ROps.isFinite (RCOps.re ((ArrayType.tensorAxpySelf a data srcMap dstMap
      hdst h)[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true ∧
    ROps.isFinite (RCOps.im ((ArrayType.tensorAxpySelf a data srcMap dstMap
      hdst h)[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true) →
  (2 * unitRoundoff R < 1) →
  ‖RCOps.toComplex ((ArrayType.tensorAxpySelf a data srcMap dstMap hdst
        h)[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
      (RCOps.toComplex (data[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) +
        RCOps.toComplex a * RCOps.toComplex (data[(srcMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))‖ ≤
    ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) - 1) *
        ‖RCOps.toComplex a‖ *
        ‖RCOps.toComplex (data[(srcMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
      unitRoundoff R * ‖RCOps.toComplex (data[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
      (1 + unitRoundoff R) * (Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R)) := by
  intro hfin hu2
  obtain ⟨hre, him⟩ := hfin
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have e : (ArrayType.tensorAxpySelf a data srcMap dstMap hdst
      h)[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
      = data[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
        + a * data[(srcMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
    rw [Tensor.getElem_nat_eq_getElem_toVector, ArrayType.toVector_tensorAxpySelf,
      Vector.getElem_tensorAxpySelf_eval, Tensor.getElem_nat_eq_getElem_toVector,
      Tensor.getElem_nat_eq_getElem_toVector]
  rw [e] at hre him ⊢
  have hre2 := (LawfulRoundingROps.isFinite_add (by rwa [LawfulRoundingRCOps.re_add] at hre)).2
  have him2 := (LawfulRoundingROps.isFinite_add (by rwa [LawfulRoundingRCOps.im_add] at him)).2
  have h1 := LawfulRoundingRCOps.norm_mul_error_le _ _ hre2 him2 hu2
  have h2 := LawfulRoundingRCOps.norm_add_error_le_of_approx_right _ _
    (RCOps.toComplex (a) * RCOps.toComplex (data[(srcMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) hre him
  have h3 : ‖RCOps.toComplex (data[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) + RCOps.toComplex (a) * RCOps.toComplex (data[(srcMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ ≤
      ‖RCOps.toComplex (data[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ + ‖RCOps.toComplex (a)‖ * ‖RCOps.toComplex (data[(srcMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
  have hμ : 0 ≤ Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2 :=
    mul_nonneg (Real.sqrt_nonneg _) (Rounding.gamma_nonneg hu (n := 2) (by simpa using hu2))
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + unitRoundoff R),
    mul_le_mul_of_nonneg_left h3 hu]

theorem tensorGer_norm_error_le {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
  (alpha : K)
  (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
  (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn))
  (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
  (hamap : amap.Injective) (i : FinHTuple rows) (j : FinHTuple cols) :
  (ROps.isFinite (RCOps.re ((ArrayType.tensorGer alpha x xmap y ymap A amap
      hamap)[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true ∧
    ROps.isFinite (RCOps.im ((ArrayType.tensorGer alpha x xmap y ymap A amap
      hamap)[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true) →
  (2 * unitRoundoff R < 1) →
  ‖RCOps.toComplex ((ArrayType.tensorGer alpha x xmap y ymap A amap
        hamap)[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
      (RCOps.toComplex (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) +
        RCOps.toComplex alpha * RCOps.toComplex (x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
          RCOps.toComplex (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))‖ ≤
    ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) ^ 2 - 1) *
        ‖RCOps.toComplex alpha‖ *
        ‖RCOps.toComplex (x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ *
        ‖RCOps.toComplex (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
      unitRoundoff R * ‖RCOps.toComplex (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
      (1 + unitRoundoff R) *
        ((1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) *
            ‖RCOps.toComplex (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ + 1) *
        (Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R)) := by
  intro hfin hu2
  obtain ⟨hre, him⟩ := hfin
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have e : (ArrayType.tensorGer alpha x xmap y ymap A amap
      hamap)[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
      = A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
        + alpha * x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
          * y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
    rw [Tensor.getElem_nat_eq_getElem_toVector, ArrayType.toVector_tensorGer,
      Vector.getElem_tensorGer_eval, Tensor.getElem_nat_eq_getElem_toVector,
      Tensor.getElem_nat_eq_getElem_toVector, Tensor.getElem_nat_eq_getElem_toVector]
  rw [e] at hre him ⊢
  have hre' := (LawfulRoundingROps.isFinite_add (by rwa [LawfulRoundingRCOps.re_add] at hre)).2
  have him' := (LawfulRoundingROps.isFinite_add (by rwa [LawfulRoundingRCOps.im_add] at him)).2
  obtain ⟨hre1, him1, -, -⟩ := LawfulRoundingRCOps.isFinite_of_isFinite_re_mul _ _ hre'
  have h1 := LawfulRoundingRCOps.norm_mul_error_le alpha (x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) hre1 him1 hu2
  have h2 := LawfulRoundingRCOps.norm_mul_error_le_of_approx (alpha * x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))
    (RCOps.toComplex alpha * RCOps.toComplex (x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) h1 hre' him' hu2
  have h3 := LawfulRoundingRCOps.norm_add_error_le_of_approx_right (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))
    (alpha * x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) * y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))
    (RCOps.toComplex alpha * RCOps.toComplex (x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) * RCOps.toComplex (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) hre him
  have hc : ‖RCOps.toComplex alpha * RCOps.toComplex (x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ =
      ‖RCOps.toComplex alpha‖ * ‖RCOps.toComplex (x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ := norm_mul _ _
  rw [hc] at h2
  have h5 : ‖RCOps.toComplex (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) +
      RCOps.toComplex alpha * RCOps.toComplex (x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) * RCOps.toComplex (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ ≤
      ‖RCOps.toComplex (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
      ‖RCOps.toComplex alpha‖ * ‖RCOps.toComplex (x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ * ‖RCOps.toComplex (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
  have hμ : 0 ≤ Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2 :=
    mul_nonneg (Real.sqrt_nonneg _) (Rounding.gamma_nonneg hu (n := 2) (by simpa using hu2))
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + unitRoundoff R),
    mul_le_mul_of_nonneg_left h5 hu]

theorem tensorGemv_norm_error_le {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
  (alpha beta : K)
  (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
  (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
  (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
  (hymap : ymap.Injective) (i : FinHTuple rows) :
  (ROps.isFinite (RCOps.re ((ArrayType.tensorGemv alpha beta A amap x xmap
      y ymap hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true ∧
    ROps.isFinite (RCOps.im ((ArrayType.tensorGemv alpha beta A amap x xmap
      y ymap hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true) →
  (((cols.numel + 2 : ℕ) : ℝ) * unitRoundoff R < 1) →
  ‖RCOps.toComplex ((ArrayType.tensorGemv alpha beta A amap x xmap y ymap
        hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
      (RCOps.toComplex alpha *
          (∑ j : Fin cols.numel,
            let j := fromFin (I := FinHTuple cols) j
            RCOps.toComplex (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
              RCOps.toComplex (x[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) +
        RCOps.toComplex beta * RCOps.toComplex (y[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))‖ ≤
    ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) *
          (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (cols.numel + 1)) - 1) *
        ‖RCOps.toComplex alpha‖ *
        (∑ j : Fin cols.numel,
          let j := fromFin (I := FinHTuple cols) j
          ‖RCOps.toComplex (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ *
            ‖RCOps.toComplex (x[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖) +
      ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) - 1) *
        ‖RCOps.toComplex beta‖ *
        ‖RCOps.toComplex (y[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
      (1 + unitRoundoff R) *
        ((1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) * ‖RCOps.toComplex alpha‖ *
            (Real.sqrt 2 * ((1 + Rounding.gamma (unitRoundoff R) (cols.numel - 1)) * cols.numel *
              (2 * (1 + unitRoundoff R) * underflowBound R))) +
          2 * (Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R))) := by
  intro hfin hn
  obtain ⟨hre, him⟩ := hfin
  rw [Tensor.getElem_nat_eq_getElem_toVector, ArrayType.toVector_tensorGemv,
    Vector.getElem_tensorGemv_eq_foldl] at hre him ⊢
  have key := LawfulRoundingRCOps.norm_affine_foldl_mul_error_le
    (NumLean.entries ((0 : Shape rc)...cols))
    (fun a => A.toVector[(amap (i.prod (FinHTuple.ofEntry a)) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _))
    (fun a => x.toVector[(xmap (FinHTuple.ofEntry a) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _))
    alpha beta (y.toVector[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))
    hre him (by rwa [FinHTuple.length_entries_zeroRange])
  rw [FinHTuple.length_entries_zeroRange] at key
  rw [FinHTuple.sum_map_entries_zeroRange cols (fun a =>
    RCOps.toComplex (A.toVector[(amap (i.prod (FinHTuple.ofEntry a)) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)) *
    RCOps.toComplex (x.toVector[(xmap (FinHTuple.ofEntry a) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)))] at key
  rw [FinHTuple.sum_map_entries_zeroRange cols (fun a =>
    ‖RCOps.toComplex (A.toVector[(amap (i.prod (FinHTuple.ofEntry a)) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _))‖ *
    ‖RCOps.toComplex (x.toVector[(xmap (FinHTuple.ofEntry a) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _))‖)] at key
  convert key using 6
  · exact congrArg₂ (fun a b => RCOps.toComplex a * RCOps.toComplex b)
      (Tensor.getElem_nat_eq_getElem_toVector A _ _) (Tensor.getElem_nat_eq_getElem_toVector x _ _)
  · exact Tensor.getElem_nat_eq_getElem_toVector y _ _
  · exact congrArg₂ (fun a b => ‖RCOps.toComplex a‖ * ‖RCOps.toComplex b‖)
      (Tensor.getElem_nat_eq_getElem_toVector A _ _) (Tensor.getElem_nat_eq_getElem_toVector x _ _)
  · exact Tensor.getElem_nat_eq_getElem_toVector y _ _

theorem tensorGemm_norm_error_le {an bn cn : Nat} {ri rj rk : Rank} {is : Shape ri} {js : Shape rj}
  {ks : Shape rk}
  (alpha beta : K)
  (A : Tensor K (Fin an)) (amap : Layout (.prod is ks) h(an))
  (B : Tensor K (Fin bn)) (bmap : Layout (.prod ks js) h(bn))
  (C : Tensor K (Fin cn)) (cmap : Layout (.prod is js) h(cn))
  (hcmap : cmap.Injective) (i : FinHTuple is) (j : FinHTuple js) :
  (ROps.isFinite (RCOps.re ((ArrayType.tensorGemm alpha beta A amap B bmap
      C cmap hcmap)[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true ∧
    ROps.isFinite (RCOps.im ((ArrayType.tensorGemm alpha beta A amap B bmap
      C cmap hcmap)[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) = true) →
  (((ks.numel + 2 : ℕ) : ℝ) * unitRoundoff R < 1) →
  ‖RCOps.toComplex ((ArrayType.tensorGemm alpha beta A amap B bmap C cmap
        hcmap)[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
      (RCOps.toComplex alpha *
          (∑ k : Fin ks.numel,
            let k := fromFin (I := FinHTuple ks) k
            RCOps.toComplex (A[(amap (i.prod k) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
              RCOps.toComplex (B[(bmap (k.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) +
        RCOps.toComplex beta * RCOps.toComplex (C[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))‖ ≤
    ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) *
          (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (ks.numel + 1)) - 1) *
        ‖RCOps.toComplex alpha‖ *
        (∑ k : Fin ks.numel,
          let k := fromFin (I := FinHTuple ks) k
          ‖RCOps.toComplex (A[(amap (i.prod k) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ *
            ‖RCOps.toComplex (B[(bmap (k.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖) +
      ((1 + unitRoundoff R) * (1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) - 1) *
        ‖RCOps.toComplex beta‖ *
        ‖RCOps.toComplex (C[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))‖ +
      (1 + unitRoundoff R) *
        ((1 + Real.sqrt 2 * Rounding.gamma (unitRoundoff R) 2) * ‖RCOps.toComplex alpha‖ *
            (Real.sqrt 2 * ((1 + Rounding.gamma (unitRoundoff R) (ks.numel - 1)) * ks.numel *
              (2 * (1 + unitRoundoff R) * underflowBound R))) +
          2 * (Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R))) := by
  intro hfin hn
  obtain ⟨hre, him⟩ := hfin
  rw [Tensor.getElem_nat_eq_getElem_toVector, ArrayType.toVector_tensorGemm,
    Vector.getElem_tensorGemm_eq_foldl] at hre him ⊢
  have key := LawfulRoundingRCOps.norm_affine_foldl_mul_error_le
    (NumLean.entries ((0 : Shape rk)...ks))
    (fun a => A.toVector[(amap (i.prod (FinHTuple.ofEntry a)) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _))
    (fun a => B.toVector[(bmap ((FinHTuple.ofEntry a).prod j) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _))
    alpha beta (C.toVector[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))
    hre him (by rwa [FinHTuple.length_entries_zeroRange])
  rw [FinHTuple.length_entries_zeroRange] at key
  rw [FinHTuple.sum_map_entries_zeroRange ks (fun a =>
    RCOps.toComplex (A.toVector[(amap (i.prod (FinHTuple.ofEntry a)) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)) *
    RCOps.toComplex (B.toVector[(bmap ((FinHTuple.ofEntry a).prod j) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)))] at key
  rw [FinHTuple.sum_map_entries_zeroRange ks (fun a =>
    ‖RCOps.toComplex (A.toVector[(amap (i.prod (FinHTuple.ofEntry a)) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _))‖ *
    ‖RCOps.toComplex (B.toVector[(bmap ((FinHTuple.ofEntry a).prod j) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _))‖)] at key
  convert key using 6
  · exact congrArg₂ (fun a b => RCOps.toComplex a * RCOps.toComplex b)
      (Tensor.getElem_nat_eq_getElem_toVector A _ _) (Tensor.getElem_nat_eq_getElem_toVector B _ _)
  · exact Tensor.getElem_nat_eq_getElem_toVector C _ _
  · exact congrArg₂ (fun a b => ‖RCOps.toComplex a‖ * ‖RCOps.toComplex b‖)
      (Tensor.getElem_nat_eq_getElem_toVector A _ _) (Tensor.getElem_nat_eq_getElem_toVector B _ _)
  · exact Tensor.getElem_nat_eq_getElem_toVector C _ _

end ArrayType

end NumLean
