module

public import NumLean.Data.ArrayType.TensorAlgebra
public import NumLean.Data.Vector.TensorAlgebra.Foldl
public import NumLean.Interfaces.Rounding.TensorRingOps
public import NumLean.Mathlib.Rounding.Kernels
public import NumLean.Mathlib.Rounding.Loop

@[expose] public section

/-!
# Rounding bounds of the generic `ArrayType` kernels

`ArrayType.tensorSum` and `ArrayType.tensorDot` are the logical bodies of the generic
`TensorRingOps` instance (and of the `Complex64` native kernels): the `Vector` specifications,
which are left folds from `0` over `NumLean.entries (0...shape)` (`Vector.tensorSum_eq_foldl`,
`Vector.tensorDot_eq_foldl`). The bounds are the fields `tensorSum_error_le` and
`tensorDot_error_le` of `LawfulRoundingTensorRingOps`, proved from the loop toolkit
`NumLean/Mathlib/Rounding/Loop.lean`. `tensorDot` takes `hstar : ∀ a, star a = a`, discharged per
instance (real scalars).

The elementwise kernels `tensorScal`, `tensorMul`, `tensorAxpy`, `tensorAxpySelf` and `tensorGer`
are bounded at the tuple-indexed entries (`Vector.getElem_tensor*_eval`) by the single-step
bounds of `NumLean/Mathlib/Rounding/Kernels.lean`.
-/

namespace NumLean

namespace ArrayType

open Tensor Interfaces Algebra IndexType

variable {Ks R : Type} [ArrayType Ks R] [HasDefaultFlatRepr R Ks] [ROps R] [ToReal R]
  [LawfulRoundingROps R]

theorem tensorSum_error_le {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor R (Fin n)) (xmap : Layout shape h(n))
    (hfin : ROps.isFinite (ArrayType.tensorSum xs xmap) = true)
    (hn : (((shape.numel - 1 : ℕ) : ℝ) * unitRoundoff R < 1)) :
    |toReal (ArrayType.tensorSum xs xmap) -
        ∑ j : Fin shape.numel,
          let j := fromFin (I := FinHTuple shape) j
          toReal (xs[(xmap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| ≤
      Rounding.gamma (unitRoundoff R) (shape.numel - 1) *
        ∑ j : Fin shape.numel,
          let j := fromFin (I := FinHTuple shape) j
          |toReal (xs[(xmap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| := by
  rw [ArrayType.tensorSum_eq, Vector.tensorSum_eq_foldl] at hfin ⊢
  have key := Rounding.foldl_zero_add_error_le LawfulRoundingROps.isRoundingModel
    LawfulRoundingROps.toReal_zero LawfulRoundingROps.zero_add_exact
    (NumLean.entries ((0 : Shape r)...shape))
    (fun i => xs.toVector[xmap i.1]) hfin (by rwa [FinHTuple.length_entries_zeroRange])
  rw [FinHTuple.length_entries_zeroRange] at key
  rw [FinHTuple.sum_map_entries_zeroRange shape (fun i => toReal xs.toVector[xmap i.1])] at key
  rw [FinHTuple.sum_map_entries_zeroRange shape (fun i => |toReal xs.toVector[xmap i.1]|)] at key
  convert key using 4 
  · exact congrArg toReal (Tensor.getElem_nat_eq_getElem_toVector xs _ _)
  · exact congrArg (|toReal ·|) (Tensor.getElem_nat_eq_getElem_toVector xs _ _)

theorem tensorDot_error_le (hstar : ∀ a : R, star a = a) {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor R (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor R (Fin m)) (ymap : Layout shape h(m))
    (hfin : ROps.isFinite (ArrayType.tensorDot xs xmap ys ymap) = true)
    (hn : ((shape.numel : ℝ) * unitRoundoff R < 1)) :
    |toReal (ArrayType.tensorDot xs xmap ys ymap) -
        ∑ j : Fin shape.numel,
          let j := fromFin (I := FinHTuple shape) j
          toReal (xs[(xmap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
            toReal (ys[(ymap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| ≤
      Rounding.gamma (unitRoundoff R) shape.numel *
          (∑ j : Fin shape.numel,
            let j := fromFin (I := FinHTuple shape) j
            |toReal (xs[(xmap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
              toReal (ys[(ymap j)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
        (1 + Rounding.gamma (unitRoundoff R) (shape.numel - 1)) * shape.numel *
          underflowBound R := by
  rw [ArrayType.tensorDot_eq, Vector.tensorDot_eq_foldl] at hfin ⊢
  simp only [hstar] at hfin ⊢
  have key := Rounding.foldl_zero_add_mul_error_le LawfulRoundingROps.isRoundingModel
    LawfulRoundingROps.toReal_zero LawfulRoundingROps.zero_add_exact
    (NumLean.entries ((0 : Shape r)...shape))
    (fun i => xs.toVector[xmap i.1]) (fun i => ys.toVector[ymap i.1]) hfin
    (by rwa [FinHTuple.length_entries_zeroRange])
  rw [FinHTuple.length_entries_zeroRange] at key
  rw [FinHTuple.sum_map_entries_zeroRange shape
    (fun i => toReal xs.toVector[xmap i.1] * toReal ys.toVector[ymap i.1])] at key
  rw [FinHTuple.sum_map_entries_zeroRange shape
    (fun i => |toReal xs.toVector[xmap i.1] * toReal ys.toVector[ymap i.1]|)] at key
  convert key using 4
  · exact congrArg₂ (· * ·) (congrArg toReal (Tensor.getElem_nat_eq_getElem_toVector xs _ _))
      (congrArg toReal (Tensor.getElem_nat_eq_getElem_toVector ys _ _))
  · exact congrArg₂ (fun a b => |a * b|) (congrArg toReal (Tensor.getElem_nat_eq_getElem_toVector xs _ _))
      (congrArg toReal (Tensor.getElem_nat_eq_getElem_toVector ys _ _))

theorem tensorScal_error_le {r : Rank} {n : Nat} {shape : Shape r} (a : R)
    (xs : Tensor R (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (i : FinHTuple shape)
    (hfin : ROps.isFinite ((ArrayType.tensorScal a xs xmap hxmap)[(xmap i : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)) = true) :
    |toReal ((ArrayType.tensorScal a xs xmap hxmap)[(xmap i : Nat)]'
          (FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        toReal a * toReal (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| ≤
      unitRoundoff R * |toReal a * toReal (xs[(xmap i : Nat)]'
        (FinHTupleMap.eval_toScalar_lt_fin _ _))| +
        underflowBound R := by
  have e : (ArrayType.tensorScal a xs xmap hxmap)[(xmap i : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)
      = a * xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
    rw [Tensor.getElem_nat_eq_getElem_toVector, ArrayType.toVector_tensorScal,
      Vector.getElem_tensorScal_eval, Tensor.getElem_nat_eq_getElem_toVector]
  rw [e] at hfin ⊢
  exact LawfulRoundingROps.mul_error_le hfin

theorem tensorMul_error_le {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor R (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor R (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (i : FinHTuple shape)
    (hfin : ROps.isFinite ((ArrayType.tensorMul xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) = true) :
    |toReal ((ArrayType.tensorMul xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        toReal (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
          toReal (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| ≤
      unitRoundoff R * |toReal (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
          toReal (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| +
        underflowBound R := by
  have e : (ArrayType.tensorMul xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
      = ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
        * xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
    rw [Tensor.getElem_nat_eq_getElem_toVector, ArrayType.toVector_tensorMul,
      Vector.getElem_tensorMul_eval, Tensor.getElem_nat_eq_getElem_toVector,
      Tensor.getElem_nat_eq_getElem_toVector]
  rw [e] at hfin ⊢
  exact LawfulRoundingROps.mul_error_le hfin

theorem tensorAxpy_error_le {r : Rank} {m n : Nat} {shape : Shape r} (a : R)
    (xs : Tensor R (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor R (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (i : FinHTuple shape)
    (hfin : ROps.isFinite ((ArrayType.tensorAxpy a xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) = true)
    (hu : 2 * unitRoundoff R < 1) :
    |toReal ((ArrayType.tensorAxpy a xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (toReal (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) +
          toReal a * toReal (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))| ≤
      Rounding.gamma (unitRoundoff R) 2 *
          (|toReal a * toReal (xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| +
            |toReal (ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
        (1 + unitRoundoff R) * underflowBound R := by
  have e : (ArrayType.tensorAxpy a xs xmap ys ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
      = ys[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
        + a * xs[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
    rw [Tensor.getElem_nat_eq_getElem_toVector, ArrayType.toVector_tensorAxpy,
      Vector.getElem_tensorAxpy_eval, Tensor.getElem_nat_eq_getElem_toVector,
      Tensor.getElem_nat_eq_getElem_toVector]
  rw [e] at hfin ⊢
  exact LawfulRoundingROps.isRoundingModel.add_mul_error_le hfin hu

theorem tensorAxpySelf_error_le {r : Rank} {n : Nat} {shape : Shape r} (a : R)
    (data : Tensor R (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (i : FinHTuple shape)
    (hfin : ROps.isFinite ((ArrayType.tensorAxpySelf a data srcMap dstMap hdst
      h)[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) = true)
    (hu : 2 * unitRoundoff R < 1) :
    |toReal ((ArrayType.tensorAxpySelf a data srcMap dstMap hdst
      h)[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (toReal (data[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) +
          toReal a * toReal (data[(srcMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))| ≤
      Rounding.gamma (unitRoundoff R) 2 *
          (|toReal a * toReal (data[(srcMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| +
            |toReal (data[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
        (1 + unitRoundoff R) * underflowBound R := by
  have e : (ArrayType.tensorAxpySelf a data srcMap dstMap hdst
      h)[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
      = data[(dstMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
        + a * data[(srcMap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
    rw [Tensor.getElem_nat_eq_getElem_toVector, ArrayType.toVector_tensorAxpySelf,
      Vector.getElem_tensorAxpySelf_eval, Tensor.getElem_nat_eq_getElem_toVector,
      Tensor.getElem_nat_eq_getElem_toVector]
  rw [e] at hfin ⊢
  exact LawfulRoundingROps.isRoundingModel.add_mul_error_le hfin hu

theorem tensorGer_error_le {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : R)
    (x : Tensor R (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor R (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor R (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (hamap : amap.Injective) (i : FinHTuple rows) (j : FinHTuple cols)
    (hfin : ROps.isFinite ((ArrayType.tensorGer alpha x xmap y ymap A amap
      hamap)[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) = true)
    (hu : 3 * unitRoundoff R < 1) :
    |toReal ((ArrayType.tensorGer alpha x xmap y ymap A amap
      hamap)[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (toReal (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) +
          toReal alpha * toReal (x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
            toReal (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))| ≤
      Rounding.gamma (unitRoundoff R) 3 *
          (|toReal alpha * toReal (x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
              toReal (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| +
            |toReal (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
        (1 + unitRoundoff R) *
          ((1 + unitRoundoff R) *
              |toReal (y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))| + 1) *
          underflowBound R := by
  have e : (ArrayType.tensorGer alpha x xmap y ymap A amap
      hamap)[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
      = A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
        + alpha * x[(xmap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)
          * y[(ymap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
    rw [Tensor.getElem_nat_eq_getElem_toVector, ArrayType.toVector_tensorGer,
      Vector.getElem_tensorGer_eval, Tensor.getElem_nat_eq_getElem_toVector,
      Tensor.getElem_nat_eq_getElem_toVector, Tensor.getElem_nat_eq_getElem_toVector]
  rw [e] at hfin ⊢
  exact LawfulRoundingROps.isRoundingModel.add_mul_mul_error_le hfin hu

theorem tensorGemv_error_le {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor R (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor R (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (i : FinHTuple rows)
    (hfin : ROps.isFinite ((ArrayType.tensorGemv alpha beta A amap x xmap y ymap
      hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) = true)
    (hn : (((cols.numel + 2 : ℕ) : ℝ) * unitRoundoff R < 1)) :
    |toReal ((ArrayType.tensorGemv alpha beta A amap x xmap y ymap
          hymap)[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (toReal alpha *
            (∑ j : Fin cols.numel,
              let j := fromFin (I := FinHTuple cols) j
              toReal (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
                toReal (x[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) +
          toReal beta * toReal (y[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))| ≤
      Rounding.gamma (unitRoundoff R) (cols.numel + 2) *
          (|toReal alpha| *
              (∑ j : Fin cols.numel,
                let j := fromFin (I := FinHTuple cols) j
                |toReal (A[(amap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
                  toReal (x[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
            |toReal beta * toReal (y[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
        ((1 + unitRoundoff R) ^ 2 * (1 + Rounding.gamma (unitRoundoff R) (cols.numel - 1)) *
            |toReal alpha| * cols.numel + 2 * (1 + unitRoundoff R)) * underflowBound R := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, ArrayType.toVector_tensorGemv,
    Vector.getElem_tensorGemv_eq_foldl] at hfin ⊢
  have key := Rounding.affine_foldl_mul_error_le LawfulRoundingROps.isRoundingModel
    LawfulRoundingROps.toReal_zero LawfulRoundingROps.zero_add_exact
    (NumLean.entries ((0 : Shape rc)...cols))
    (fun a => A.toVector[(amap (i.prod (FinHTuple.ofEntry a)) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _))
    (fun a => x.toVector[(xmap (FinHTuple.ofEntry a) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _))
    alpha beta (y.toVector[(ymap i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))
    hfin (by rwa [FinHTuple.length_entries_zeroRange])
  rw [FinHTuple.length_entries_zeroRange] at key
  rw [FinHTuple.sum_map_entries_zeroRange cols (fun a =>
    toReal (A.toVector[(amap (i.prod (FinHTuple.ofEntry a)) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)) *
    toReal (x.toVector[(xmap (FinHTuple.ofEntry a) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)))] at key
  rw [FinHTuple.sum_map_entries_zeroRange cols (fun a =>
    |toReal (A.toVector[(amap (i.prod (FinHTuple.ofEntry a)) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)) *
    toReal (x.toVector[(xmap (FinHTuple.ofEntry a) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _))|)] at key
  convert key using 6
  · exact congrArg₂ (· * ·) (congrArg toReal (Tensor.getElem_nat_eq_getElem_toVector A _ _))
      (congrArg toReal (Tensor.getElem_nat_eq_getElem_toVector x _ _))
  · exact Tensor.getElem_nat_eq_getElem_toVector y _ _
  · exact congrArg₂ (fun a b => |a * b|)
      (congrArg toReal (Tensor.getElem_nat_eq_getElem_toVector A _ _))
      (congrArg toReal (Tensor.getElem_nat_eq_getElem_toVector x _ _))
  · exact congrArg toReal (Tensor.getElem_nat_eq_getElem_toVector y _ _)

theorem tensorGemm_error_le {an bn cn : Nat} {ri rj rk : Rank} {is : Shape ri} {js : Shape rj}
    {ks : Shape rk}
    (alpha beta : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod is ks) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (.prod ks js) h(bn))
    (C : Tensor R (Fin cn)) (cmap : Layout (.prod is js) h(cn))
    (hcmap : cmap.Injective) (i : FinHTuple is) (j : FinHTuple js)
    (hfin : ROps.isFinite ((ArrayType.tensorGemm alpha beta A amap B bmap C cmap
      hcmap)[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) = true)
    (hn : (((ks.numel + 2 : ℕ) : ℝ) * unitRoundoff R < 1)) :
    |toReal ((ArrayType.tensorGemm alpha beta A amap B bmap C cmap
          hcmap)[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) -
        (toReal alpha *
            (∑ k : Fin ks.numel,
              let k := fromFin (I := FinHTuple ks) k
              toReal (A[(amap (i.prod k) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
                toReal (B[(bmap (k.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) +
          toReal beta * toReal (C[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)))| ≤
      Rounding.gamma (unitRoundoff R) (ks.numel + 2) *
          (|toReal alpha| *
              (∑ k : Fin ks.numel,
                let k := fromFin (I := FinHTuple ks) k
                |toReal (A[(amap (i.prod k) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)) *
                  toReal (B[(bmap (k.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
            |toReal beta * toReal (C[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))|) +
        ((1 + unitRoundoff R) ^ 2 * (1 + Rounding.gamma (unitRoundoff R) (ks.numel - 1)) *
            |toReal alpha| * ks.numel + 2 * (1 + unitRoundoff R)) * underflowBound R := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, ArrayType.toVector_tensorGemm,
    Vector.getElem_tensorGemm_eq_foldl] at hfin ⊢
  have key := Rounding.affine_foldl_mul_error_le LawfulRoundingROps.isRoundingModel
    LawfulRoundingROps.toReal_zero LawfulRoundingROps.zero_add_exact
    (NumLean.entries ((0 : Shape rk)...ks))
    (fun a => A.toVector[(amap (i.prod (FinHTuple.ofEntry a)) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _))
    (fun a => B.toVector[(bmap ((FinHTuple.ofEntry a).prod j) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _))
    alpha beta (C.toVector[(cmap (i.prod j) : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))
    hfin (by rwa [FinHTuple.length_entries_zeroRange])
  rw [FinHTuple.length_entries_zeroRange] at key
  rw [FinHTuple.sum_map_entries_zeroRange ks (fun a =>
    toReal (A.toVector[(amap (i.prod (FinHTuple.ofEntry a)) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)) *
    toReal (B.toVector[(bmap ((FinHTuple.ofEntry a).prod j) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)))] at key
  rw [FinHTuple.sum_map_entries_zeroRange ks (fun a =>
    |toReal (A.toVector[(amap (i.prod (FinHTuple.ofEntry a)) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _)) *
    toReal (B.toVector[(bmap ((FinHTuple.ofEntry a).prod j) : Nat)]'
      (FinHTupleMap.eval_toScalar_lt_fin _ _))|)] at key
  convert key using 6
  · exact congrArg₂ (· * ·) (congrArg toReal (Tensor.getElem_nat_eq_getElem_toVector A _ _))
      (congrArg toReal (Tensor.getElem_nat_eq_getElem_toVector B _ _))
  · exact Tensor.getElem_nat_eq_getElem_toVector C _ _
  · exact congrArg₂ (fun a b => |a * b|)
      (congrArg toReal (Tensor.getElem_nat_eq_getElem_toVector A _ _))
      (congrArg toReal (Tensor.getElem_nat_eq_getElem_toVector B _ _))
  · exact congrArg toReal (Tensor.getElem_nat_eq_getElem_toVector C _ _)

end ArrayType

end NumLean
