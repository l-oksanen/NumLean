module

public import NumLean.Data.ArrayType.TensorAlgebra
public import NumLean.Data.Vector.TensorAlgebra.Foldl
public import NumLean.Interfaces.Rounding.TensorRingOps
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

end ArrayType

end NumLean
