module

public import NumLean.Data.Scalars.AdaptiveFloat.Check
public import NumLean.Data.Scalars.AdaptiveFloat.Det
public import NumLean.Data.Scalars.AdaptiveFloat.Grow
public import NumLean.Data.Scalars.AdaptiveFloat.InputRange
public import NumLean.Data.Scalars.AdaptiveFloat.Mul
public import NumLean.Data.Scalars.AdaptiveFloat.Scalar
public import NumLean.Data.Scalars.AdaptiveFloat.Sign
public import NumLean.Data.Scalars.AdaptiveFloat.Sum
public import NumLean.Data.Scalars.AdaptiveFloat.Within
@[expose] public section

/-!
# Adaptive-precision floats: the proofs and the determinant

The type `AdaptiveFloat F` and its operations, with the map of the library, are in
`NumLean/Scalar/AdaptiveFloat.lean`; the basic lemmas in `NumLean/Scalar/AdaptiveFloatLemmas.lean`.
The files below prove the graded exactness theorems and build `SmallTensor.det` on it.

* `Grow`: `grow_spec` (exact, keeps `Nonoverlapping`) and `magSum_grow_le` (the magnitude grows by
  at most `growFactor F`).
* `Sign`: `sign_eq_sign_eval` (the sign of `eval e` is the sign of the last component) and
  `eval_eq_zero_iff` (`eval e = 0 ↔ e.size = 0`).
* `Check`: `isNonoverlapping_iff`.
* `Within`: `Within U g` (nonoverlapping, on the grid `2 ^ g`, magnitude sum at most `2 ^ U`) and its
  three side conditions `ProductExact`, `FitsMargin` and `GrowBudget`.
* `Sum`: `growAll` and `growAll_spec` (the one induction behind the graded theorems), `sum_spec`,
  `neg_spec`, `sub_spec`.
* `Mul`: `scale_spec` and `mul_spec`.
* `InputRange`: `InputRange`, `ValidInput`, `isValidInput_iff`, `within_ofFloat_of_validInput`, and
  `SupportsDegree`, the side conditions for the determinant of an `n × n` matrix.
* `Scalar`: the scalar instances, so that `SmallTensor.det` and `SmallTensor.perm` run at `AdaptiveFloat F`.
* `Det`: `within_det`, `eval_det`, `nonoverlapping_det`, `sign_det`, `size_det_eq_zero_iff`, and the
  permanent's `within_perm`, `eval_perm`, `nonoverlapping_perm`.

The list models (`growList`, `growAll`, `scaleParts`, `toList`) and all `*_spec` theorems are for
proofs only.
-/
