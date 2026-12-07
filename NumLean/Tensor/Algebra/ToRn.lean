/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Algebra.OpsLemmas
public import NumLean.Scalar.ToReal
public import NumLean.Rounding.Scalar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import NumLean.Scalar.ROpsLemmas

/-!
# The exact real image `toRn` of a tensor

Two canonical plain equivalences, which need only the storage classes:

* `equivFun : Tensor X I ≃ (I → X)`, the entries `x[i]`, with inverse `Tensor.ofFn`;
* `flatEquiv : Tensor X I ≃ (Fin (nI * nX) → K)`, the flat scalar coordinates of the storage.

The derived maps factor through them: `toRn x : EuclideanSpace ℝ (Fin (nI * nX))` is
`flatEquiv x` read through `toReal`, `fromRn` its explicit inverse formula (`ofReal` of the
coordinates; the inverse laws `toRn_fromRn`, `fromRn_toRn` need `LawfulROps` and are here too), and
`toCn x : EuclideanSpace ℂ (Fin (nI * nX))` the same through `RCOps.toComplex`. They need only
`ToReal` (and `RCOps` for `toCn`), so finite-precision bounds
(`Rounding/Tensor.lean`) state their exact reference value with them. In the exact
model `toRn` is an isometric linear bijection (`norm_toRn`, `toRn_add`, `toRn_smul`,
`toRnIsometryEquiv` in `Tensor/Algebra/Normed.lean`).

* `toRn_apply` and `toCn_apply` read the coordinates of `toRn`, `toCn` off `flatEquiv`
  (`flatEquiv_apply` relates them to the entries `x.flat[k]` of the flat view);
* `toRn_fromRn`, `fromRn_toRn`, `toRn_injective`, `toRn_surjective`: `fromRn` is the inverse of
  `toRn` (`LawfulROps`, no tensor ops); `toRn_zero`, `flatEquiv_zero`: the zero tensor;
* `norm_toRn_sq`, `norm_toCn_sq`, `norm_toCn_eq_sqrt`: the norm as a sum over the flat coordinates
  `flatEquiv x k`;
* `toCn_apply_eq_toRn`: for a real storage scalar (`ROps K`, `LawfulRoundingROps K`) `toCn` is `toRn`
  cast into `ℂ`;
* `toRealVec`, `toRealMatrix`, `toComplexVec`, `toComplexMatrix`: the entries of a vector or
  matrix tensor, `I`-indexed, as `I → ℝ` / `Matrix I J ℝ` (or `ℂ`), which Mathlib's `*ᵥ`,
  `dotProduct` and `*` act on, through `equivFun`; `toRealVec_eq_toRn` relates the vector to
  `toRn`. The bridges to the bundled equivalences `linearEquivFun` and `matrixEquiv` are in
  `Tensor/Algebra/Equiv.lean`;
* `|A|` for a real matrix, the entrywise absolute value, with `Matrix.abs_apply`: Mathlib has no
  entrywise lattice order on `Matrix`, so the instance `Matrix.EntrywiseOrder.instLattice`
  (`Mathlib/LinearAlgebra/Matrix/EntrywiseOrder.lean`) is *scoped*
  (`open scoped Matrix.EntrywiseOrder`), like the norms `Matrix.Norms.*`. On `I → ℝ`
  `|v|` is Mathlib's, with `Pi.abs_apply`.

The theorems are in `Tensor/Algebra/ToRnLemmas.lean`, in the namespace `Tensor.Lemmas`.
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean.Tensor

open Tensor

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

variable [ToReal K]

/-- The flat coordinates of a tensor, mapped to `ℝ` by `toReal`: `toLp 2 ∘ (toReal ∘ ·) ∘
flatEquiv`. -/
noncomputable def toRn (x : Tensor X I) : EuclideanSpace ℝ (Fin (nI * nX)) :=
  WithLp.toLp 2 fun k => toReal (flatEquiv x k)

/-- The tensor with flat coordinates `ofReal (w k)`: the explicit inverse formula of `toRn`. -/
noncomputable def fromRn (w : EuclideanSpace ℝ (Fin (nI * nX))) : Tensor X I :=
  flatEquiv.symm fun k => ToReal.ofReal (w k)

end NumLean.Tensor

namespace NumLean.Tensor

open Tensor

section Complex

variable {X : Type u} {I : Type v} {R : Type} [FieldOps R]
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI] [RCOps R K] [ToReal R]

/-- The flat coordinates of a tensor over a complex scalar, mapped to `ℂ` by `RCOps.toComplex`. -/
noncomputable def toCn (x : Tensor X I) : EuclideanSpace ℂ (Fin (nI * nX)) :=
  WithLp.toLp 2 fun k => RCOps.toComplex (flatEquiv x k)

end Complex

/-! ### Vectors and matrices

The entries of a vector tensor `x : Tensor R I` and of a matrix tensor `A : Tensor R (I × J)`, read
through `toReal` (resp. `RCOps.toComplex`) as a function `I → ℝ` and a Mathlib `Matrix I J ℝ`, so
that `*ᵥ`, `dotProduct` and `*` apply to them. -/

section Entries

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

section Real

variable [ToReal R]

/-- The exact real values of the entries of a vector tensor. -/
noncomputable def toRealVec (x : Tensor R I) : I → ℝ :=
  fun i => toReal (equivFun x i)

/-- The exact real values of the entries of a matrix tensor. -/
noncomputable def toRealMatrix (A : Tensor R (I × J)) : Matrix I J ℝ :=
  Matrix.of fun i j => toReal (equivFun A (i, j))

end Real

section Complex

variable {R' : Type} [FieldOps R'] [RCOps R' R] [ToReal R']

/-- The complex values of the entries of a vector tensor over a complex scalar. -/
noncomputable def toComplexVec (x : Tensor R I) : I → ℂ :=
  fun i => RCOps.toComplex (equivFun x i)

/-- The complex values of the entries of a matrix tensor over a complex scalar. -/
noncomputable def toComplexMatrix (A : Tensor R (I × J)) : Matrix I J ℂ :=
  Matrix.of fun i j => RCOps.toComplex (equivFun A (i, j))

end Complex

end Entries

end NumLean.Tensor
