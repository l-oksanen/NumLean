module

public import NumLean.Data.Tensor.Algebra.Ops
public import NumLean.Interfaces.ToReal
public import NumLean.Interfaces.Rounding.ROps
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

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
(`Data/Tensor/Algebra/Rounding.lean`) state their exact reference value with them. In the exact
model `toRn` is an isometric linear bijection (`norm_toRn`, `toRn_add`, `toRn_smul`,
`toRnIsometryEquiv` in `Data/Tensor/Algebra/Lawful.lean`).

* `flatEquiv_apply'`: the coordinates through the flat view `x.flat[k]`; `toRn_apply` and
  `toCn_apply` read the coordinates of `toRn`, `toCn` off `flatEquiv`;
* `toRn_fromRn`, `fromRn_toRn`, `toRn_injective`, `toRn_surjective`: `fromRn` is the inverse of
  `toRn` (`LawfulROps`, no tensor ops); `toRn_zero`, `flatEquiv_zero`: the zero tensor;
* `norm_toRn_sq`, `norm_toCn_sq`, `norm_toRn_eq_sqrt`: the norm as a sum over the flat entries;
  they are `simp` lemmas from right to left, so `simp` turns `∑ k, toReal (x.flat[k]) ^ 2` and its
  square root into `‖toRn x‖ ^ 2` and `‖toRn x‖`;
* `toCn_apply_eq_toRn`: for a real storage scalar (`ROps K`, `LawfulRoundingROps K`) `toCn` is `toRn`
  cast into `ℂ`;
* `toRealVec`, `toRealMatrix`, `toComplexVec`, `toComplexMatrix`: the entries of a vector or
  matrix tensor, `I`-indexed, as `I → ℝ` / `Matrix I J ℝ` (or `ℂ`), which Mathlib's `*ᵥ`,
  `dotProduct` and `*` act on, through `equivFun`; `toRealVec_eq_toRn` relates the vector to
  `toRn`. The bridges to the bundled equivalences `linearEquivFun` and `matrixEquiv` are in
  `Data/Tensor/Algebra/Equiv.lean`;
* `|A|` for a real matrix, the entrywise absolute value, with `Matrix.abs_apply`: Mathlib has no
  entrywise lattice order on `Matrix`, so the instance `Matrix.EntrywiseOrder.instLattice` is
  *scoped* (`open scoped Matrix.EntrywiseOrder`), like the norms `Matrix.Norms.*`. On `I → ℝ`
  `|v|` is Mathlib's, with `Pi.abs_apply`.
-/

namespace Matrix

namespace EntrywiseOrder

/-- The entrywise lattice order on real matrices (so that `|A|` is the entrywise absolute value).
Mathlib has none on `Matrix` (only the Loewner order, scoped in `MatrixOrder`), so this instance
is scoped: `open scoped Matrix.EntrywiseOrder`. -/
scoped instance instLattice {m n : Type*} : Lattice (Matrix m n ℝ) :=
  inferInstanceAs (Lattice (m → n → ℝ))

end EntrywiseOrder

open scoped EntrywiseOrder in
/-- The entries of `|A|` are the absolute values of the entries of `A`. -/
@[simp]
theorem abs_apply {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) : |A| i j = |A i j| := rfl

end Matrix

namespace NumLean.Tensor

open Tensor

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

/-- An index below `nI * nX` is in bounds of the storage of a tensor. -/
theorem lt_size_data (x : Tensor X I) {k : Nat} (hk : k < nI * nX) : k < ArrayType.size x.data :=
  x.size_data ▸ hk

/-- Two tensors are equal when their storages agree at every flat index. -/
theorem data_ext {xs ys : Tensor X I}
    (h : ∀ (k : Nat) (hk : k < nI * nX),
      ArrayType.get xs.data k (xs.lt_size_data hk) = ArrayType.get ys.data k (ys.lt_size_data hk)) :
    xs = ys := by
  rcases xs with ⟨xs, hxs⟩
  rcases ys with ⟨ys, hys⟩
  simp only [mk.injEq]
  exact ArrayType.ext (hxs.trans hys.symm) fun k hk => h k (hxs ▸ hk)

/-- The canonical equivalence of a tensor with the function of its entries. -/
def equivFun : Tensor X I ≃ (I → X) where
  toFun x := fun i => x[i]
  invFun := Tensor.ofFn
  left_inv x := by ext i; simp
  right_inv f := by funext i; simp

@[simp]
theorem equivFun_apply (x : Tensor X I) (i : I) : equivFun x i = x[i] := rfl

@[simp]
theorem equivFun_symm_apply (f : I → X) : equivFun.symm f = Tensor.ofFn f := rfl

/-- The canonical equivalence of a tensor with its flat scalar coordinates. -/
def flatEquiv : Tensor X I ≃ (Fin (nI * nX) → K) where
  toFun x k := ArrayType.get x.data k.1 (x.lt_size_data k.2)
  invFun f := ⟨ArrayType.ofFn (nI * nX) f, ArrayType.size_ofFn ..⟩
  left_inv x := by
    apply data_ext
    intro k hk
    simp
  right_inv f := by
    funext k
    simp

@[simp]
theorem flatEquiv_apply (x : Tensor X I) (k : Fin (nI * nX)) :
    flatEquiv x k = ArrayType.get x.data k.1 (x.lt_size_data k.2) := rfl

@[simp]
theorem flatEquiv_symm_apply_data (f : Fin (nI * nX) → K) :
    (flatEquiv.symm f : Tensor X I).data = ArrayType.ofFn (nI * nX) f := rfl

@[simp]
theorem flatEquiv_zero [Zero K] : flatEquiv (0 : Tensor X I) = (0 : Fin (nI * nX) → K) := by
  funext k; simp [zero_def]

section FlatEquiv

variable [HasDefaultFlatRepr K Ks]

/-- The coordinates of `flatEquiv` through the flat view `x.flat`. -/
theorem flatEquiv_apply' (x : Tensor X I) (k : Fin (nI * nX)) :
    flatEquiv x k = (x.flat : Tensor K (Fin (nI * nX)))[k] := by
  rw [flatEquiv_apply, getElem_flat]

end FlatEquiv

variable [ToReal K]

/-- The flat coordinates of a tensor, mapped to `ℝ` by `toReal`: `toLp 2 ∘ (toReal ∘ ·) ∘
flatEquiv`. -/
noncomputable def toRn (x : Tensor X I) : EuclideanSpace ℝ (Fin (nI * nX)) :=
  WithLp.toLp 2 fun k => toReal (flatEquiv x k)

@[simp]
theorem toRn_apply (x : Tensor X I) (k : Fin (nI * nX)) :
    toRn x k = toReal (flatEquiv x k) := rfl

/-- The tensor with flat coordinates `ofReal (w k)`: the explicit inverse formula of `toRn`. -/
noncomputable def fromRn (w : EuclideanSpace ℝ (Fin (nI * nX))) : Tensor X I :=
  flatEquiv.symm fun k => ToReal.ofReal (w k)

@[simp]
theorem flatEquiv_fromRn (w : EuclideanSpace ℝ (Fin (nI * nX))) (k : Fin (nI * nX)) :
    flatEquiv (fromRn w : Tensor X I) k = ToReal.ofReal (w k) := by
  simp [fromRn]

section Flat

variable [HasDefaultFlatRepr K Ks]

/-- The squared norm of `toRn x` is the sum of the squares of the flat entries. `simp` rewrites
the sum into `‖toRn x‖ ^ 2`. -/
@[simp ←]
theorem norm_toRn_sq (x : Tensor X I) :
    ‖toRn x‖ ^ 2 = ∑ k : Fin (nI * nX), toReal ((x.flat : Tensor K (Fin (nI * nX)))[k]) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toRn_apply, flatEquiv_apply', Real.norm_eq_abs, sq_abs]

/-- `‖toRn x‖` is the square root of the sum of the squares of the flat entries. `simp` rewrites
the square root into `‖toRn x‖`. -/
@[simp ←]
theorem norm_toRn_eq_sqrt (x : Tensor X I) :
    ‖toRn x‖ = √(∑ k : Fin (nI * nX), toReal ((x.flat : Tensor K (Fin (nI * nX)))[k]) ^ 2) := by
  rw [← norm_toRn_sq, Real.sqrt_sq (norm_nonneg _)]

end Flat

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

@[simp]
theorem toCn_apply (x : Tensor X I) (k : Fin (nI * nX)) :
    toCn x k = RCOps.toComplex (flatEquiv x k) := rfl

variable [HasDefaultFlatRepr K Ks]

/-- The squared norm of `toCn x` is the sum of the squared moduli of the flat entries. `simp`
rewrites the sum into `‖toCn x‖ ^ 2`. -/
@[simp ←]
theorem norm_toCn_sq (x : Tensor X I) :
    ‖toCn x‖ ^ 2 =
      ∑ k : Fin (nI * nX), ‖RCOps.toComplex ((x.flat : Tensor K (Fin (nI * nX)))[k])‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toCn_apply, flatEquiv_apply']

/-- `‖toCn x‖` is the square root of the sum of the squared moduli of the flat entries. -/
@[simp ←]
theorem norm_toCn_eq_sqrt (x : Tensor X I) :
    ‖toCn x‖ =
      √(∑ k : Fin (nI * nX), ‖RCOps.toComplex ((x.flat : Tensor K (Fin (nI * nX)))[k])‖ ^ 2) := by
  rw [← norm_toCn_sq, Real.sqrt_sq (norm_nonneg _)]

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

@[simp]
theorem toRealVec_apply (x : Tensor R I) (i : I) : toRealVec x i = toReal (x[i]) := rfl

@[simp]
theorem toRealMatrix_apply (A : Tensor R (I × J)) (i : I) (j : J) :
    toRealMatrix A i j = toReal (A[i, j]) := rfl

/-- A vector tensor is a tensor with one scalar per entry, `nX = 1`; its `toRn` is `toRealVec`
up to the cast `nI * 1 = nI`. -/
theorem toRealVec_eq_toRn (x : Tensor R I) (i : I) :
    toRealVec x i = toRn x (Fin.cast (Nat.mul_one nI).symm (toFin i)) := by
  rw [toRn_apply, toRealVec_apply, getElem_eq_get]
  simp [Tensor.get, offset, HasFlatRepr.get]

end Real

section Complex

variable {R' : Type} [FieldOps R'] [RCOps R' R] [ToReal R']

/-- The complex values of the entries of a vector tensor over a complex scalar. -/
noncomputable def toComplexVec (x : Tensor R I) : I → ℂ :=
  fun i => RCOps.toComplex (equivFun x i)

/-- The complex values of the entries of a matrix tensor over a complex scalar. -/
noncomputable def toComplexMatrix (A : Tensor R (I × J)) : Matrix I J ℂ :=
  Matrix.of fun i j => RCOps.toComplex (equivFun A (i, j))

@[simp]
theorem toComplexVec_apply (x : Tensor R I) (i : I) :
    toComplexVec x i = RCOps.toComplex (x[i]) := rfl

@[simp]
theorem toComplexMatrix_apply (A : Tensor R (I × J)) (i : I) (j : J) :
    toComplexMatrix A i j = RCOps.toComplex (A[i, j]) := rfl

end Complex

end Entries

section RealData

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI] [ROps K] [ToReal K] [LawfulRoundingROps K]

/-- For a real storage scalar, `toCn` is `toRn` cast into `ℂ`. -/
theorem toCn_apply_eq_toRn (x : Tensor X I) (k : Fin (nI * nX)) :
    toCn x k = (toRn x k : ℂ) := by
  apply Complex.ext
  · simp [toCn, toRn, RCOps.toComplex, ROps.re_eq]
  · simp only [toCn, RCOps.toComplex_im, Complex.ofReal_im]
    rw [show RCOps.im (flatEquiv x k) = 0 from ROps.im_eq_zero _,
      LawfulRoundingROps.toReal_zero]

/-- For a real storage scalar, the zero tensor has zero coordinates. -/
@[simp]
theorem toRn_zero : toRn (0 : Tensor X I) = 0 := by
  ext k
  rw [toRn_apply, flatEquiv_zero]
  exact LawfulRoundingROps.toReal_zero

end RealData

section InverseLaws

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI] [ROps K] [ToReal K] [LawfulROps K]

/-- `fromRn` is a right inverse of `toRn`. -/
@[simp]
theorem toRn_fromRn (w : EuclideanSpace ℝ (Fin (nI * nX))) :
    (fromRn w : Tensor X I (Ks := Ks)).toRn = w := by
  ext k
  change toReal (flatEquiv (fromRn w : Tensor X I (Ks := Ks)) k) = w k
  rw [flatEquiv_fromRn, LawfulROps.toReal_ofReal]

/-- `fromRn` is a left inverse of `toRn`. -/
@[simp]
theorem fromRn_toRn (x : Tensor X I (Ks := Ks)) : fromRn x.toRn = x := by
  simp only [fromRn, toRn, LawfulROps.ofReal_toReal]
  exact flatEquiv.symm_apply_apply x

theorem toRn_injective : Function.Injective (toRn (X := X) (I := I) (Ks := Ks)) :=
  Function.LeftInverse.injective fromRn_toRn

theorem toRn_surjective : Function.Surjective (toRn (X := X) (I := I) (Ks := Ks)) :=
  Function.RightInverse.surjective toRn_fromRn

end InverseLaws

end NumLean.Tensor
