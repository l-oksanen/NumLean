module

public import NumLean.Scalar.Internal.AdaptiveFloat.Mul
public import NumLean.Algebra.Ring
/-!
# Scalar instances of `AdaptiveFloat F`

Tier 2: the instances of the type `AdaptiveFloat F` of `NumLean/Scalar/AdaptiveFloat.lean`.

The notation instances `0 1 + - * -` (the operations `sum`, `neg`, `sub`, `mul`), `ToReal` with
`toReal = eval` and `RingOps`, so that `SmallTensor.det` and `SmallTensor.perm` run at
`SmallTensor (AdaptiveFloat F) h(n, n)` once the `SmallTensorOps` instance of
`NumLean/SmallTensor/Internal/Scalars/AdaptiveFloat.lean` is in scope.

`RingOps (AdaptiveFloat F)` has data fields only (the class carries no laws): the `Nat`, `Int`
casts, `nsmul`, `npow` and `zsmul` are given by Mathlib's recursors (`Nat.binCast`, `nsmulRec`,
`npowRec`, `zsmulRec`, `Int.castDef`). There is no `LawfulRingOps` and no ring identity: the
sum is exact only on `Within` values, so the identities hold on the image `eval`, not in the type; the
statements about `AdaptiveFloat` go through `eval` and the specification at `ℝ` (`eval_det` is
`A.det.eval = (matrixEquiv A.toReal).det`, not an equation in the type). Two reasons:

* *The representation is not unique*, so a ring identity cannot hold in the type: the nonoverlapping
  values `[-2^-53, 2]` and `[2^-53, 2 - 2^-52]` (the components in order) both have the value `2 - 2^-53`,
  with different components.
* *The operations are exact only on `Within` values*: `mul (ofFloat 2^-600) (ofFloat 2^-600)` is outside
  `ProductExact` (the product `2^-1200` is below the smallest subnormal `2^-1074`), so its `evalRat` is not
  the product of the `evalRat`s.

Both examples are pinned by `#guard` in `Tests/Scalar/AdaptiveFloat.lean`.

The storage of a tensor of `AdaptiveFloat F` is an `Array` of packed values (the entries have
variable size).
-/

@[expose] public section

namespace NumLean

open IEEEBinary

namespace AdaptiveFloat

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F] [IEEEBinary F]

instance instZero : Zero (AdaptiveFloat F) := ⟨empty⟩
instance instOne : One (AdaptiveFloat F) := ⟨ofFloat 1⟩
@[inline] instance instAdd : Add (AdaptiveFloat F) := ⟨sum⟩
@[inline] instance instNeg : Neg (AdaptiveFloat F) := ⟨neg⟩
@[inline] instance instSub : Sub (AdaptiveFloat F) := ⟨sub⟩
@[inline] instance instMul : Mul (AdaptiveFloat F) := ⟨mul⟩

/-- The exact value, as the `ToReal` of `AdaptiveFloat F`. -/
noncomputable instance instToReal : ToReal (AdaptiveFloat F) := ToReal.invFunOfZero eval

theorem toReal_eq_eval (e : AdaptiveFloat F) : toReal e = e.eval := rfl

instance instNatCast : NatCast (AdaptiveFloat F) := ⟨Nat.binCast⟩

instance instRingOps : RingOps (AdaptiveFloat F) where
  nsmul := nsmulRec
  npow := npowRec
  zsmul := zsmulRec
  intCast := Int.castDef

omit [ROps F] [IEEEBinary F] in
@[simp] theorem zero_def : (0 : AdaptiveFloat F) = empty := rfl
omit [IEEEBinary F] in
@[simp] theorem one_def : (1 : AdaptiveFloat F) = ofFloat 1 := rfl

@[simp] theorem eval_zero : (0 : AdaptiveFloat F).eval = 0 := eval_empty

theorem within_zero {U g : ℤ} : Within U g (0 : AdaptiveFloat F) := within_empty

@[simp] theorem eval_one : (1 : AdaptiveFloat F).eval = 1 := by
  rw [one_def, eval_ofFloat isFinite_one, toReal_one]

theorem nonoverlapping_one : (1 : AdaptiveFloat F).Nonoverlapping :=
  nonoverlapping_ofFloat isFinite_one

omit [IEEEBinary F] in
theorem zero_add_eq (f : AdaptiveFloat F) : (0 : AdaptiveFloat F) + f = f := sum_empty_left f

end AdaptiveFloat

end NumLean
