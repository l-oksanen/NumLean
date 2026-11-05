module

public import NumLean.Data.STensor.Exact
public import NumLean.Data.Scalars.AdaptiveFloat.Mul
public import NumLean.Interfaces.Algebra.Ring.Basic
@[expose] public section

/-!
# `AdaptiveFloat F` as a scalar of `STensor`

The notation instances `0 1 + - * -` (the operations `sum`, `neg`, `sub`, `mul`), `ToReal` with
`toReal = eval`, `RingOps` and the `STensorOps` family, so that `STensor.det` and `STensor.perm`
run at `STensor (AdaptiveFloat F) h(n, n)`.

`RingOps (AdaptiveFloat F)` has data fields only (the class carries no laws): the `Nat`, `Int`
casts, `nsmul`, `npow` and `zsmul` are given by Mathlib's recursors (`Nat.binCast`, `nsmulRec`,
`npowRec`, `zsmulRec`, `Int.castDef`). There is no `LawfulRingOps` and no ring identity: the
sum is exact only on `Within` values, so the identities hold on the image `eval`, not in the type.

The storage of a tensor of `AdaptiveFloat F` is an `Array` of packed values (the entries have
variable size).
-/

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

theorem within_one : Within 0 0 (1 : AdaptiveFloat F) :=
  within_ofFloat isFinite_one (by simp [toReal_one]) (by rw [toReal_one]; exact ⟨1, by simp⟩)

omit [IEEEBinary F] in
theorem zero_add_eq (f : AdaptiveFloat F) : (0 : AdaptiveFloat F) + f = f := sum_empty_left f

end AdaptiveFloat

namespace STensor

/-- Tensors of `AdaptiveFloat F`: an `Array` of packed values. -/
instance instSTensorOpsAdaptiveFloat {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] :
    STensorOps (AdaptiveFloat F) (fun s => STensor.Packed (Array (AdaptiveFloat F)) s.numel) :=
  STensor.packedOps (Array (AdaptiveFloat F))

end STensor

end NumLean
