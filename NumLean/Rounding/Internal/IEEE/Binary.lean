module

public import NumLean.Rounding.Internal.IEEE.Model.Floor
public import NumLean.Rounding.Internal.IEEE.Model.Fma
public import NumLean.Rounding.Internal.IEEE.Model.Pack
public import NumLean.Rounding.Internal.IEEE.Model.Compare
public import NumLean.Rounding.Internal.IEEE.Model.Sqrt
public import NumLean.Interfaces.Rounding.ROps
public import NumLean.Mathlib.Rounding.Gamma

@[expose] public section

/-!
# IEEE binary floats through core's model

`IEEEBinary F` says that the values of a scalar type `F` with `ROps F` are IEEE 754 binary floats of
a fixed `format`, read through Lean core's format-generic model `Float.Model.UnpackedFloat`: every
value unpacks to the unpacking of a bit pattern of the format, and every operation of `ROps` used by
the rounding laws, and the fused multiply-add `fma`, is `unpack ∘ pack ∘ UnpackedFloat.op` of the unpacked arguments. The fields are the
definitional facts that hold by `rfl` at `Float64` and `Float32`; every law about the rounding of the
operations (the standard model, the exact operations, the constants, the rounding family) is proved
once from them, in the namespace `NumLean.IEEEBinary`.

The exact value `toReal` of such a type is the generic instance `IEEEBinary.instToReal`.

The layer also connects the type to the pure-ℝ grid `Rounding.IsBinaryFloat` (`## The binary grid`):
the value of every `x : F` is a float with `precision F` significand bits and smallest exponent
`emin F`, and a finite `a + b`, `a - b`, `a * b` is a nearest float (`Rounding.IsNearestFloat`) of
the exact result; conversely an exact result on the grid, within `maxFinite F`, is returned exactly.

The layer also holds the format-generic part of the laws of decimal literals (`## Decimal
literals`): the exact values of the table entries and of small naturals, and the error of the fast
and of the slow path of `ofScientific`. A type states `ofScientific_error_le` by unfolding its
`ofScientific` and applying these.

## Hypotheses of the exactness lemmas (plan rule 3)

The exactness lemmas (`Exact.lean`, `ErrorFree.lean`, `DoubleDouble/`) state their hypotheses in one
style.
* Hypotheses are on exact values `toReal x` and on finiteness (`ROps.IsFinite x`), never on unpacked
  records. The constants are named abbrevs: `precision F`, `emin F`, `maxFinite F`, `minNormal F`,
  `unitRoundoff F`, `exactProductBound F`, `DoubleDouble.productBound F`.
* No overflow is `|exact| ≤ maxFinite F` (`toReal_add_of_isBinaryFloat`, `isFinite_add_of_abs_le`),
  or a stated margin: `2 |a|, 2 |b| ≤ maxFinite F` for `twoSum_spec`,
  `2 (|x.hi| + |y.hi|) ≤ maxFinite F` for `DoubleDouble.add_spec`.
* An underflow hypothesis appears only where the classical proof needs one: `minNormal F ≤ |…|` or a
  zero value (or `0 ≤ k`) for `toReal_scaleB`; `exactProductBound F ≤ |a b|` or `a b = 0` for
  `twoProd_spec`; `DoubleDouble.productBound F ≤ |…|` or zero for `DoubleDouble.mulF_spec` and
  `DoubleDouble.mul_spec`.
* Underflow-tolerant results carry no underflow hypothesis: `sterbenz`, `fastTwoSum_spec`,
  `twoSum_spec`, `DoubleDouble.add_spec`.
* Format conditions are explicit hypotheses: `3 ≤ precision F` (`DoubleDouble.add_spec`,
  `DoubleDouble.mul_spec`), `TwoPowInRange F k` (`toReal_scaleB`).
* Statements name their results with `let` (`let s := (twoSum a b).1`, `let u := unitRoundoff F`).
-/

namespace NumLean

open Float.Model

/-- The values of `F` are IEEE 754 binary floats of the format `format`, read through Lean core's
model `Float.Model.UnpackedFloat` (round to nearest even). The fields are the definitional facts
(`rfl` at `Float64` and `Float32`) that the rounding laws are proved from once, in the namespace
`NumLean.IEEEBinary`. The fields are generic in `format`; no field is an algebraic identity. -/
class IEEEBinary (F : Type) [ROps F] where
  /-- The binary format of `F` (`.binary64` for `Float64`, `.binary32` for `Float32`). -/
  format : Format
  /-- The unpacked float of a value. -/
  unpack : F → UnpackedFloat
  /-- Every value is the unpacking of a bit pattern of the format, so it is canonical and survives
  `pack` and `unpack`, also with another sign. -/
  exists_unpack_eq (x : F) : ∃ b : BitVec format.numBits, unpack x = UnpackedFloat.unpack format b
  /-- `+` is the model's correctly rounded addition. -/
  unpack_add (a b : F) : unpack (a + b) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format (UnpackedFloat.add format (unpack a) (unpack b)))
  /-- `-` is the model's correctly rounded subtraction. -/
  unpack_sub (a b : F) : unpack (a - b) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format (UnpackedFloat.sub format (unpack a) (unpack b)))
  /-- `*` is the model's correctly rounded multiplication. -/
  unpack_mul (a b : F) : unpack (a * b) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format (UnpackedFloat.mul format (unpack a) (unpack b)))
  /-- Fused multiply-add. -/
  fma : F → F → F → F
  /-- `fma` is the model's fused multiply-add: `a * b + c` rounded once. -/
  unpack_fma (a b c : F) : unpack (fma a b c) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format
        (UnpackedFloat.fma format (unpack a) (unpack b) (unpack c)))
  /-- `/` is the model's correctly rounded division. -/
  unpack_div (a b : F) : unpack (a / b) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format (UnpackedFloat.div format (unpack a) (unpack b)))
  /-- `ROps.sqrt` is the model's correctly rounded square root. -/
  unpack_sqrt (a : F) : unpack (ROps.sqrt a) =
    UnpackedFloat.unpack format (UnpackedFloat.pack format (UnpackedFloat.sqrt format (unpack a)))
  /-- Negation flips the sign of the unpacked float. -/
  unpack_neg (a : F) : unpack (-a) =
    UnpackedFloat.unpack format (UnpackedFloat.pack format (unpack a).neg)
  /-- `ROps.abs` clears the sign of the unpacked float. -/
  unpack_abs (a : F) : unpack (ROps.abs a) =
    UnpackedFloat.unpack format (UnpackedFloat.pack format (unpack a).abs)
  /-- `ROps.floor` is the model's `roundToIntegral` towards `-∞`. -/
  unpack_floor (x : F) : unpack (ROps.floor x) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format (UnpackedFloat.floorToIntegral format (unpack x)))
  /-- `ROps.ceil` is the model's `roundToIntegral` towards `+∞`. -/
  unpack_ceil (x : F) : unpack (ROps.ceil x) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format (UnpackedFloat.ceilToIntegral format (unpack x)))
  /-- `ROps.round` is the model's `roundToIntegral` to nearest, ties away from zero. -/
  unpack_round (x : F) : unpack (ROps.round x) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format (UnpackedFloat.roundToIntegral format (unpack x)))
  /-- `ROps.floorInt` is the integer floor of the unpacked float. -/
  floorInt_eq (x : F) : ROps.floorInt x = (unpack x).floorInt
  /-- `ROps.isFinite` is the model's finiteness test. -/
  isFinite_eq (x : F) : ROps.isFinite x = (unpack x).isFinite
  /-- `ROps.isNaN` is the model's NaN test. -/
  isNaN_eq (x : F) : ROps.isNaN x = (unpack x).isNaN
  /-- `≤` is the model's IEEE comparison (false as soon as one side is NaN). -/
  le_iff (a b : F) : a ≤ b ↔ (unpack a).le (unpack b) = true
  /-- `<` is the model's IEEE comparison (false as soon as one side is NaN). -/
  lt_iff (a b : F) : a < b ↔ (unpack a).lt (unpack b) = true
  /-- `ROps.max` propagates a NaN second operand and otherwise picks the larger one by `<`. -/
  max_def (a b : F) : ROps.max a b = if ROps.isNaN b then b else if a < b then b else a
  /-- `ROps.min` propagates a NaN second operand and otherwise picks the smaller one by `<`. -/
  min_def (a b : F) : ROps.min a b = if ROps.isNaN b then b else if b < a then b else a
  /-- `0` is the positive zero. -/
  unpack_zero : unpack 0 = .zero .positive
  /-- `1` is `2 ^ (p - 1) * 2 ^ (1 - p)`, with `p = format.mantissaBits`. -/
  unpack_one : unpack 1 =
    .finite .positive (2 ^ (format.mantissaBits - 1)) (1 - format.mantissaBits)
      (Nat.two_pow_pos _)
  /-- `machinePrec` is the machine epsilon `2 ^ (1 - p) = 2 ^ (p - 1) * 2 ^ (2 - 2 p)`. -/
  unpack_machinePrec : unpack (ROps.machinePrec : F) =
    .finite .positive (2 ^ (format.mantissaBits - 1)) (2 - 2 * format.mantissaBits)
      (Nat.two_pow_pos _)
  /-- `minSubnormal` is the smallest positive subnormal `2 ^ format.minExponent`. -/
  unpack_minSubnormal : unpack (ROps.minSubnormal : F) =
    .finite .positive 1 format.minExponent Nat.one_pos
  /-- The exponent `0` fits the exponent range of the format (`fitsExponentRange_zero_iff`: true
  for `binary16/32/64/128`, not for every format), so integral values of the rounding family
  survive `pack`. -/
  fitsExponentRange_zero : UnpackedFloat.FitsExponentRange format 0
  /-- The float with the given bit pattern (`Float.ofBits`, `Float32.ofBits`). -/
  ofBits : BitVec format.numBits → F
  /-- `ofBits b` unpacks like the bit pattern `b`. -/
  unpack_ofBits (b : BitVec format.numBits) : unpack (ofBits b) = UnpackedFloat.unpack format b
  /-- The constant `2 ^ 63` that `ROps.cellIndex` compares with. -/
  two63 : F
  /-- `two63` is `2 ^ 63 = 2 ^ (p - 1) * 2 ^ (64 - p)`. -/
  unpack_two63 : unpack two63 =
    .finite .positive (2 ^ (format.mantissaBits - 1)) (64 - format.mantissaBits)
      (Nat.two_pow_pos _)
  /-- `ROps.cellIndex x n` is `0` below `1` (and for NaN), the truncation to `UInt64` on
  `[1, 2 ^ 63)`, the exact floor above, and `n` at `+∞`, clamped to `n`. -/
  cellIndex_def (x : F) (n : ℕ) : ROps.cellIndex x n =
    IEEEBinary.cellIndex (fun x => (unpack x).toUInt64) ROps.isFinite ROps.floorInt two63 x n

/-- The exact real value of an IEEE binary float: the value of its unpacked float, `0` for NaN and
`±∞`.

A low-priority instance rather than a per-type one, so that the lemmas of the layer are stated
against the very instance that instance search finds at `Float64` and `Float32`, and `rw` with them
matches. It is diamond-free, because `Float64` and `Float32` have no other `ToReal` instance, and
cheap: the direct `ℝ` instance is tried first. -/
noncomputable instance (priority := low) IEEEBinary.instToReal {F : Type} [ROps F] [IEEEBinary F] :
    ToReal F :=
  ToReal.invFunOfZero fun x => (IEEEBinary.unpack x).toReal

namespace IEEEBinary

open UnpackedFloat

variable {F : Type} [ROps F] [IEEEBinary F]

theorem toReal_def (x : F) : toReal x = (unpack x).toReal := rfl

theorem isFinite_iff (x : F) : ROps.IsFinite x ↔ (unpack x).IsFinite := by
  rw [ROps.IsFinite, isFinite_eq]
  rfl

/-- A float of nonzero real value is finite: `toReal` is `0` off the finite values. -/
theorem isFinite_of_toReal_ne_zero {x : F} (h : toReal x ≠ 0) : ROps.IsFinite x := by
  rw [isFinite_iff]
  rw [toReal_def] at h
  cases hx : unpack x with
  | finite s m e hm => trivial
  | _ => rw [hx] at h; exact absurd rfl h

theorem unpack_isCanonical (x : F) : IsCanonical (format F) (unpack x) := by
  obtain ⟨b, hb⟩ := exists_unpack_eq x
  rw [hb]
  exact UnpackedFloat.unpack_isCanonical _ _

theorem unpack_pack_unpack (x : F) :
    UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F) (unpack x)) = unpack x := by
  obtain ⟨b, hb⟩ := exists_unpack_eq x
  rw [hb]
  exact UnpackedFloat.unpack_pack_unpack _ _

theorem unpack_pack_resign {x : F} {s : Sign} {m : ℕ} {e : ℤ} {hm : 0 < m}
    (h : unpack x = .finite s m e hm) (s' : Sign) :
    UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F) (.finite s' m e hm)) =
      .finite s' m e hm := by
  obtain ⟨b, hb⟩ := exists_unpack_eq x
  exact UnpackedFloat.unpack_pack_resign _ b (hb.symm.trans h) s'

/-! ## The constants -/

/-- The value of the finite float `2 ^ k * 2 ^ e` with the positive sign. -/
private theorem toReal_finite_two_pow (k : ℕ) (e : ℤ) (h : 0 < 2 ^ k) :
    (UnpackedFloat.finite .positive (2 ^ k) e h).toReal = 2 ^ ((k : ℤ) + e) := by
  simp only [UnpackedFloat.toReal, Sign.toReal, one_mul]
  rw [zpow_add₀ (by norm_num)]
  norm_num

theorem toReal_zero : toReal (0 : F) = 0 := by
  rw [toReal_def, unpack_zero]
  rfl

theorem isFinite_zero : ROps.IsFinite (0 : F) := by
  rw [isFinite_iff, unpack_zero]
  trivial

theorem isFinite_one : ROps.IsFinite (1 : F) := by
  rw [isFinite_iff, unpack_one]
  trivial

theorem toReal_one : toReal (1 : F) = 1 := by
  have hp := Format.two_le_mantissaBits (format F)
  rw [toReal_def, unpack_one, toReal_finite_two_pow]
  rw [show (((format F).mantissaBits - 1 : ℕ) : ℤ) + (1 - ((format F).mantissaBits : ℤ)) = 0 by
    omega]
  norm_num

theorem toReal_machinePrec :
    toReal (ROps.machinePrec : F) = 2 ^ (1 - ((format F).mantissaBits : ℤ)) := by
  have hp := Format.two_le_mantissaBits (format F)
  rw [toReal_def, unpack_machinePrec, toReal_finite_two_pow]
  congr 1
  omega

theorem toReal_minSubnormal :
    toReal (ROps.minSubnormal : F) = 2 ^ (format F).minExponent := by
  rw [toReal_def, unpack_minSubnormal]
  simp [UnpackedFloat.toReal, Sign.toReal]

theorem unitRoundoff_eq : unitRoundoff F = (format F).unitRoundoff := by
  rw [unitRoundoff, Format.unitRoundoff, toReal_machinePrec, div_eq_iff (by norm_num),
    ← zpow_add_one₀ (by norm_num)]
  congr 1
  omega

theorem underflowBound_eq : underflowBound F = (format F).underflowBound := by
  rw [underflowBound, Format.underflowBound, toReal_minSubnormal]

theorem unitRoundoff_pos : 0 < unitRoundoff F := by
  rw [unitRoundoff_eq]
  exact Format.unitRoundoff_pos _

theorem underflowBound_pos : 0 < underflowBound F := by
  rw [underflowBound_eq]
  exact Format.underflowBound_pos _

/-- `2 u < 1`: the side condition of `γ 2`, which complex multiplication needs. -/
theorem gammaValid_two : Rounding.GammaValid (unitRoundoff F) 2 := by
  have hp := Format.two_le_mantissaBits (format F)
  rw [Rounding.GammaValid, unitRoundoff_eq, Format.unitRoundoff]
  have h : (2 : ℝ) ^ (-((format F).mantissaBits : ℤ)) ≤ 2 ^ (-2 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  norm_num at h ⊢
  linarith

theorem isFinite_two63 : ROps.IsFinite (IEEEBinary.two63 : F) := by
  rw [isFinite_iff, unpack_two63]
  trivial

theorem toReal_two63 : toReal (IEEEBinary.two63 : F) = 2 ^ 63 := by
  have hp := Format.two_le_mantissaBits (format F)
  rw [toReal_def, unpack_two63, toReal_finite_two_pow]
  rw [show (((format F).mantissaBits - 1 : ℕ) : ℤ) + (64 - ((format F).mantissaBits : ℤ)) = 63 by
    omega]
  norm_num

/-! ## The standard model

Each law is stated as the corresponding field of `LawfulRoundingROps`. -/

/-- A finite result of an operation is the real value of the model's exact result `r`: if `x` is
the unpacking of the packing of a canonical `r` and `x` is finite, then `r` is finite and `x` has
the value of `r`. -/
theorem toReal_of_unpack_pack {x : F} {r : UnpackedFloat} (hr : IsCanonical (format F) r)
    (hx : unpack x = UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F) r))
    (h : ROps.IsFinite x) : r.IsFinite ∧ toReal x = r.toReal := by
  have h' : (UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F) r)).IsFinite := by
    rw [← hx]
    exact (isFinite_iff x).mp h
  have e := unpack_pack_of_isFinite hr h'
  rw [e] at h'
  exact ⟨h', by rw [toReal_def, hx, e]⟩

theorem isFinite_add {a b : F} (h : ROps.IsFinite (a + b)) :
    ROps.IsFinite a ∧ ROps.IsFinite b := by
  have hc := add_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  have hf := (toReal_of_unpack_pack hc (unpack_add a b) h).1
  rw [isFinite_iff, isFinite_iff]
  exact isFinite_of_isFinite_add _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem isFinite_sub {a b : F} (h : ROps.IsFinite (a - b)) :
    ROps.IsFinite a ∧ ROps.IsFinite b := by
  have hc := sub_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  have hf := (toReal_of_unpack_pack hc (unpack_sub a b) h).1
  rw [isFinite_iff, isFinite_iff]
  exact isFinite_of_isFinite_sub _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem isFinite_mul {a b : F} (h : ROps.IsFinite (a * b)) :
    ROps.IsFinite a ∧ ROps.IsFinite b := by
  have hc := mul_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  have hf := (toReal_of_unpack_pack hc (unpack_mul a b) h).1
  rw [isFinite_iff, isFinite_iff]
  exact isFinite_of_isFinite_mul _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem add_error_le {a b : F} (h : ROps.IsFinite (a + b)) :
    |toReal (a + b) - (toReal a + toReal b)| ≤ unitRoundoff F * |toReal a + toReal b| := by
  have hc := add_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_add a b) h
  rw [unitRoundoff_eq, he, toReal_def a, toReal_def b]
  exact toReal_add_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem sub_error_le {a b : F} (h : ROps.IsFinite (a - b)) :
    |toReal (a - b) - (toReal a - toReal b)| ≤ unitRoundoff F * |toReal a - toReal b| := by
  have hc := sub_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_sub a b) h
  rw [unitRoundoff_eq, he, toReal_def a, toReal_def b]
  exact toReal_sub_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem mul_error_le {a b : F} (h : ROps.IsFinite (a * b)) :
    |toReal (a * b) - toReal a * toReal b| ≤
      unitRoundoff F * |toReal a * toReal b| + underflowBound F := by
  have hc := mul_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_mul a b) h
  rw [unitRoundoff_eq, underflowBound_eq, he, toReal_def a, toReal_def b]
  exact toReal_mul_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem div_error_le {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (h : ROps.IsFinite (a / b)) :
    |toReal (a / b) - toReal a / toReal b| ≤
      unitRoundoff F * |toReal a / toReal b| + underflowBound F := by
  have hc := div_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_div a b) h
  rw [unitRoundoff_eq, underflowBound_eq, he, toReal_def a, toReal_def b]
  exact toReal_div_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b)
    ((isFinite_iff a).mp ha) ((isFinite_iff b).mp hb) hf

theorem isFinite_sqrt {a : F} (h : ROps.IsFinite (ROps.sqrt a)) : ROps.IsFinite a := by
  have hc := sqrt_isCanonical (spec := format F) _ (unpack_isCanonical a)
  have hf := (toReal_of_unpack_pack hc (unpack_sqrt a) h).1
  rw [isFinite_iff]
  exact isFinite_of_isFinite_sqrt _ (unpack_isCanonical a) hf

theorem sqrt_error_le {a : F} (h : ROps.IsFinite (ROps.sqrt a)) :
    |toReal (ROps.sqrt a) - Real.sqrt (toReal a)| ≤
      unitRoundoff F * Real.sqrt (toReal a) + underflowBound F := by
  have hc := sqrt_isCanonical (spec := format F) _ (unpack_isCanonical a)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_sqrt a) h
  rw [unitRoundoff_eq, underflowBound_eq, he, toReal_def a]
  exact toReal_sqrt_error_le _ (unpack_isCanonical a) hf

/-! ## The binary grid

The values of `F` are the floats of the pure-ℝ grid `NumLean.Rounding.IsBinaryFloat`
(`Mathlib/Rounding/BinaryFormat.lean`) with `p = precision F` significand bits and smallest exponent
`emin F`, and `+`, `-`, `*` return a nearest float of the exact result, ties in any way
(`isNearestFloat_add`, …). Every exactness proof (Sterbenz, Fast2Sum, TwoSum, TwoProduct,
magic-number rounding) is a statement about `IsNearestFloat` and is transported to `F` by these
theorems. Overflow is the finiteness hypothesis: the grid has no upper exponent bound, the largest
finite value of `F` is `maxFinite F`.

The converse, `toReal_add_of_isBinaryFloat` (and `sub`, `mul`): if the exact result is a float of
the grid that does not exceed `maxFinite F` in magnitude, the operation returns it exactly and
finitely. -/

/-- The number `p` of significand bits of `F` (`53` for `Float64`, `24` for `Float32`). -/
abbrev precision (F : Type) [ROps F] [IEEEBinary F] : ℕ := (format F).mantissaBits

/-- The smallest exponent `emin` of `F`: its floats are `M · 2^e` with `e ≥ emin`
(`-1074` for `Float64`, `-149` for `Float32`). -/
abbrev emin (F : Type) [ROps F] [IEEEBinary F] : ℤ := (format F).minExponent

/-- The largest finite value of `F`, `(2^p - 1) · 2^maxExponent`. -/
noncomputable abbrev maxFinite (F : Type) [ROps F] [IEEEBinary F] : ℝ := (format F).maxFinite

/-- The precision is at least `1`. -/
theorem one_le_precision (F : Type) [ROps F] [IEEEBinary F] : 1 ≤ precision F := by
  have := Float.Model.Format.two_le_mantissaBits (format F)
  show 1 ≤ (format F).mantissaBits
  omega

/-- The precision is at least `2`. -/
theorem two_le_precision (F : Type) [ROps F] [IEEEBinary F] : 2 ≤ precision F :=
  Float.Model.Format.two_le_mantissaBits (format F)

/-- `u = 2^(-p)`. -/
theorem unitRoundoff_eq_zpow : unitRoundoff F = 2 ^ (-(precision F : ℤ)) := by
  rw [unitRoundoff_eq]; rfl

/-- `u ≤ 2^(-k)` for `k ≤ p`. -/
theorem unitRoundoff_le_two_zpow_neg {k : ℕ} (h : k ≤ precision F) :
    unitRoundoff F ≤ 2 ^ (-(k : ℤ)) := by
  rw [unitRoundoff_eq_zpow]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- `u ≤ 1/4`. -/
theorem unitRoundoff_le_one_div_four : unitRoundoff F ≤ 1 / 4 := by
  have := unitRoundoff_le_two_zpow_neg (F := F) (k := 2) (two_le_precision F)
  norm_num at this ⊢
  simpa using this

/-- `u ≤ 1/8` once the precision is at least `3`. -/
theorem unitRoundoff_le_one_div_eight (h : 3 ≤ precision F) : unitRoundoff F ≤ 1 / 8 := by
  have := unitRoundoff_le_two_zpow_neg (F := F) (k := 3) h
  norm_num at this ⊢
  simpa using this

/-- `maxFinite F` is nonnegative. -/
theorem maxFinite_nonneg : 0 ≤ maxFinite F := by
  have : (1 : ℝ) ≤ 2 ^ (format F).mantissaBits := one_le_pow₀ (by norm_num)
  exact mul_nonneg (by linarith) (zpow_pos (by norm_num) _).le

/-- Every float of `F` is at most `maxFinite F` in magnitude (`NaN` and `±∞` read as `0`). -/
theorem abs_toReal_le_maxFinite (x : F) : |toReal x| ≤ maxFinite F := by
  have hmax := maxFinite_nonneg (F := F)
  obtain ⟨b, hb⟩ := exists_unpack_eq x
  rw [toReal_def]
  cases hu : unpack x with
  | notANumber => simpa [UnpackedFloat.toReal] using hmax
  | infinity s => simpa [UnpackedFloat.toReal] using hmax
  | zero s => simpa [UnpackedFloat.toReal] using hmax
  | finite s m e hm =>
    have hc := unpack_isCanonical x
    rw [hu] at hc
    have hfit := fitsExponentRange_of_unpack_eq_finite (format F) b (hb ▸ hu)
    rw [fitsExponentRange_iff] at hfit
    have hm' : (m : ℝ) ≤ 2 ^ (format F).mantissaBits - 1 := by
      have : m + 1 ≤ 2 ^ (format F).mantissaBits := hc.2.1
      have : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ (format F).mantissaBits : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    have he : (2 : ℝ) ^ e ≤ 2 ^ (format F).maxExponent := zpow_le_zpow_right₀ (by norm_num) hfit
    simp only [UnpackedFloat.toReal, abs_mul, Sign.abs_toReal, one_mul, Nat.abs_cast,
      abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
    exact mul_le_mul hm' he (zpow_pos (by norm_num) _).le (by linarith)

/-- The exact value of every `x : F` is a float of the binary grid of `F`. -/
theorem isBinaryFloat_toReal (x : F) :
    Rounding.IsBinaryFloat (precision F) (emin F) (toReal x) := by
  rw [toReal_def]
  exact UnpackedFloat.isBinaryFloat_toReal (unpack_isCanonical x)

/-- A finite result `x` of an operation with model result `r`: if the result is not larger than
`maxFinite`, packing does not overflow, so `x` is finite and has the value of `r`. -/
theorem toReal_of_unpack_pack_of_abs_le {x : F} {r : UnpackedFloat}
    (hr : IsCanonical (format F) r) (hrf : r.IsFinite)
    (hx : unpack x = UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F) r))
    (h : |r.toReal| ≤ maxFinite F) : ROps.IsFinite x ∧ toReal x = r.toReal := by
  have e := unpack_pack_of_abs_toReal_le hr hrf h
  rw [e] at hx
  exact ⟨(isFinite_iff x).2 (hx ▸ hrf), by rw [toReal_def, hx]⟩

/-- A finite exact result `r` whose rounding is the nearest float to `y`, where `y` is a float of
the grid not above `maxFinite`, is computed exactly: `x` is finite with the value `y`. -/
private theorem toReal_of_unpack_pack_of_isBinaryFloat {x : F} {r : UnpackedFloat} {y : ℝ}
    (hr : IsCanonical (format F) r) (hrf : r.IsFinite)
    (hx : unpack x = UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F) r))
    (hn : Rounding.IsNearestFloat (precision F) (emin F) y r.toReal)
    (hy : Rounding.IsBinaryFloat (precision F) (emin F) y) (hbd : |y| ≤ maxFinite F) :
    ROps.IsFinite x ∧ toReal x = y := by
  have hr' := hn.eq_of_isBinaryFloat hy
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack_of_abs_le hr hrf hx (by rw [hr']; exact hbd)
  exact ⟨hf, he.trans hr'⟩

theorem isNearestFloat_add {a b : F} (h : ROps.IsFinite (a + b)) :
    Rounding.IsNearestFloat (precision F) (emin F) (toReal a + toReal b) (toReal (a + b)) := by
  have hc := add_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_add a b) h
  rw [he, toReal_def a, toReal_def b]
  exact isNearestFloat_toReal_add _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem isNearestFloat_sub {a b : F} (h : ROps.IsFinite (a - b)) :
    Rounding.IsNearestFloat (precision F) (emin F) (toReal a - toReal b) (toReal (a - b)) := by
  have hc := sub_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_sub a b) h
  rw [he, toReal_def a, toReal_def b]
  exact isNearestFloat_toReal_sub _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem isNearestFloat_mul {a b : F} (h : ROps.IsFinite (a * b)) :
    Rounding.IsNearestFloat (precision F) (emin F) (toReal a * toReal b) (toReal (a * b)) := by
  have hc := mul_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_mul a b) h
  rw [he, toReal_def a, toReal_def b]
  exact isNearestFloat_toReal_mul _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

/-- The sum of two finite floats whose exact sum is a float of the grid, not above `maxFinite`
in magnitude, is computed exactly. -/
theorem toReal_add_of_isBinaryFloat {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hy : Rounding.IsBinaryFloat (precision F) (emin F) (toReal a + toReal b))
    (hbd : |toReal a + toReal b| ≤ maxFinite F) :
    ROps.IsFinite (a + b) ∧ toReal (a + b) = toReal a + toReal b := by
  have ca := unpack_isCanonical a
  have cb := unpack_isCanonical b
  have hrf := isFinite_add_of_isFinite (spec := format F) _ _ ((isFinite_iff a).1 ha) ((isFinite_iff b).1 hb)
  exact toReal_of_unpack_pack_of_isBinaryFloat (add_isCanonical (spec := format F) _ _ ca cb) hrf
    (unpack_add a b) (isNearestFloat_toReal_add _ _ ca cb hrf) hy hbd

/-- The difference of two finite floats whose exact difference is a float of the grid, not above
`maxFinite` in magnitude, is computed exactly. -/
theorem toReal_sub_of_isBinaryFloat {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hy : Rounding.IsBinaryFloat (precision F) (emin F) (toReal a - toReal b))
    (hbd : |toReal a - toReal b| ≤ maxFinite F) :
    ROps.IsFinite (a - b) ∧ toReal (a - b) = toReal a - toReal b := by
  have ca := unpack_isCanonical a
  have cb := unpack_isCanonical b
  have hrf := isFinite_sub_of_isFinite (spec := format F) _ _ ((isFinite_iff a).1 ha) ((isFinite_iff b).1 hb)
  exact toReal_of_unpack_pack_of_isBinaryFloat (sub_isCanonical (spec := format F) _ _ ca cb) hrf
    (unpack_sub a b) (isNearestFloat_toReal_sub _ _ ca cb hrf) hy hbd

/-- The product of two finite floats whose exact product is a float of the grid, not above
`maxFinite` in magnitude, is computed exactly. -/
theorem toReal_mul_of_isBinaryFloat {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hy : Rounding.IsBinaryFloat (precision F) (emin F) (toReal a * toReal b))
    (hbd : |toReal a * toReal b| ≤ maxFinite F) :
    ROps.IsFinite (a * b) ∧ toReal (a * b) = toReal a * toReal b := by
  have ca := unpack_isCanonical a
  have cb := unpack_isCanonical b
  have hrf := isFinite_mul_of_isFinite (spec := format F) _ _ ((isFinite_iff a).1 ha) ((isFinite_iff b).1 hb)
  exact toReal_of_unpack_pack_of_isBinaryFloat (mul_isCanonical (spec := format F) _ _ ca cb) hrf
    (unpack_mul a b) (isNearestFloat_toReal_mul _ _ ca cb hrf) hy hbd

/-! ## Powers of two

`twoPow F k` is the float `2^k`, for every `k` that `TwoPowInRange F k` allows: from the smallest
subnormal `2^emin` to the largest power of two `2^(maxExponent + p - 1)`. It is built from its bit
pattern (`ofBits` of the packed unpacked float), so the same constant serves every format; it
generalizes the constants `two63` and `minSubnormal`. -/

/-- The exponents `k` for which `2^k` is a finite float of `F`: `emin F ≤ k` and
`k < maxExponent + p`. -/
def TwoPowInRange (F : Type) [ROps F] [IEEEBinary F] (k : ℤ) : Prop :=
  emin F ≤ k ∧ k < (format F).maxExponent + precision F

/-- The unpacked float `2^k`: the mantissa `2^(k - e)` at the exponent
`e = max (k - (p - 1)) emin`, which is canonical for `emin ≤ k`: a normal float
`2^(p-1) · 2^(k-(p-1))`, or a subnormal `2^(k-emin) · 2^emin`. -/
def twoPowUnpacked (spec : Format) (k : ℤ) : UnpackedFloat :=
  .finite .positive (2 ^ (k - max (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent).toNat)
    (max (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent) (Nat.two_pow_pos _)

/-- The float `2^k` (`k` in range, see `TwoPowInRange`). -/
def twoPow (F : Type) [ROps F] [IEEEBinary F] (k : ℤ) : F :=
  ofBits (UnpackedFloat.pack (format F) (twoPowUnpacked (format F) k))

theorem twoPowUnpacked_isCanonical {spec : Format} {k : ℤ} :
    IsCanonical spec (twoPowUnpacked spec k) := by
  have hp := Format.two_le_mantissaBits spec
  unfold twoPowUnpacked IsCanonical
  set e := max (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent with he
  have h1 : k - (spec.mantissaBits - 1 : ℕ) ≤ e := le_max_left _ _
  have h2 : spec.minExponent ≤ e := le_max_right _ _
  refine ⟨h2, ?_, ?_⟩
  · refine Nat.pow_lt_pow_right (by norm_num) ?_
    omega
  · rcases max_choice (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent with h | h
    · left
      have : (k - e).toNat = spec.mantissaBits - 1 := by rw [he, h]; omega
      rw [this]
    · right; exact h

theorem fitsExponentRange_twoPowUnpacked {spec : Format} {k : ℤ}
    (hk' : k < spec.maxExponent + spec.mantissaBits) :
    FitsExponentRange spec
      (max (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent) := by
  rw [fitsExponentRange_iff]
  have hp := Format.two_le_mantissaBits spec
  have := Format.minExponent_le_maxExponent spec
  refine max_le (by omega) this

theorem toReal_twoPowUnpacked {spec : Format} {k : ℤ} (hk : spec.minExponent ≤ k) :
    (twoPowUnpacked spec k).toReal = 2 ^ k := by
  have hp := Format.two_le_mantissaBits spec
  unfold twoPowUnpacked
  rw [toReal_finite_two_pow]
  congr 1
  have : spec.minExponent ≤ max (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent := le_max_right _ _
  have h2 : k - (spec.mantissaBits - 1 : ℕ) ≤ max (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent :=
    le_max_left _ _
  have := Int.toNat_of_nonneg (show 0 ≤ k - max (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent by
    omega)
  omega

theorem unpack_twoPow {k : ℤ} (hk : TwoPowInRange F k) :
    unpack (twoPow F k) = twoPowUnpacked (format F) k := by
  rw [twoPow, unpack_ofBits]
  exact unpack_pack_finite_of_fitsExponentRange twoPowUnpacked_isCanonical
    (fitsExponentRange_twoPowUnpacked hk.2)

/-- `2^k` is a finite float. -/
theorem isFinite_twoPow {k : ℤ} (hk : TwoPowInRange F k) : ROps.IsFinite (twoPow F k) := by
  rw [isFinite_iff, unpack_twoPow hk]
  trivial

/-- The exact value of `twoPow F k` is `2^k`. -/
theorem toReal_twoPow {k : ℤ} (hk : TwoPowInRange F k) : toReal (twoPow F k) = 2 ^ k := by
  rw [toReal_def, unpack_twoPow hk]
  exact toReal_twoPowUnpacked hk.1

/-! ## Fused multiply-add

`IEEEBinary.fma a b c` is `a * b + c` rounded **once**: the model function
`UnpackedFloat.fma` (`IEEE/Model/Fma.lean`). It is a field of `IEEEBinary` and not of `ROps`: its only
law is the single rounding of the exact value, a statement about the model that has no meaning at
`ℝ` (where it would be `a * b + c`) and that no literal equation can express, so `ROps` and
`LawfulRoundingROps` do not change, and a kernel that wants `fma` is generic in `[IEEEBinary F]`,
as the exactness lemmas are. The laws below have the form of `add_error_le`, plus the nearest-float
statement `isNearestFloat_fma` that the error-free transformations are proved from. -/

theorem isFinite_fma {a b c : F} (h : ROps.IsFinite (fma a b c)) :
    ROps.IsFinite a ∧ ROps.IsFinite b ∧ ROps.IsFinite c := by
  have hc := (fma_spec (spec := format F) (unpack a) (unpack b) (unpack c)
    (unpack_isCanonical c)).1 (unpack_isCanonical a) (unpack_isCanonical b)
  have hf := (toReal_of_unpack_pack hc (unpack_fma a b c) h).1
  rw [isFinite_iff, isFinite_iff, isFinite_iff]
  exact isFinite_of_isFinite_fma _ _ _ hf

/-- The standard model for `fma`: one rounding of `a * b + c`, with the underflow term of `*`. -/
theorem fma_error_le {a b c : F} (h : ROps.IsFinite (fma a b c)) :
    |toReal (fma a b c) - (toReal a * toReal b + toReal c)| ≤
      unitRoundoff F * |toReal a * toReal b + toReal c| + underflowBound F := by
  have hs := fma_spec (spec := format F) (unpack a) (unpack b) (unpack c) (unpack_isCanonical c)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack (hs.1 (unpack_isCanonical a) (unpack_isCanonical b))
    (unpack_fma a b c) h
  obtain ⟨-, -, -, hb, -⟩ := hs.2 hf
  rw [unitRoundoff_eq, underflowBound_eq, he, toReal_def a, toReal_def b, toReal_def c]
  exact hb

/-- `fma` returns a nearest float of the exact `a * b + c` (ties in any way). -/
theorem isNearestFloat_fma {a b c : F} (h : ROps.IsFinite (fma a b c)) :
    Rounding.IsNearestFloat (precision F) (emin F) (toReal a * toReal b + toReal c)
      (toReal (fma a b c)) := by
  have hs := fma_spec (spec := format F) (unpack a) (unpack b) (unpack c) (unpack_isCanonical c)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack (hs.1 (unpack_isCanonical a) (unpack_isCanonical b))
    (unpack_fma a b c) h
  obtain ⟨-, -, -, -, hn⟩ := hs.2 hf
  rw [he, toReal_def a, toReal_def b, toReal_def c]
  exact hn

/-- `fma` of finite floats whose exact `a * b + c` is a float of the grid, not above `maxFinite`
in magnitude, is computed exactly. -/
theorem toReal_fma_of_isBinaryFloat {a b c : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hc : ROps.IsFinite c)
    (hy : Rounding.IsBinaryFloat (precision F) (emin F) (toReal a * toReal b + toReal c))
    (hbd : |toReal a * toReal b + toReal c| ≤ maxFinite F) :
    ROps.IsFinite (fma a b c) ∧ toReal (fma a b c) = toReal a * toReal b + toReal c := by
  have hs := fma_spec (spec := format F) (unpack a) (unpack b) (unpack c) (unpack_isCanonical c)
  have hrf := isFinite_fma_of_isFinite (spec := format F) _ _ _ ((isFinite_iff a).1 ha)
    ((isFinite_iff b).1 hb) ((isFinite_iff c).1 hc)
  exact toReal_of_unpack_pack_of_isBinaryFloat
    (hs.1 (unpack_isCanonical a) (unpack_isCanonical b)) hrf (unpack_fma a b c)
    (hs.2 hrf).2.2.2.2 hy hbd

/-! ## Exact operations

Each law is stated as the corresponding field of `LawfulRoundingROps`. -/

theorem isNaN_eq_false_of_isFinite {a : F} (h : ROps.IsFinite a) : ROps.isNaN a = false := by
  rw [isNaN_eq]
  rw [isFinite_iff] at h
  generalize unpack a = x at h
  cases x <;> simp_all [UnpackedFloat.IsFinite, UnpackedFloat.isFinite, UnpackedFloat.isNaN]

theorem toReal_zero_add {a : F} (h : ROps.IsFinite (0 + a)) : toReal (0 + a) = toReal a := by
  rw [isFinite_iff, unpack_add, unpack_zero] at h
  rw [toReal_def, toReal_def, unpack_add, unpack_zero]
  cases hx : unpack a with
  | infinity s =>
    rw [hx] at h
    simp [UnpackedFloat.add, unpack_pack_infinity, UnpackedFloat.IsFinite,
      UnpackedFloat.isFinite] at h
  | notANumber =>
    rw [hx] at h
    simp [UnpackedFloat.add, unpack_pack_nan, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | zero s =>
    simp only [UnpackedFloat.add]
    split <;> simp [UnpackedFloat.toReal]
  | finite s m e hm =>
    simp only [UnpackedFloat.add]
    rw [IEEEBinary.unpack_pack_resign hx s]

theorem isFinite_neg {a : F} : ROps.IsFinite (-a) ↔ ROps.IsFinite a := by
  rw [isFinite_iff, isFinite_iff, unpack_neg]
  cases hx : unpack a with
  | infinity s =>
    simp [UnpackedFloat.neg, unpack_pack_infinity, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | notANumber =>
    simp [UnpackedFloat.neg, unpack_pack_nan, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | zero s =>
    simp [UnpackedFloat.neg, unpack_pack_zero, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | finite s m e hm =>
    simp only [UnpackedFloat.neg]
    rw [IEEEBinary.unpack_pack_resign hx (-s)]
    rfl

theorem toReal_neg {a : F} (h : ROps.IsFinite a) : toReal (-a) = -toReal a := by
  rw [toReal_def, toReal_def, unpack_neg]
  rw [isFinite_iff] at h
  cases hx : unpack a with
  | infinity s => simp [hx, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | notANumber => simp [hx, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | zero s => simp [UnpackedFloat.neg, unpack_pack_zero, UnpackedFloat.toReal]
  | finite s m e hm =>
    simp only [UnpackedFloat.neg]
    rw [IEEEBinary.unpack_pack_resign hx (-s)]
    simp only [UnpackedFloat.toReal, Sign.toReal_neg]
    ring

theorem isFinite_abs {a : F} : ROps.IsFinite (ROps.abs a) ↔ ROps.IsFinite a := by
  rw [isFinite_iff, isFinite_iff, unpack_abs]
  cases hx : unpack a with
  | infinity s =>
    simp [UnpackedFloat.abs, unpack_pack_infinity, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | notANumber =>
    simp [UnpackedFloat.abs, unpack_pack_nan, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | zero s =>
    simp [UnpackedFloat.abs, unpack_pack_zero, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | finite s m e hm =>
    simp only [UnpackedFloat.abs]
    rw [IEEEBinary.unpack_pack_resign hx .positive]
    rfl

theorem toReal_abs {a : F} (h : ROps.IsFinite a) : toReal (ROps.abs a) = |toReal a| := by
  rw [toReal_def, toReal_def, unpack_abs]
  rw [isFinite_iff] at h
  cases hx : unpack a with
  | infinity s => simp [hx, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | notANumber => simp [hx, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | zero s => simp [UnpackedFloat.abs, unpack_pack_zero, UnpackedFloat.toReal]
  | finite s m e hm =>
    simp only [UnpackedFloat.abs]
    rw [IEEEBinary.unpack_pack_resign hx .positive]
    simp only [UnpackedFloat.toReal, abs_mul, Sign.abs_toReal, one_mul]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ m),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ e)]
    simp [Sign.toReal]

theorem le_iff_toReal_le {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    a ≤ b ↔ toReal a ≤ toReal b := by
  rw [le_iff, toReal_def, toReal_def]
  exact UnpackedFloat.le_iff_toReal_le _ _ (unpack_isCanonical a) (unpack_isCanonical b)
    ((isFinite_iff a).mp ha) ((isFinite_iff b).mp hb)

theorem lt_iff_toReal_lt {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    a < b ↔ toReal a < toReal b := by
  rw [lt_iff, toReal_def, toReal_def]
  exact UnpackedFloat.lt_iff_toReal_lt _ _ (unpack_isCanonical a) (unpack_isCanonical b)
    ((isFinite_iff a).mp ha) ((isFinite_iff b).mp hb)

theorem max_eq_of_isFinite {a b : F} (hb : ROps.IsFinite b) :
    ROps.max a b = if a < b then b else a := by
  rw [max_def, isNaN_eq_false_of_isFinite hb]
  simp

theorem min_eq_of_isFinite {a b : F} (hb : ROps.IsFinite b) :
    ROps.min a b = if b < a then b else a := by
  rw [min_def, isNaN_eq_false_of_isFinite hb]
  simp

theorem isFinite_max {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    ROps.IsFinite (ROps.max a b) := by
  rw [max_eq_of_isFinite hb]
  split <;> assumption

theorem toReal_max {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    toReal (ROps.max a b) = max (toReal a) (toReal b) := by
  rw [max_eq_of_isFinite hb]
  split
  · next h => exact (max_eq_right (((lt_iff_toReal_lt ha hb).mp h).le)).symm
  · next h =>
    exact (max_eq_left (not_lt.mp (fun h' => h ((lt_iff_toReal_lt ha hb).mpr h')))).symm

theorem isFinite_min {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    ROps.IsFinite (ROps.min a b) := by
  rw [min_eq_of_isFinite hb]
  split <;> assumption

theorem toReal_min {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    toReal (ROps.min a b) = min (toReal a) (toReal b) := by
  rw [min_eq_of_isFinite hb]
  split
  · next h => exact (min_eq_right (((lt_iff_toReal_lt hb ha).mp h).le)).symm
  · next h =>
    exact (min_eq_left (not_lt.mp (fun h' => h ((lt_iff_toReal_lt hb ha).mpr h')))).symm

/-! ## The rounding family

Each law is stated as the corresponding field of `LawfulRoundingROps`. -/

theorem unpack_floor_eq (x : F) :
    unpack (ROps.floor x) = UnpackedFloat.floorToIntegral (format F) (unpack x) := by
  rw [unpack_floor]
  exact unpack_pack_floorToIntegral _ (unpack_isCanonical x) (fitsExponentRange_zero (F := F))
    (unpack_pack_unpack x)

theorem unpack_ceil_eq (x : F) :
    unpack (ROps.ceil x) = UnpackedFloat.ceilToIntegral (format F) (unpack x) := by
  rw [unpack_ceil]
  exact unpack_pack_ceilToIntegral _ (unpack_isCanonical x) (fitsExponentRange_zero (F := F))
    (unpack_pack_unpack x)

theorem unpack_round_eq (x : F) :
    unpack (ROps.round x) = UnpackedFloat.roundToIntegral (format F) (unpack x) := by
  rw [unpack_round]
  exact unpack_pack_roundToIntegral _ (unpack_isCanonical x) (fitsExponentRange_zero (F := F))
    (unpack_pack_unpack x)

theorem isFinite_floor {x : F} : ROps.IsFinite (ROps.floor x) ↔ ROps.IsFinite x := by
  rw [isFinite_iff, isFinite_iff, unpack_floor_eq,
    isFinite_floorToIntegral _ (unpack_isCanonical x)]

theorem toReal_floor {x : F} (_hx : ROps.IsFinite x) :
    toReal (ROps.floor x) = (⌊toReal x⌋ : ℝ) := by
  simp only [toReal_def]
  rw [unpack_floor_eq, toReal_floorToIntegral _ (unpack_isCanonical x)]

theorem isFinite_ceil {x : F} : ROps.IsFinite (ROps.ceil x) ↔ ROps.IsFinite x := by
  rw [isFinite_iff, isFinite_iff, unpack_ceil_eq,
    isFinite_ceilToIntegral _ (unpack_isCanonical x)]

theorem toReal_ceil {x : F} (_hx : ROps.IsFinite x) :
    toReal (ROps.ceil x) = (⌈toReal x⌉ : ℝ) := by
  simp only [toReal_def]
  rw [unpack_ceil_eq, toReal_ceilToIntegral _ (unpack_isCanonical x)]

theorem isFinite_round {x : F} : ROps.IsFinite (ROps.round x) ↔ ROps.IsFinite x := by
  rw [isFinite_iff, isFinite_iff, unpack_round_eq,
    isFinite_roundToIntegral _ (unpack_isCanonical x)]

theorem toReal_round {x : F} (_hx : ROps.IsFinite x) :
    toReal (ROps.round x) = (realRound (toReal x) : ℝ) := by
  simp only [toReal_def]
  rw [unpack_round_eq, toReal_roundToIntegral _ (unpack_isCanonical x)]
  unfold realRound
  split_ifs <;> simp

theorem toReal_sub_floor {x : F} (hx : ROps.IsFinite x) (h0 : 0 ≤ toReal x) :
    toReal (x - ROps.floor x) = toReal x - (⌊toReal x⌋ : ℝ) := by
  have hxf : (unpack x).IsFinite := (isFinite_iff x).mp hx
  have h0' : 0 ≤ (unpack x).toReal := h0
  simp only [toReal_def]
  rw [unpack_sub, unpack_floor_eq,
    unpack_pack_sub_floorToIntegral _ (unpack_isCanonical x) hxf h0'
      (fitsExponentRange_zero (F := F)),
    toReal_sub_floorToIntegral _ (unpack_isCanonical x) hxf h0']

theorem floorInt_eq_floor_toReal {x : F} (_hx : ROps.IsFinite x) : ROps.floorInt x = ⌊toReal x⌋ := by
  rw [floorInt_eq]
  exact floorInt_eq_floor _

theorem cellIndex_eq {x : F} {n : ℕ} (hx : ROps.IsFinite x) :
    (((ROps.cellIndex x n : Fin (n + 1)) : ℕ) : ℤ) = max 0 (min ⌊toReal x⌋ (n : ℤ)) := by
  have hfl : ROps.floorInt x = ⌊toReal x⌋ := floorInt_eq_floor_toReal hx
  rw [cellIndex_def]
  unfold IEEEBinary.cellIndex
  by_cases h1 : 1 ≤ x
  · have h1' : 1 ≤ toReal x := by
      have := (le_iff_toReal_le isFinite_one hx).mp h1
      rwa [toReal_one] at this
    have hge : 1 ≤ ⌊toReal x⌋ := Int.le_floor.mpr (by simpa using h1')
    simp only [h1, ↓reduceIte]
    by_cases h2 : x < two63
    · have h2' : toReal x < 2 ^ 63 := by
        have := (lt_iff_toReal_lt hx isFinite_two63).mp h2
        rwa [toReal_two63] at this
      have h3 : (unpack x).toUInt64.toNat = (⌊toReal x⌋).toNat :=
        toNat_toUInt64_eq_floor (unpack x) h1' h2'
      simp only [h2, ↓reduceIte]
      rw [h3]
      omega
    · simp only [h2, ↓reduceIte, show ROps.isFinite x = true from hx]
      rw [hfl]
      omega
  · have h1' : ¬ 1 ≤ toReal x := by
      intro h
      exact h1 ((le_iff_toReal_le isFinite_one hx).mpr (by rwa [toReal_one]))
    have hlt : ⌊toReal x⌋ < 1 := Int.floor_lt.mpr (by simpa using not_le.mp h1')
    simp only [h1, ↓reduceIte]
    omega

theorem cellIndex_of_isNaN {x : F} {n : ℕ} (h : ROps.isNaN x = true) :
    ((ROps.cellIndex x n : Fin (n + 1)) : ℕ) = 0 := by
  have hu : unpack x = .notANumber := by
    rw [isNaN_eq] at h
    generalize unpack x = u at h ⊢
    cases u <;> simp_all [UnpackedFloat.isNaN]
  have h1 : ¬ 1 ≤ x := by
    intro h1
    rw [le_iff, hu, unpack_one] at h1
    simp [UnpackedFloat.le, UnpackedFloat.compare] at h1
  rw [cellIndex_def]
  unfold IEEEBinary.cellIndex
  simp only [h1, ↓reduceIte]

/-! ## Decimal literals

The format-generic part of the laws of `ofScientific` and of the constants: the exact values of the
table entries and of small naturals, and the error of both paths of core's `ofScientific`
(`ofScientific_error_le_of_table`). The per-type laws (`Float64.ofScientific_error_le`, ...) only
state the shape of the type's `ofScientific` and apply it; `π` is `toReal_of_unpack_eq_finite` and
`abs_toReal_sub_le_of_unpack_eq` with the per-type `unpack` equation and numeric bound. -/

theorem toReal_of_unpack_eq_finite {x : F} {M : ℕ} {E : ℤ} {hM : 0 < M}
    (hx : unpack x = .finite .positive M E hM) : ROps.IsFinite x ∧ toReal x = M * 2 ^ E := by
  rw [isFinite_iff, toReal_def, hx]
  exact ⟨rfl, by simp [UnpackedFloat.toReal, Sign.toReal]⟩

/-- The mantissa of `10 ^ e` normalized to `p` bits: `10 ^ e * 2 ^ (p - 1) / 2 ^ L`, where `L` is
the binary logarithm of `10 ^ e`. -/
def pow10Mantissa (p e : ℕ) : ℕ := 10 ^ e * 2 ^ (p - 1) / 2 ^ Nat.log2 (10 ^ e)

/-- The exponent of `10 ^ e` normalized to `p` bits: `L - (p - 1)` (see `pow10Mantissa`). -/
def pow10Exponent (p e : ℕ) : ℤ := (Nat.log2 (10 ^ e) : ℤ) - ((p - 1 : ℕ) : ℤ)

/-- `10 ^ e` is exact in `F` if `x` unpacks to its normalized form `pow10Mantissa * 2 ^
pow10Exponent`, and the division in `pow10Mantissa` is exact. The table entries of a type's
`ofScientific` are of this form; `rfl` proves `hx` and `decide` proves `hdiv`. -/
theorem toReal_of_unpack_eq_pow_ten {x : F} {e : ℕ}
    {hM : 0 < pow10Mantissa (precision F) e}
    (hx : unpack x = .finite .positive (pow10Mantissa (precision F) e)
      (pow10Exponent (precision F) e) hM)
    (hdiv : 2 ^ Nat.log2 (10 ^ e) ∣ 10 ^ e * 2 ^ (precision F - 1)) :
    ROps.IsFinite x ∧ toReal x = 10 ^ e := by
  refine (toReal_of_unpack_eq_finite hx).imp_right fun hv => hv.trans ?_
  have h1 : (pow10Mantissa (precision F) e : ℝ) * 2 ^ Nat.log2 (10 ^ e) =
      10 ^ e * 2 ^ ((format F).mantissaBits - 1) := by
    exact_mod_cast Nat.div_mul_cancel hdiv
  rw [pow10Exponent, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, ← mul_div_assoc, h1]
  field_simp

/-- The natural numbers below `2 ^ p` are exact in `F`. -/
theorem toReal_of_unpack_eq_ofNat {x : F} {n : ℕ}
    (hx : unpack x = UnpackedFloat.unpack (format F)
      (UnpackedFloat.pack (format F) (UnpackedFloat.ofNat (format F) n)))
    (hn : n < 2 ^ (format F).mantissaBits) : ROps.IsFinite x ∧ toReal x = n := by
  have hx' := hx.trans (unpack_pack_ofNat n hn (fitsExponentRange_zero (F := F)))
  have hlog : n.log2 + 1 ≤ (format F).mantissaBits := by
    rcases Nat.eq_zero_or_pos n with h | h
    · have := Format.two_le_mantissaBits (format F)
      subst h; simp; omega
    · exact (Nat.log2_lt h.ne').mpr hn
  rw [isFinite_iff, toReal_def, hx']
  exact ⟨isFinite_ofNat n, toReal_ofNat n hlog⟩

/-- The fast path of core's `ofScientific`: both `x = m` and `y = 10 ^ e` are exact, and the result
is one rounded multiplication or division. -/
theorem ofScientific_fast_error_le {x y : F} {m e : ℕ} {s : Bool}
    (hxf : ROps.IsFinite x) (hx : toReal x = m) (hyf : ROps.IsFinite y) (hy : toReal y = 10 ^ e)
    (h : ROps.IsFinite (if s then x / y else x * y)) :
    |toReal (if s then x / y else x * y) - scientificValue m s e| ≤
      unitRoundoff F * |scientificValue m s e| + underflowBound F := by
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    have := mul_error_le h
    rwa [hx, hy, show (m : ℝ) * 10 ^ e = scientificValue m false e by
      simp [scientificValue]] at this
  · simp only [↓reduceIte] at h ⊢
    have := div_error_le hxf hyf h
    rwa [hx, hy, show (m : ℝ) / 10 ^ e = scientificValue m true e by
      simp [scientificValue, zpow_neg, div_eq_mul_inv]] at this

/-- The slow path of core's `ofScientific`: the correctly rounded `m · 10 ^ (±e)`. -/
theorem ofScientific_slow_error_le {x : F} {m e : ℕ} {s : Bool}
    (hx : unpack x = UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F)
      (UnpackedFloat.ofScientific (format F) m (if s then Int.negOfNat e else Int.ofNat e))))
    (h : ROps.IsFinite x) :
    |toReal x - scientificValue m s e| ≤
      unitRoundoff F * |scientificValue m s e| + underflowBound F := by
  have hp : (format F).mantissaBits ≤ 2 ^ (format F).exponentBits := by
    have h1 := (fitsExponentRange_zero_iff _).1 (fitsExponentRange_zero (F := F))
    have h2 : 2 ^ ((format F).exponentBits - 1) ≤ 2 ^ (format F).exponentBits :=
      Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have h3 := Nat.two_pow_pos ((format F).exponentBits - 1)
    unfold Format.exponentBias at h1
    omega
  have hc := ofScientific_isCanonical (spec := format F) m
    (if s then Int.negOfNat e else Int.ofNat e)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc hx h
  have := toReal_ofScientific_error_le (spec := format F) m
    (if s then Int.negOfNat e else Int.ofNat e) hp hf
  have hsv : (m : ℝ) * 10 ^ (if s then Int.negOfNat e else Int.ofNat e) =
      scientificValue m s e := by
    cases s <;> simp [scientificValue, Int.negOfNat_eq]
  rw [hsv] at this
  rw [unitRoundoff_eq, underflowBound_eq, he]
  exact this

/-- The error law of a decimal literal, from the shape of the type's `ofScientific` `f` (core's
`Float.ofScientific`, `Float32.ofScientific`).

* `hfast`: for `m < 2 ^ P` and `e ≤ E`, `f m s e` is the quotient or product of `ofN m` (a
  conversion of `m : UInt64`) and the table entry `pow e`;
* `hslow`: otherwise `f m s e` unpacks like the model's `ofScientific`;
* `hofN`: `ofN` is the model's exact conversion of a natural number;
* `hpow`: the table entries `pow e`, `e ≤ E`, are exactly `10 ^ e`;
* `P` is at most the number of mantissa bits (so `m` is exact) and at most `64`. -/
theorem ofScientific_error_le_of_table {P E : ℕ} {f : ℕ → Bool → ℕ → F} {ofN : UInt64 → F}
    {pow : ℕ → F} (hP : P ≤ precision F) (hP64 : P ≤ 64)
    (hofN : ∀ n : UInt64, unpack (ofN n) = UnpackedFloat.unpack (format F)
      (UnpackedFloat.pack (format F) (UnpackedFloat.ofNat (format F) n.toNat)))
    (hpow : ∀ e ≤ E, ROps.IsFinite (pow e) ∧ toReal (pow e) = 10 ^ e)
    (hfast : ∀ (m : ℕ) (s : Bool) (e : ℕ), m < 2 ^ P → e ≤ E →
      f m s e = if s then ofN m.toUInt64 / pow e else ofN m.toUInt64 * pow e)
    (hslow : ∀ (m : ℕ) (s : Bool) (e : ℕ), ¬ (m < 2 ^ P ∧ e ≤ E) →
      unpack (f m s e) = UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F)
        (UnpackedFloat.ofScientific (format F) m
          (if s then Int.negOfNat e else Int.ofNat e))))
    {m : ℕ} {s : Bool} {e : ℕ} (h : ROps.IsFinite (f m s e)) :
    |toReal (f m s e) - scientificValue m s e| ≤
      unitRoundoff F * |scientificValue m s e| + underflowBound F := by
  by_cases hfa : m < 2 ^ P ∧ e ≤ E
  · rw [hfast m s e hfa.1 hfa.2] at h ⊢
    have hm64 : m < 2 ^ 64 := lt_of_lt_of_le hfa.1 (Nat.pow_le_pow_right (by norm_num) hP64)
    have hn' : m.toUInt64.toNat = m := by
      simp only [Nat.toUInt64]; exact Nat.mod_eq_of_lt hm64
    have hu := hofN m.toUInt64
    rw [hn'] at hu
    have hx := toReal_of_unpack_eq_ofNat (x := ofN m.toUInt64) (n := m) hu
      (lt_of_lt_of_le hfa.1 (Nat.pow_le_pow_right (by norm_num) hP))
    obtain ⟨hyf, hyv⟩ := hpow e hfa.2
    exact ofScientific_fast_error_le hx.1 hx.2 hyf hyv h
  · exact ofScientific_slow_error_le (hslow m s e hfa) h

/-- A value that unpacks to the positive finite `M * 2 ^ E` is within `b` of `r` if `M * 2 ^ E`
is. For `π` and the other constants of a type, whose `unpack` equation is `rfl`. -/
theorem abs_toReal_sub_le_of_unpack_eq {x : F} {M : ℕ} {E : ℤ} {hM : 0 < M} {r b : ℝ}
    (hx : unpack x = .finite .positive M E hM) (h : |(M : ℝ) * 2 ^ E - r| ≤ b) :
    |toReal x - r| ≤ b := by
  rwa [(toReal_of_unpack_eq_finite hx).2]

end IEEEBinary

/-! ## `LawfulRoundingROps` from the layer -/

/-- The rounding laws of `LawfulRoundingROps F` for an IEEE binary type, assembled from the
generic lemmas of `NumLean.IEEEBinary`. A constructor, not a generic instance: the decimal
literals and `π` are per type (the table of exact powers of ten `exactlyRepresentablePowersOfTen`
and the bits of `π`), and as `IEEEBinary` fields their proofs would put non-definitional per-type
facts into the class, whose fields are `rfl` facts about the model. The two laws are hypotheses
here, and each type states them once. -/
theorem LawfulRoundingROps.ofIEEEBinary {F : Type} [ROps F] [IEEEBinary F]
    (ofScientific_error_le : ∀ {m : ℕ} {s : Bool} {e : ℕ},
      ROps.IsFinite (OfScientific.ofScientific m s e : F) →
        |toReal (OfScientific.ofScientific m s e : F) - scientificValue m s e| ≤
          unitRoundoff F * |scientificValue m s e| + underflowBound F)
    (isFinite_pi : ROps.IsFinite (ROps.pi : F))
    (pi_error_le : |toReal (ROps.pi : F) - Real.pi| ≤ unitRoundoff F * Real.pi)
    (star_eq : ∀ x : F, star x = x) :
    LawfulRoundingROps F where
  star_eq := star_eq
  isRoundingModel :=
    { u_nonneg := IEEEBinary.unitRoundoff_pos.le
      η_nonneg := IEEEBinary.underflowBound_pos.le
      isFinite_add := IEEEBinary.isFinite_add
      isFinite_sub := IEEEBinary.isFinite_sub
      isFinite_mul := IEEEBinary.isFinite_mul
      add_error_le := IEEEBinary.add_error_le
      sub_error_le := IEEEBinary.sub_error_le
      mul_error_le := IEEEBinary.mul_error_le
      div_error_le := IEEEBinary.div_error_le
      toReal_zero := IEEEBinary.toReal_zero
      toReal_zero_add := IEEEBinary.toReal_zero_add }
  isFinite_sqrt := IEEEBinary.isFinite_sqrt
  sqrt_error_le := IEEEBinary.sqrt_error_le
  toReal_one := IEEEBinary.toReal_one
  isFinite_neg := IEEEBinary.isFinite_neg
  toReal_neg := IEEEBinary.toReal_neg
  isFinite_abs := IEEEBinary.isFinite_abs
  toReal_abs := IEEEBinary.toReal_abs
  le_iff_toReal_le := IEEEBinary.le_iff_toReal_le
  lt_iff_toReal_lt := IEEEBinary.lt_iff_toReal_lt
  isFinite_max := IEEEBinary.isFinite_max
  toReal_max := IEEEBinary.toReal_max
  isFinite_min := IEEEBinary.isFinite_min
  toReal_min := IEEEBinary.toReal_min
  isFinite_floor := IEEEBinary.isFinite_floor
  toReal_floor := IEEEBinary.toReal_floor
  isFinite_ceil := IEEEBinary.isFinite_ceil
  toReal_ceil := IEEEBinary.toReal_ceil
  isFinite_round := IEEEBinary.isFinite_round
  toReal_round := IEEEBinary.toReal_round
  toReal_sub_floor := IEEEBinary.toReal_sub_floor
  floorInt_eq := IEEEBinary.floorInt_eq_floor_toReal
  cellIndex_eq := IEEEBinary.cellIndex_eq
  cellIndex_of_isNaN := IEEEBinary.cellIndex_of_isNaN
  ofScientific_error_le := ofScientific_error_le
  isFinite_pi := isFinite_pi
  pi_error_le := pi_error_le

end NumLean
