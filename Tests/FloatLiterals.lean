module

public import NumLean
public meta import NumLean.Data.Scalars.Float32.Algebra
public meta import NumLean.Data.Scalars.Complex64.Algebra

@[expose] public section

/-! Correctly rounded rational casts and decimal literals (plan B3, gap N4).

Expected bit patterns were generated with exact rational arithmetic (Python `fractions`, the
binary64 ones cross-checked against `float(Fraction)`), so they are independent of Lean's model. -/

namespace NumLean.Tests.FloatLiterals

open NumLean

-- `Float`/`Float32` literals are the fast instances of `FastLiterals`, equal to core's at instance
-- transparency; generic scalars get `FieldOps.toOfScientific`, i.e. the type's own literals (at
-- Mathlib fields the `NNRatCast` path, through the correctly rounded `NNRatCast`).
example : (inferInstance : OfScientific Float) = instOfScientificFloat := by
  with_reducible_and_instances rfl
example : (inferInstance : OfScientific Float32) = instOfScientificFloat32 := by
  with_reducible_and_instances rfl
example {R : Type} [ROps R] : OfScientific R := inferInstance
example {R K : Type} [FieldOps R] [RCOps R K] : OfScientific K := inferInstance

-- the integer casts are core's correctly rounded conversions
example (n : ℤ) : (n : Float) = n.toFloat := rfl
example (n : ℤ) : (n : Float32) = n.toFloat32 := rfl

-- the rational casts are `NumLean.Float64.ofRat`/`NumLean.Float32.ofRat`
example (q : ℚ) : (q : Float) = NumLean.Float64.ofRat q := rfl
example (q : ℚ≥0) : (q : Float) = NumLean.Float64.ofRat q := rfl
example (q : ℚ) : (q : Float32) = NumLean.Float32.ofRat q := rfl
example (q : ℚ≥0) : (q : Float32) = NumLean.Float32.ofRat q := rfl

/-- A decimal constant: as a rational, as core's `Float`/`Float32` literal, and the correctly
rounded bit patterns. -/
structure DecCase where
  name : String
  q : ℚ
  f64 : Float
  f32 : Float32
  bits64 : UInt64
  bits32 : UInt32

/-- Gauss–Kronrod (G7K15) nodes and weights (33 digits), Tsit5 coefficients (16–17 digits), and
range edge cases. -/
def decCases : List DecCase := [
  ⟨"0.991455371120812639206854697526329", (0.991455371120812639206854697526329 : ℚ), (0.991455371120812639206854697526329 : Float), (0.991455371120812639206854697526329 : Float32), 0x3FEFBA009D4D09B1, 0x3F7DD005⟩,
  ⟨"0.949107912342758524526189684047851", (0.949107912342758524526189684047851 : ℚ), (0.949107912342758524526189684047851 : Float), (0.949107912342758524526189684047851 : Float32), 0x3FEE5F178E7C6229, 0x3F72F8BC⟩,
  ⟨"0.864864423359769072789712788640926", (0.864864423359769072789712788640926 : ℚ), (0.864864423359769072789712788640926 : Float), (0.864864423359769072789712788640926 : Float32), 0x3FEBACF827B9BB3E, 0x3F5D67C1⟩,
  ⟨"0.741531185599394439863864773280788", (0.741531185599394439863864773280788 : ℚ), (0.741531185599394439863864773280788 : Float), (0.741531185599394439863864773280788 : Float32), 0x3FE7BA9F9BE3A1D6, 0x3F3DD4FD⟩,
  ⟨"0.586087235467691130294144845693013", (0.586087235467691130294144845693013 : ℚ), (0.586087235467691130294144845693013 : Float), (0.586087235467691130294144845693013 : Float32), 0x3FE2C13A049DFA24, 0x3F1609D0⟩,
  ⟨"0.405845151377397166906606412076961", (0.405845151377397166906606412076961 : ℚ), (0.405845151377397166906606412076961 : Float), (0.405845151377397166906606412076961 : Float32), 0x3FD9F95DF119FD62, 0x3ECFCAF0⟩,
  ⟨"0.207784955007898467600689403773245", (0.207784955007898467600689403773245 : ℚ), (0.207784955007898467600689403773245 : Float), (0.207784955007898467600689403773245 : Float32), 0x3FCA98B2892E0C77, 0x3E54C594⟩,
  ⟨"0.022935322010529224963732008058970", (0.022935322010529224963732008058970 : ℚ), (0.022935322010529224963732008058970 : Float), (0.022935322010529224963732008058970 : Float32), 0x3F977C5B67D57470, 0x3CBBE2DB⟩,
  ⟨"0.063092092629978553290700663189204", (0.063092092629978553290700663189204 : ℚ), (0.063092092629978553290700663189204 : Float), (0.063092092629978553290700663189204 : Float32), 0x3FB026CDAA7B61C4, 0x3D81366D⟩,
  ⟨"0.104790010322250183839876322541518", (0.104790010322250183839876322541518 : ℚ), (0.104790010322250183839876322541518 : Float), (0.104790010322250183839876322541518 : Float32), 0x3FBAD384A34814C6, 0x3DD69C25⟩,
  ⟨"0.140653259715525918745189590510238", (0.140653259715525918745189590510238 : ℚ), (0.140653259715525918745189590510238 : Float), (0.140653259715525918745189590510238 : Float32), 0x3FC200ED0F46E8C1, 0x3E100768⟩,
  ⟨"0.169004726639267902826583426598550", (0.169004726639267902826583426598550 : ℚ), (0.169004726639267902826583426598550 : Float), (0.169004726639267902826583426598550 : Float32), 0x3FC5A1F266E47D5C, 0x3E2D0F93⟩,
  ⟨"0.190350578064785409913256402421014", (0.190350578064785409913256402421014 : ℚ), (0.190350578064785409913256402421014 : Float), (0.190350578064785409913256402421014 : Float32), 0x3FC85D6861C80EB1, 0x3E42EB43⟩,
  ⟨"0.204432940075298892414161999234649", (0.204432940075298892414161999234649 : ℚ), (0.204432940075298892414161999234649 : Float), (0.204432940075298892414161999234649 : Float32), 0x3FCA2ADBCBEC9CD8, 0x3E5156DE⟩,
  ⟨"0.209482141084727828012999174891714", (0.209482141084727828012999174891714 : ℚ), (0.209482141084727828012999174891714 : Float), (0.209482141084727828012999174891714 : Float32), 0x3FCAD04F9087090F, 0x3E56827D⟩,
  ⟨"0.9800255409045097", (0.9800255409045097 : ℚ), (0.9800255409045097 : Float), (0.9800255409045097 : Float32), 0x3FEF5C5E85EDBF1D, 0x3F7AE2F4⟩,
  ⟨"0.3354806554923570", (0.3354806554923570 : ℚ), (0.3354806554923570 : Float), (0.3354806554923570 : Float32), 0x3FD57883DAF1F0B3, 0x3EABC41F⟩,
  ⟨"0.09646076681806523", (0.09646076681806523 : ℚ), (0.09646076681806523 : Float), (0.09646076681806523 : Float32), 0x3FB8B1A71ED4A6EE, 0x3DC58D39⟩,
  ⟨"0.4798896504144996", (0.4798896504144996 : ℚ), (0.4798896504144996 : Float), (0.4798896504144996 : Float32), 0x3FDEB683148E0688, 0x3EF5B419⟩,
  ⟨"1.379008574103742", (1.379008574103742 : ℚ), (1.379008574103742 : Float), (1.379008574103742 : Float32), 0x3FF6106B4B6ADDDB, 0x3FB0835A⟩,
  ⟨"3.290069515436081", (3.290069515436081 : ℚ), (3.290069515436081 : Float), (3.290069515436081 : Float32), 0x400A520FF752EA91, 0x40529080⟩,
  ⟨"2.324710524099774", (2.324710524099774 : ℚ), (2.324710524099774 : Float), (2.324710524099774 : Float32), 0x40029901D4CD6786, 0x4014C80F⟩,
  ⟨"6.359448489975075", (6.359448489975075 : ℚ), (6.359448489975075 : Float), (6.359448489975075 : Float32), 0x4019701343D4287B, 0x40CB809A⟩,
  ⟨"4.362295432869581", (4.362295432869581 : ℚ), (4.362295432869581 : Float), (4.362295432869581 : Float32), 0x401172FD92EEA8F9, 0x408B97ED⟩,
  ⟨"0.1", (0.1 : ℚ), (0.1 : Float), (0.1 : Float32), 0x3FB999999999999A, 0x3DCCCCCD⟩,
  ⟨"1e300", (1e300 : ℚ), (1e300 : Float), (1e300 : Float32), 0x7E37E43C8800759C, 0x7F800000⟩,
  ⟨"1e-300", (1e-300 : ℚ), (1e-300 : Float), (1e-300 : Float32), 0x01A56E1FC2F8F359, 0x00000000⟩,
  ⟨"5e-324", (5e-324 : ℚ), (5e-324 : Float), (5e-324 : Float32), 0x0000000000000001, 0x00000000⟩,
  ⟨"2.2250738585072014e-308", (2.2250738585072014e-308 : ℚ), (2.2250738585072014e-308 : Float), (2.2250738585072014e-308 : Float32), 0x0010000000000000, 0x00000000⟩,
  ⟨"1.7976931348623157e308", (1.7976931348623157e308 : ℚ), (1.7976931348623157e308 : Float), (1.7976931348623157e308 : Float32), 0x7FEFFFFFFFFFFFFF, 0x7F800000⟩
]

/-- An exact rational (Dormand–Prince coefficients, ties) and its correctly rounded bits. -/
structure RatCase where
  name : String
  q : ℚ
  bits64 : UInt64
  bits32 : UInt32

def ratCases : List RatCase := [
  ⟨"35/384", ((35 : ℚ) / 384), 0x3FB7555555555555, 0x3DBAAAAB⟩,
  ⟨"500/1113", ((500 : ℚ) / 1113), 0x3FDCC0499A5605FB, 0x3EE6024D⟩,
  ⟨"125/192", ((125 : ℚ) / 192), 0x3FE4D55555555555, 0x3F26AAAB⟩,
  ⟨"-2187/6784", ((-2187 : ℚ) / 6784), 0xBFD4A1CFB2B78C13, 0xBEA50E7E⟩,
  ⟨"11/84", ((11 : ℚ) / 84), 0x3FC0C30C30C30C31, 0x3E061862⟩,
  ⟨"5179/57600", ((5179 : ℚ) / 57600), 0x3FB7048D159E26AF, 0x3DB82469⟩,
  ⟨"7571/16695", ((7571 : ℚ) / 16695), 0x3FDD05F703AA30FA, 0x3EE82FB8⟩,
  ⟨"393/640", ((393 : ℚ) / 640), 0x3FE3A66666666666, 0x3F1D3333⟩,
  ⟨"-92097/339200", ((-92097 : ℚ) / 339200), 0xBFD16075785E4908, 0xBE8B03AC⟩,
  ⟨"187/2100", ((187 : ℚ) / 2100), 0x3FB6CBD323989FF0, 0x3DB65E99⟩,
  ⟨"1/40", ((1 : ℚ) / 40), 0x3F9999999999999A, 0x3CCCCCCD⟩,
  ⟨"44/45", ((44 : ℚ) / 45), 0x3FEF49F49F49F49F, 0x3F7A4FA5⟩,
  ⟨"-56/15", ((-56 : ℚ) / 15), 0xC00DDDDDDDDDDDDE, 0xC06EEEEF⟩,
  ⟨"32/9", ((32 : ℚ) / 9), 0x400C71C71C71C71C, 0x40638E39⟩,
  ⟨"19372/6561", ((19372 : ℚ) / 6561), 0x40079EEC0FC37181, 0x403CF760⟩,
  ⟨"-25360/2187", ((-25360 : ℚ) / 2187), 0xC027310BD29520E4, 0xC139885F⟩,
  ⟨"64448/6561", ((64448 : ℚ) / 6561), 0x4023A552363C5290, 0x411D2A92⟩,
  ⟨"-212/729", ((-212 : ℚ) / 729), 0xBFD29C9EBA1E3345, 0xBE94E4F6⟩,
  ⟨"9017/3168", ((9017 : ℚ) / 3168), 0x4006C52BF5A814B0, 0x40362960⟩,
  ⟨"-355/33", ((-355 : ℚ) / 33), 0xC02583E0F83E0F84, 0xC12C1F08⟩,
  ⟨"46732/5247", ((46732 : ℚ) / 5247), 0x4021D016A3721E8B, 0x410E80B5⟩,
  ⟨"49/176", ((49 : ℚ) / 176), 0x3FD1D1745D1745D1, 0x3E8E8BA3⟩,
  ⟨"-5103/18656", ((-5103 : ℚ) / 18656), 0xBFD1818970D9CC2F, 0xBE8C0C4C⟩,
  ⟨"1/2", ((1 : ℚ) / 2), 0x3FE0000000000000, 0x3F000000⟩,
  ⟨"-3/4", ((-3 : ℚ) / 4), 0xBFE8000000000000, 0xBF400000⟩,
  ⟨"1/3", ((1 : ℚ) / 3), 0x3FD5555555555555, 0x3EAAAAAB⟩,
  ⟨"9007199254740993", ((9007199254740993 : ℚ) / 1), 0x4340000000000000, 0x5A000000⟩,
  ⟨"9007199254740995", ((9007199254740995 : ℚ) / 1), 0x4340000000000002, 0x5A000000⟩,
  ⟨"-1/10", ((-1 : ℚ) / 10), 0xBFB999999999999A, 0xBDCCCCCD⟩
]

/-- An integer and its correctly rounded bits. `IntCast Float`/`Float32` used to wrap through
`Int64`/`Int32`; now they are core's `Int.toFloat`/`Int.toFloat32` (the model path above `2^53`
resp. `2^24`). -/
structure IntCase where
  name : String
  n : ℤ
  bits64 : UInt64
  bits32 : UInt32

def intCases : List IntCase := [
  ⟨"2^63", 2 ^ 63, 0x43E0000000000000, 0x5F000000⟩,
  ⟨"2^63 + 1", 2 ^ 63 + 1, 0x43E0000000000000, 0x5F000000⟩,
  ⟨"-(2^64)", -(2 ^ 64), 0xC3F0000000000000, 0xDF800000⟩,
  ⟨"2^53 + 1", 2 ^ 53 + 1, 0x4340000000000000, 0x5A000000⟩,
  ⟨"2^53 + 3", 2 ^ 53 + 3, 0x4340000000000002, 0x5A000000⟩,
  ⟨"2^1024", 2 ^ 1024, 0x7FF0000000000000, 0x7F800000⟩,
  ⟨"-(2^1024)", -(2 ^ 1024), 0xFFF0000000000000, 0xFF800000⟩,
  ⟨"2^24 + 1", 2 ^ 24 + 1, 0x4170000010000000, 0x4B800000⟩,
  ⟨"2^24 + 3", 2 ^ 24 + 3, 0x4170000030000000, 0x4B800002⟩,
  ⟨"2^128", 2 ^ 128, 0x47F0000000000000, 0x7F800000⟩,
  ⟨"2^63 + 2^11", 2 ^ 63 + 2 ^ 11, 0x43E0000000000001, 0x5F000000⟩,
  ⟨"-(2^63 + 2^11 + 1)", -(2 ^ 63 + 2 ^ 11 + 1), 0xC3E0000000000001, 0xDF000000⟩,
  ⟨"10^30", 10 ^ 30, 0x46293E5939A08CEA, 0x7149F2CA⟩,
  ⟨"-12345678901234567890123", -12345678901234567890123, 0xC484EA15B273B38A, 0xE42750AE⟩
]

/-- The 33-digit Gauss–Kronrod node written in generic code: `OfScientific R` comes from
`FieldOps.toOfScientific` (before 2026-10-20 from `NNRatCast.toOfScientific`). Before B3 this was
`0.0` at `Float` (numerator ≥ 2⁶³ wrapped). -/
def gkNode {R : Type} [ROps R] : R := 0.991455371120812639206854697526329

def gkNodeC {R K : Type} [FieldOps R] [RCOps R K] : K := 0.991455371120812639206854697526329

def smallLit {R : Type} [ROps R] : R := 1.5e-3

def bits64 (q : ℚ) : UInt64 := (q : Float).toBits

def bits32 (q : ℚ) : UInt32 := (q : Float32).toBits

def check (name : String) (ok : Bool) : IO Unit :=
  unless ok do
    throw <| IO.userError s!"FloatLiterals eval failed: {name}"

def run : IO Unit := do
  for c in decCases do
    check s!"{c.name}: (q : Float) bits" ((c.q : Float).toBits == c.bits64)
    check s!"{c.name}: Float literal bits" (c.f64.toBits == c.bits64)
    check s!"{c.name}: (q : Float32) bits" ((c.q : Float32).toBits == c.bits32)
    check s!"{c.name}: Float32 literal bits" (c.f32.toBits == c.bits32)
  for c in ratCases do
    check s!"{c.name}: (q : Float) bits" ((c.q : Float).toBits == c.bits64)
    check s!"{c.name}: (q : Float32) bits" ((c.q : Float32).toBits == c.bits32)
  for c in intCases do
    check s!"{c.name}: (n : Float) bits" ((c.n : Float).toBits == c.bits64)
    check s!"{c.name}: (n : Float32) bits" ((c.n : Float32).toBits == c.bits32)
    check s!"{c.name}: (n : Complex64).re bits" ((c.n : Complex64).re.toBits == c.bits64)
    check s!"{c.name}: (n : Complex32).re bits" ((c.n : Complex32).re.toBits == c.bits32)
    check s!"{c.name}: n • 1 bits" ((c.n • (1 : Float)).toBits == c.bits64)
    if 0 ≤ c.n then
      -- `NatCast` was already core's correctly rounded `Nat.toFloat`/`Nat.toFloat32`
      check s!"{c.name}: (n : ℕ) : Float bits" ((c.n.toNat : Float).toBits == c.bits64)
      check s!"{c.name}: (n : ℕ) : Float32 bits" ((c.n.toNat : Float32).toBits == c.bits32)
  -- the 33-digit node through the generic literal path
  let node : Float := gkNode
  check "gk node not zero" (node != 0)
  check "gk node generic = literal" (node.toBits == 0x3FEFBA009D4D09B1)
  check "gk node generic Float32" ((gkNode : Float32).toBits == 0x3F7DD005)
  check "gk node Complex64" ((gkNodeC : Complex64).re.toBits == 0x3FEFBA009D4D09B1)
  -- generic literal path agrees with core's literal
  check "1.5e-3 generic = core" ((smallLit : Float).toBits == (1.5e-3 : Float).toBits)
  check "1.5e-3 generic = core (Float32)"
    ((smallLit : Float32).toBits == (1.5e-3 : Float32).toBits)
  -- zero, overflow, underflow, ties in the subnormal range
  check "0" (bits64 0 == 0)
  check "1e400 = inf" (bits64 ((10 : ℚ) ^ 400) == 0x7FF0000000000000)
  check "-1e400 = -inf" (bits64 (-(10 : ℚ) ^ 400) == 0xFFF0000000000000)
  check "1e-400 = +0" (bits64 ((1 : ℚ) / 10 ^ 400) == 0)
  check "-1e-400 = -0" (bits64 ((-1 : ℚ) / 10 ^ 400) == 0x8000000000000000)
  check "2^-1075 ties to 0" (bits64 ((1 : ℚ) / 2 ^ 1075) == 0)
  check "3 * 2^-1076 ties to min subnormal" (bits64 ((3 : ℚ) / 2 ^ 1076) == 1)
  check "Float32 0" (bits32 0 == 0)
  check "Float32 1e39 = inf" (bits32 ((10 : ℚ) ^ 39) == 0x7F800000)
  check "Float32 -1e39 = -inf" (bits32 (-(10 : ℚ) ^ 39) == 0xFF800000)
  check "Float32 1e-46 = +0" (bits32 ((1 : ℚ) / 10 ^ 46) == 0)
  check "Float32 min subnormal" (bits32 ((1 : ℚ) / 2 ^ 149) == 1)

end NumLean.Tests.FloatLiterals
