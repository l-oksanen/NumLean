import Benchmarks.SmallTensor.Common

/-!
# `det` at `AdaptiveFloat Float64` against `det` at `ℚ`: speed and component counts

A report, not a gate: it prints numbers and sets no budget (G1 sets the budgets). The process exits
non-zero only when an untimed check fails.

For each family of `n × n` matrices, `n = 2, 3, 4`, it builds `M` matrices outside the timed region,
at both scalars (`AdaptiveFloat.ofFloat` entries and `IEEEBinary.toRat` entries), and times one pass
over the array computing `SmallTensor.det` and then its sign (`AdaptiveFloat.sign`, `SignType.sign` at
`ℚ`); the signs are folded into a checksum so that nothing is dead. The two sides are timed
alternately within each trial (`Benchmarks.SmallTensor.timeRotating`), the minimum over the trials is
reported, in ns per `det`. Building the entries, the `ℚ` comparison, the statistics and the
regrowth are not timed.

**Kernels** are `@[noinline]` at the literal sizes `h(2, 2)`, `h(3, 3)`, `h(4, 4)` (`detAF₂`, …,
`detQ₄`), because `det` dispatches on the literal `n` through `detUnrolled`.

**Families** (seeded, pseudo-random; `InputRange` in brackets, written `⟨grid exponent, magnitude
exponent⟩`):
* `int10` `⟨0, 10⟩`: integers in `[-1000, 1000]`;
* `dyad30` `⟨-30, 0⟩`: `k / 2 ^ 30`, `|k| ≤ 2 ^ 30`, in `[-1, 1]`;
* `full53` `⟨-52, 1⟩`: a random full mantissa, `±[1, 2)`;
* worst case `wide` `⟨-190, 190⟩`: a random mantissa, binary exponent in `[-138, 189]`;
* worst case `nearFull` `⟨-52, 1⟩` and `nearWide` `⟨-190, 190⟩`: row 1 equals row 0 except one entry,
  replaced by the next float (a nearly singular matrix, whose exact determinant is tiny and sits
  far below the entries);
* worst case `singularWide` `⟨-190, 190⟩`: row 1 is a repeated row of `wide` entries (the exact
  determinant is zero).

Every input passes `InputRange.isValidInput`, and each range has `SupportsDegree Float64 n` for
`n = 2, 3, 4` (by `decide`, below).

**Columns.** `M`: matrices. `size`: the number of components of the exact determinant, min / mean /
max. `ref`: a reference count on the `ℚ` value, the number of 53-bit windows that greedily cover the
set bits of the numerator (`refCount`); this is a cover by components of the same sign, so
signed components can do slightly better, and it is **not a proved minimum**. `regrown`: the size
after regrowing the components largest first, `growAll empty d.toList.reverse` (the `evalRat` is
checked too). `detSize`: the bound `InputRange.detSize r n`. `limit`: the structural limit 4, 24, 192
for `n = 2, 3, 4` (`structLimit`: a product with one entry has at most 2 components, `scale` at
most `2 |e|`, `sum` at most `|e| + |f|`). `AF ns`, `Q ns`: ns per `det` plus sign; `Q/AF`: their
ratio (above 1 when `AdaptiveFloat` is faster).

**Untimed checks**, for every matrix: `evalRat` of the determinant equals the `ℚ` determinant, the
expansion is nonoverlapping, its sign is the `ℚ` sign, the regrown expansion has the same value, and
the two checksums agree.

Run it pinned to an idle core, after `lake build adaptiveFloatDetBenchmark`:

`env LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/adaptiveFloatDetBenchmark`

with the optional arguments `[trials [matrices [reps [seed]]]]` (defaults 11, 64, 20, 1), `reps`
being the number of passes over the array in one timed region. `/proc/loadavg` is printed before and
after.

`scripts/c_baseline.sh` is not used: its harness needs a C side and a budget file, and this report
has neither; G1 sets the budgets.
-/

open NumLean NumLean.FinHTuple NumLean.SmallTensor

namespace Benchmarks.AdaptiveFloatDet

/-! ### The side conditions, by `decide` -/

example : (InputRange.mk 0 10).SupportsDegree Float64 2 := by decide
example : (InputRange.mk 0 10).SupportsDegree Float64 3 := by decide
example : (InputRange.mk 0 10).SupportsDegree Float64 4 := by decide
example : (InputRange.mk (-30) 0).SupportsDegree Float64 2 := by decide
example : (InputRange.mk (-30) 0).SupportsDegree Float64 3 := by decide
example : (InputRange.mk (-30) 0).SupportsDegree Float64 4 := by decide
example : (InputRange.mk (-52) 1).SupportsDegree Float64 2 := by decide
example : (InputRange.mk (-52) 1).SupportsDegree Float64 3 := by decide
example : (InputRange.mk (-52) 1).SupportsDegree Float64 4 := by decide
example : (InputRange.mk (-190) 190).SupportsDegree Float64 2 := by decide
example : (InputRange.mk (-190) 190).SupportsDegree Float64 3 := by decide
example : (InputRange.mk (-190) 190).SupportsDegree Float64 4 := by decide

/-! ### Kernels at literal sizes -/

@[noinline] def detAF₂ (A : @& SmallTensor (AdaptiveFloat Float64) h(2, 2)) : AdaptiveFloat Float64 :=
  A.det

@[noinline] def detAF₃ (A : @& SmallTensor (AdaptiveFloat Float64) h(3, 3)) : AdaptiveFloat Float64 :=
  A.det

@[noinline] def detAF₄ (A : @& SmallTensor (AdaptiveFloat Float64) h(4, 4)) : AdaptiveFloat Float64 :=
  A.det

@[noinline] def detQ₂ (A : @& SmallTensor ℚ h(2, 2)) : ℚ := A.det

@[noinline] def detQ₃ (A : @& SmallTensor ℚ h(3, 3)) : ℚ := A.det

@[noinline] def detQ₄ (A : @& SmallTensor ℚ h(4, 4)) : ℚ := A.det

/-- The code of a sign in the checksum. -/
def signCode (s : SignType) : UInt64 :=
  match s with
  | .zero => 1
  | .pos => 2
  | .neg => 3

/-- One step of the checksum. -/
@[inline] def mix (acc code : UInt64) : UInt64 := acc * 1000003 + code

/-- The timed pass at `AdaptiveFloat Float64`: `det` and its sign of every matrix, folded into the
checksum `acc`. -/
def passAF {n : Nat} (kern : SmallTensor (AdaptiveFloat Float64) h(n, n) → AdaptiveFloat Float64)
    (As : Array (SmallTensor (AdaptiveFloat Float64) h(n, n))) (acc : UInt64) : UInt64 :=
  As.foldl (fun a A => mix a (signCode (kern A).sign)) acc

/-- The timed pass at `ℚ`: `det` and its sign of every matrix, folded into the checksum `acc`. -/
def passQ {n : Nat} (kern : SmallTensor ℚ h(n, n) → ℚ) (Bs : Array (SmallTensor ℚ h(n, n)))
    (acc : UInt64) : UInt64 :=
  Bs.foldl (fun a B => mix a (signCode (SignType.sign (kern B)))) acc

/-! ### Generators -/

/-- A pseudo-random bit pattern (a mixed LCG). -/
def sample (i : Nat) : UInt64 :=
  let s := (i.toUInt64 + 1) * 6364136223846793005 + 1442695040888963407
  let s := (s ^^^ (s >>> 29)) * 0xBF58476D1CE4E5B9
  s ^^^ (s >>> 32)

/-- The random bits of entry `(i, j)` of matrix `s`. -/
def bits (s i j : Nat) : UInt64 := sample (1000003 * s + 1009 * i + 7 * j + 1)

/-- An integer entry in `[-1000, 1000]`. -/
def intF (s i j : Nat) : Float :=
  Float.ofInt (((bits s i j >>> 11).toNat % 2001 : Nat) - 1000 : Int)

/-- A dyadic entry `k / 2 ^ 30` with `|k| ≤ 2 ^ 30`: in `[-1, 1]`, on the grid `2 ^ (-30)`. -/
def dyadF (s i j : Nat) : Float :=
  Float.ofInt (((bits s i j >>> 11).toNat % (2 ^ 31 + 1) : Nat) - 2 ^ 30 : Int) / 1073741824.0

/-- A float with a random sign and mantissa and the exponent field `e`. -/
def withExp (r : UInt64) (e : Nat) : Float :=
  Float.ofBits ((r &&& (0x800FFFFFFFFFFFFF : UInt64)) ||| (e.toUInt64 <<< 52))

/-- A full-mantissa entry in `±[1, 2)`, on the grid `2 ^ (-52)`. -/
def fullF (s i j : Nat) : Float := withExp (bits s i j) 1023

/-- A wide entry: a random normal float with binary exponent in `[-138, 189]`, so `|x| < 2 ^ 190`
and it is a multiple of `2 ^ (-190)`. -/
def wideF (s i j : Nat) : Float :=
  let r := bits s i j
  withExp r (885 + (r >>> 52).toNat % 328)

/-- Row `1` of `g` replaced by row `0`, with the entry at column `c` replaced by the next float. -/
def nearUlpRow (g : Nat → Nat → Float) (c : Nat) : Nat → Nat → Float :=
  fun i j => if i == 1 then
    (if j == c then Float.ofBits ((g 0 j).toBits + 1) else g 0 j) else g i j

/-- Row `1` of `g` replaced by row `0`. -/
def repeatRow (g : Nat → Nat → Float) : Nat → Nat → Float :=
  fun i j => if i == 1 then g 0 j else g i j

/-- A family of matrices: entry `(i, j)` of matrix `s` is `gen s i j`; all entries are valid inputs
for `range`. -/
structure Family where
  /-- the name in the report -/
  name : String
  /-- the range of the inputs -/
  range : InputRange
  /-- entry `(i, j)` of matrix `s` -/
  gen : Nat → Nat → Nat → Float

/-- The families of the report. -/
def families : List Family :=
  [ ⟨"int10", ⟨0, 10⟩, intF⟩
  , ⟨"dyad30", ⟨-30, 0⟩, dyadF⟩
  , ⟨"full53", ⟨-52, 1⟩, fullF⟩
  , ⟨"wide", ⟨-190, 190⟩, wideF⟩
  , ⟨"nearFull", ⟨-52, 1⟩, fun s => nearUlpRow (fullF s) (s % 2)⟩
  , ⟨"nearWide", ⟨-190, 190⟩, fun s => nearUlpRow (wideF s) (s % 2)⟩
  , ⟨"singularWide", ⟨-190, 190⟩, fun s => repeatRow (wideF s)⟩ ]

/-! ### Statistics (outside the timed region) -/

/-- The reference count of a rational `q`: the number of 53-bit windows that greedily cover the set
bits of the numerator of `q`, starting at the lowest set bit and opening a new window at the next set
bit above the current one. It is the size of a cover of `q` by dyadic rationals of the same sign with
53 significant bits each. Signed components can do slightly better; this is **not a proved minimum**
of the number of components of an expansion of `q`. -/
def refCount (q : ℚ) : Nat := Id.run do
  let mut m := q.num.natAbs
  let mut count := 0
  -- every window removes at least 53 bits
  for _ in [0:m.log2 / 53 + 2] do
    if m != 0 then
      -- `m ^^^ (m - 1)` is `2 ^ (tz + 1) - 1` for `tz` trailing zeros
      let tz := (m ^^^ (m - 1)).log2
      m := m >>> (tz + 53)
      count := count + 1
  return count

/-- The structural limit on the number of components of a determinant of degree `k`: the Laplace
expansion has `k` terms, each a product of an entry and a minor (`mul` by a single component:
`scale`, at most `2 |e|` components), and `sum` has at most `|e| + |f|` components. -/
def structLimit (k : Nat) : Nat :=
  match k with
  | 0 => 1
  | 1 => 1
  | k + 2 => (k + 2) * 2 * structLimit (k + 1)

/-- Minimum, sum and maximum of a statistic. -/
structure Stat where
  /-- the smallest value -/
  lo : Nat := 0
  /-- the sum of the values -/
  total : Nat := 0
  /-- the largest value -/
  hi : Nat := 0
  /-- the number of values -/
  count : Nat := 0

/-- `s` with the value `x` added. -/
def Stat.add (s : Stat) (x : Nat) : Stat :=
  { lo := if s.count == 0 || x < s.lo then x else s.lo
    total := s.total + x
    hi := if x > s.hi then x else s.hi
    count := s.count + 1 }

/-- The mean of the values. -/
def Stat.mean (s : Stat) : Float := Float.ofNat s.total / Float.ofNat (max s.count 1)

/-- What the untimed pass over a family collects. -/
structure Stats where
  /-- `size` of the determinants -/
  size : Stat := {}
  /-- `refCount` of the `ℚ` determinants -/
  ref : Stat := {}
  /-- the size after regrowing largest first -/
  regrown : Stat := {}
  /-- the number of failed checks -/
  bad : Nat := 0

/-- The untimed check and statistics of one matrix: `d` is the determinant at `AdaptiveFloat`, `q`
the one at `ℚ`. -/
def Stats.add (st : Stats) (d : AdaptiveFloat Float64) (q : ℚ) : Stats :=
  let regrown := AdaptiveFloat.growAll AdaptiveFloat.empty d.toList.reverse
  let ok := d.evalRat == q && d.isNonoverlapping && d.sign == SignType.sign q &&
    regrown.evalRat == q
  { size := st.size.add d.size
    ref := st.ref.add (refCount q)
    regrown := st.regrown.add regrown.size
    bad := st.bad + (if ok then 0 else 1) }

/-! ### The report -/

/-- The matrices of one family at one size, at both scalars. -/
def build (n : Nat) (fam : Family) (count seed : Nat) :
    Array (SmallTensor (AdaptiveFloat Float64) h(n, n)) × Array (SmallTensor ℚ h(n, n)) :=
  let g := fun s => fam.gen (seed * 7919 + s)
  ((Array.range count).map fun s => ⊞ i j => AdaptiveFloat.ofFloat (g s i j),
   (Array.range count).map fun s => ⊞ i j => IEEEBinary.toRat (g s i j))

/-- All inputs of the matrix `s` of the family are valid for its range. -/
def validInputs (n : Nat) (fam : Family) (g : Nat → Nat → Nat → Float) (s : Nat) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => fam.range.isValidInput (g s i j)

/-- Runs one family at the size `n` with the kernels `kAF`, `kQ`: the untimed checks, the timing,
and one row of the report. Returns the number of failed checks. -/
def runCase {n : Nat} (fam : Family) (kAF : SmallTensor (AdaptiveFloat Float64) h(n, n) → AdaptiveFloat Float64)
    (kQ : SmallTensor ℚ h(n, n) → ℚ) (trials count reps seed : Nat) : IO Nat := do
  let g := fun s => fam.gen (seed * 7919 + s)
  let (As, Bs) := build n fam count seed
  -- untimed: validity of the inputs, the value against `ℚ`, nonoverlap, sign, regrowth
  let mut st : Stats := {}
  let mut invalid := 0
  for s in [0:count] do
    unless validInputs n fam g s do invalid := invalid + 1
    match As[s]?, Bs[s]? with
    | some A, some B => st := st.add (kAF A) (kQ B)
    | _, _ => invalid := invalid + 1
  let supports := decide (fam.range.SupportsDegree Float64 n)
  -- timed: one pass over the array per repetition, the two sides alternating
  let (ns, sums) ← Benchmarks.SmallTensor.timeRotating reps trials #[(0 : UInt64), 0]
    #[passAF kAF As, passQ kQ Bs]
  let perDet := fun (x : Float) => x / Float.ofNat (max count 1)
  let nsAF := perDet ns[0]!
  let nsQ := perDet ns[1]!
  let sameSums := sums[0]! == sums[1]!
  let bad := st.bad + invalid + (if supports then 0 else 1) + (if sameSums then 0 else 1)
  let w := Benchmarks.SmallTensor.padRight
  let f := Benchmarks.SmallTensor.fmt
  let r := fam.range
  IO.println s!"{w 14 fam.name}{w 3 (toString n)}{w 5 (toString count)}\
    {w 7 (toString st.size.lo)}{w 9 (f st.size.mean)}{w 7 (toString st.size.hi)}\
    {w 9 (f st.ref.mean)}{w 7 (toString st.ref.hi)}\
    {w 9 (f st.regrown.mean)}{w 7 (toString st.regrown.hi)}\
    {w 8 (toString (r.detSize n))}{w 7 (toString (structLimit n))}\
    {w 12 (f nsAF)}{w 12 (f nsQ)}{f (nsQ / nsAF)}{if bad == 0 then "" else s!"  FAILED ({bad})"}"
  return bad

/-- The header of the report. -/
def header : String :=
  let w := Benchmarks.SmallTensor.padRight
  s!"{w 14 "family"}{w 3 "n"}{w 5 "M"}{w 7 "szmin"}{w 9 "szmean"}{w 7 "szmax"}\
    {w 9 "refmean"}{w 7 "refmax"}{w 9 "regmean"}{w 7 "regmax"}{w 8 "detSize"}{w 7 "limit"}\
    {w 12 "AF ns/det"}{w 12 "Q ns/det"}Q/AF"

def main (args : List String) : IO UInt32 := do
  let trials := (args[0]? >>= String.toNat?).getD 11
  let count := (args[1]? >>= String.toNat?).getD 64
  let reps := (args[2]? >>= String.toNat?).getD 20
  let seed := (args[3]? >>= String.toNat?).getD 1
  IO.println s!"adaptiveFloatDetBenchmark: {count} matrices per family, {reps} passes per timed \
    region, {trials} trials, seed {seed}"
  IO.println s!"load at start: {← Benchmarks.SmallTensor.loadavg}"
  IO.println "columns: size = components of the exact det (min, mean, max); ref = 53-bit windows \
    covering the numerator's set bits (not a proved minimum); reg = size after regrowing largest \
    first; detSize = InputRange.detSize; limit = structural limit; ns per det plus sign"
  IO.println header
  let mut bad := 0
  for fam in families do
    bad := bad + (← runCase fam detAF₂ detQ₂ trials count reps seed)
    bad := bad + (← runCase fam detAF₃ detQ₃ trials count reps seed)
    bad := bad + (← runCase fam detAF₄ detQ₄ trials count reps seed)
  IO.println s!"load at end: {← Benchmarks.SmallTensor.loadavg}"
  if bad == 0 then
    IO.println "all checks passed"
    return 0
  else
    IO.eprintln s!"{bad} check(s) failed"
    return 1

end Benchmarks.AdaptiveFloatDet

def main (args : List String) : IO UInt32 := Benchmarks.AdaptiveFloatDet.main args
