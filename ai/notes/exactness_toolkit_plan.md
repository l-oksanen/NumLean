# Cleanup C2: exactness toolkit on the IEEE-binary layer (2026-10-23)

Owner decision of 2026-10-22/23 (Tomáš): NumLean's cleanup lane is C1 (merged, PR #6) → G2a/G2b
(merged, PRs #7, #8) → **C2 (this note)** → G1 → C3 → C4, one PR each. Scope decided 2026-10-23:
error-free transformations **and** a double-double type, all on C1's generic layer.

This note is the brief for every step; read it fully before touching code, together with
`NumLean/Interfaces/README.md`, `NumLean/Data/Scalars/IEEE/Binary.lean` (C1's layer and its
module docstring) and the design rules of `ai/notes/rounding_plan.md` (rule 1: which Float facts
are allowed; still in force). Never `lake update`, never `lake clean`, never build Mathlib (it is
cached).

## Why

LeanSpecialFunctions step 3 (faithful `exp`/`log` for `Float`/`Float32` from table + polynomial,
written in NumLean) needs the classical exactness results of floating-point arithmetic: an FMA,
error-free transformations to carry the rounding error of a reduction step exactly, exact scaling
by powers of two, the magic-number trick for round-to-integer in range reduction, and
double-double arithmetic for the table lookup and the final reconstruction
(`~/Documents/LeanSpecialFunctions/ai/notes/special_functions_plan.md`, step 1 of the
experiment; read it, do not edit it). Step 2 of that experiment also left a trust gap: its
checker reads binary64 coefficients by their bits (`ofBits64 : UInt64 → ℚ`), and nothing links
that to `toReal (Float.ofBits b)` yet.

These are facts about the format, so they are stated once on `IEEEBinary F` and hold for `Float`
and `Float32` alike (C1's reason to exist).

## Design rules (fixed)

1. **Generic, once.** Every lemma is stated for `[ROps F] [IEEEBinary F]` in the namespace
   `NumLean.IEEEBinary` (or a sub-namespace), never per type. `Float`/`Float32` get only the
   instance fields the layer needs (by `rfl`, as in C1).
2. **Allowed float facts** (rounding plan rule 1, and the owner's rule of 2026-10-21): exactness
   statements ("this operation is exact under these hypotheses", "`s + t = a + b` exactly in ℝ"),
   error bounds, NaN/finiteness facts. No identity that pins an evaluation order or forbids a
   compiler rewrite (no `(a + b) + c = a + (b + c)`-style facts, no "this expression is
   bitwise equal to that one" unless it is an exactness statement about `toReal`).
3. **Hypotheses are explicit and checkable.** Every exactness lemma states its hypotheses on
   `toReal` values and finiteness (`ROps.IsFinite`, no overflow, the exponent condition of
   Sterbenz, "no underflow" as `underflowBound F ≤ |…|` where the classical proof needs it, or the
   underflow-tolerant variant where one exists, e.g. TwoSum and Sterbenz are exact also with
   subnormals; TwoProduct needs the stronger `exactProductBound F ≤ |…|`, see Phase 1).
   Statements use `toReal` and Mathlib's real arithmetic, readable at a glance (let-named
   constants, no unfolded unpacked records).
4. **FMA is one rounding of the exact `a * b + c`.** Its logical body is core's model: the exact
   product-sum of the unpacked arguments, rounded once with the format's round-to-nearest-even
   (`UnpackedFloat` has no `fma`; the plan adds the model function next to C1's code in
   `NumLean/Data/Scalars/IEEE/`). The compiled code calls C `fma`/`fmaf` directly: `@[extern "fma"]`/`@[extern "fmaf"]`
   in the precompiled `FmaNative.lean`, with no `c/` file (owner review of PR #9, 2026-10-23), wired like the existing C `floor`/`ceil`/`round` through
   `implemented_by` (`NumLean/Interfaces/README.md`, the trusted-code list). The C library's `fma` is correctly
   rounded by the C standard; that is the stated assumption, as for `+`/`*` today.
   Where FMA lives (a field of `ROps`, its own ops class such as `FMAOps F`, or only on
   `IEEEBinary` types) is decided in Phase 1 by the planner, with the reason recorded here; the
   gate checks it.
   Ops classes carry the laws every instance satisfies; a `Lawful*` class only for laws floats
   violate.

   **Decision (Phase 1; the gate checks it): FMA is a field of `IEEEBinary`** (`IEEEBinary.fma` with
   `unpack_fma`), instances `Float.exactFma`/`Float32.exactFma` by `rfl`. Reasons: its only law is
   the single rounding of the exact value, which is a statement about the model (a literal law
   `fma a b c = a * b + c` is false for floats, so it is not an `ROps`-class law; it is not a law that
   floats violate either, so it is not a `LawfulROps` law); `ROps` would need an `ℝ` instance whose
   `fma` is `a * b + c`, forcing every `ROps` consumer and the `LawfulRoundingROps` bundle to
   mention FMA for no use (the bounds of rounding plan rule 5 hold with or without contraction); a
   separate `FMAOps F` would add a class parameter to every exactness lemma, and all of them need
   `IEEEBinary F` anyway. A kernel that uses FMA is generic in `[ROps F] [IEEEBinary F]`.
   Files: model `NumLean/Data/Scalars/IEEE/Fma.lean` (`UnpackedFloat.mulExact`, `fma`, `round_any`,
   `normalize_any`, `fma_finite_spec`, `fma_spec`, `isFinite_fma_of_isFinite`); extern
   C `fma`/`fmaf`, bound directly by `@[extern "fma"]`/`@[extern "fmaf"]` in the precompiled
   `NumLean/Data/Scalars/FmaNative.lean` (no `c/` file; review round 1 below); `Float64/Fma.lean`, `Float32/Fma.lean` (`exactFma`,
   `implemented_by NumLean.Native.fma`/`fmaf`); trusted-code entry in
   `NumLean/Interfaces/README.md`; test `Tests/Fma.lean`.
5. **No shims, no aliases.** If a C1 lemma is generalized, the old statement goes, callers move.
6. **Double-double is an ordinary scalar-like structure** over `F` (`hi lo : F`), generic in `F`.
   Its operations are the textbook algorithms (Dekker/Knuth add, FMA-based mul; Joldes–Muller–Popescu
   2017 bounds are the reference), with proved relative error bounds stated against
   `toReal hi + toReal lo`. It is *not* given `ROps` or any law class in this plan (whether it
   should be a scalar of its own is a later decision); it is a toolkit type for kernels.

## Names (final, Phase 1)

Namespaces: the pure-ℝ grid is in `NumLean.Rounding` (no float type, imports only Mathlib); everything
about a float type is in `NumLean.IEEEBinary`, generic in `[ROps F] [IEEEBinary F]` (rule 1); the
bit-pattern reading of a raw format is in `Float.Model.UnpackedFloat`, the binary64/binary32
restatements in `NumLean`. Files are under `NumLean/`.

| Concept | Name | File |
|---|---|---|
| grid of binary floats (pure ℝ) | `Rounding.IsBinaryFloat p emin x`, `IsBinaryFloat.exists_eq_int_mul_of_le_abs`, `.mul_two_zpow_of_le_abs`, `.sub_of_sterbenz` | `Mathlib/Rounding/BinaryFormat.lean` |
| nearest float (pure ℝ, any tie rule) | `Rounding.IsNearestFloat p emin x r`, `isNearestFloat_self`, `.isBinaryFloat`, `.mono` (for `x < x'`), the lattice criterion `isNearestFloat_of_lattice` | `Mathlib/Rounding/BinaryFormat.lean` |
| pure-ℝ error-free facts | `IsNearestFloat.isBinaryFloat_add_sub`, `abs_sub_le_of_normal`, `abs_sub_add_le`, `isBinaryFloat_sub_of_abs_le`, `isBinaryFloat_sub_sub`, `_sub_sub_sub`, `_sub_sub_pos`, `isBinaryFloat_mul_sub`, `IsNearestFloat.magic_round` | `Mathlib/Rounding/ErrorFreeGrid.lean` |
| format constants | `IEEEBinary.precision F`, `one_le_precision`, `two_le_precision`, `emin F`, `maxFinite F`, `minNormal F`, `exactProductBound F` (`Format.maxExponent`, `Format.maxFinite`) | `Data/Scalars/IEEE/Binary.lean`, `Basic.lean`, `Exact.lean`, `ErrorFree.lean` |
| a float's value is on the grid | `IEEEBinary.isBinaryFloat_toReal x : IsBinaryFloat (precision F) (emin F) (toReal x)` | `Data/Scalars/IEEE/Binary.lean` |
| `+ - *` give nearest floats | `isNearestFloat_add`, `_sub`, `_mul` (hypothesis: the result is finite) | `Data/Scalars/IEEE/Binary.lean` |
| exact when the result is on the grid | `toReal_add_of_isBinaryFloat`, `_sub_`, `_mul_`, `_fma_` (operands finite, `\|exact\| ≤ maxFinite F`) | `Data/Scalars/IEEE/Binary.lean` |
| no overflow | `isFinite_add_of_abs_le`, `isFinite_sub_`, `isFinite_mul_`; `abs_toReal_le_maxFinite`, `isBinaryFloat_maxFinite` | `Data/Scalars/IEEE/Exact.lean` |
| **FMA** (rule 4: a field of `IEEEBinary`) | `IEEEBinary.fma`, law `unpack_fma` (the field); consequences `isFinite_fma`, `fma_error_le` (standard model with the underflow term), `isNearestFloat_fma`, `toReal_fma_of_isBinaryFloat`; model function `UnpackedFloat.fma` (`mulExact`, `fma_spec`, `isFinite_fma_of_isFinite`); instances `Float.exactFma`, `Float32.exactFma`; extern `NumLean.Native.fma`/`fmaf` | `Data/Scalars/IEEE/Fma.lean`, `Binary.lean`, `Float64/Fma.lean`, `Float32/Fma.lean`, `FmaNative.lean` |
| bit pattern → float | `IEEEBinary.ofBits` (field with `unpack_ofBits`; `Float.ofBits`, `Float32.ofBits`) | `Data/Scalars/IEEE/Binary.lean` |
| the constant `2^k` | `IEEEBinary.twoPow F k` with `TwoPowInRange F k` (`emin F ≤ k < maxExponent + p`), `isFinite_twoPow`, `toReal_twoPow : toReal (twoPow F k) = 2 ^ k` (generalizes `two63`, `minSubnormal`) | `Data/Scalars/IEEE/Binary.lean` |
| **exact scaling** by `2^k` | `IEEEBinary.scaleB x k = x * twoPow F k`, `toReal_scaleB` (hypotheses `hover : \|toReal x * 2^k\| ≤ maxFinite F`, `hunder : 0 ≤ k ∨ toReal x = 0 ∨ minNormal F ≤ \|toReal x * 2^k\|`) | `Data/Scalars/IEEE/Exact.lean` |
| **Sterbenz** | `IEEEBinary.sterbenz` (`b/2 ≤ a ≤ 2b`, both finite: `IsFinite (a - b) ∧ toReal (a - b) = toReal a - toReal b`) | `Data/Scalars/IEEE/Exact.lean` |
| **Fast2Sum / TwoSum / TwoProd** | `IEEEBinary.fastTwoSum`, `twoSum`, `twoProd` (pairs `(s, t)`, `@[inline]`); `fastTwoSum_spec` (`\|b\| ≤ \|a\|`, `\|a + b\| ≤ maxFinite F`), `twoSum_spec` (`2\|a\|, 2\|b\| ≤ maxFinite F`, no ordering, subnormals allowed), `twoProd_spec` (`\|a b\| ≤ maxFinite F`, `a b = 0 ∨ exactProductBound F ≤ \|a b\|`); each: `IsFinite s ∧ IsFinite t ∧ toReal s + toReal t = exact ∧ \|toReal t\| ≤ unitRoundoff F * \|toReal s\|` | `Data/Scalars/IEEE/ErrorFree.lean` |
| **magic-number rounding** | `IEEEBinary.magicConstant F` (`= 1.5·2^(p-1)`), `roundToIntMagic x = (x + c) - c`, `roundToIntMagic_spec` (`\|toReal x\| ≤ 2^(p-2)`, ties: either neighbour), `toReal_roundToIntMagic_of_not_tie` (see the record below) | `Data/Scalars/IEEE/ErrorFree.lean` |
| **bits → exact value** | `UnpackedFloat.bitsValue spec b : ℚ`, `UnpackedFloat.toReal_unpack`, `IEEEBinary.toReal_ofBits : toReal (ofBits b) = bitsValue (format F) b`; at binary64/binary32 `NumLean.ofBits64 : UInt64 → ℚ`, `ofBits32`, `toReal_float_ofBits : toReal (Float.ofBits b) = ofBits64 b`, `toReal_float32_ofBits` (`ofBits64` is the local restatement of LeanSpecialFunctions' planned `ofBits64`, which does not exist in that repository yet; its plan note only says `ofBits64 : UInt64 → ℚ` for finite values, equal to `m·2^e`) | `Data/Scalars/IEEE/OfBits.lean` (imported from `NumLean.lean` only: it needs `Float64.Rounding`) |
| tests | `Tests/Fma.lean`, `Tests/IEEEExact.lean`, `Tests/IEEEErrorFree.lean`, `Tests/ExactnessAxioms.lean` (`#guard_axioms`), `Tests/CodyWaite.lean` (Phase 3: `reduce`/`reduce_spec`, the worked example); benches `Benchmarks/FmaBenchmark.lean` | |

Checked against the conventions of Mathlib and NumLean:

* Predicates are `Is…` Props (`IsBinaryFloat`, `IsNearestFloat`; Mathlib's `IsUnit`, `IsLUB` style),
  with the format as explicit leading arguments `p emin` and the real number last, so that dot
  notation works (`h.sub_of_sterbenz`). Theorems are `snake_case` with the conclusion first and the
  hypothesis after `_of_` (`toReal_add_of_isBinaryFloat`, `isFinite_add_of_abs_le`), as in Mathlib;
  definitions and the theorem named after a person are `lowerCamelCase` (`twoSum`, `scaleB` after IEEE
  754's `scaleB`, `sterbenz` like Mathlib's `bernoulli`). Specification theorems end in
  `_spec`, as the model's `fma_spec`, `add_spec` do.
* Operations are generic in `[ROps F] [IEEEBinary F]` and live in `NumLean.IEEEBinary`, next to the
  C1 laws (`unpack_add`, `toReal_of_unpack_eq_finite`); finiteness is `ROps.IsFinite` (`IsFinite x`
  in statements), values are `toReal`, constants are named abbrevs (`precision F`, `maxFinite F`),
  not unfolded records.
* Dropped from the first proposal: `toReal_fma` and `toReal_mul_two_pow` (the exact statements need
  hypotheses, so they are `toReal_fma_of_isBinaryFloat` and `toReal_scaleB`); an existence statement
  "some `x : F` has `toReal x = y`" is not stated, `ofBits` is the field that produces floats.
  `DoubleDouble F` with `add`, `mul`, `ofF`, `toReal` stays proposed for Phase 2.

## Phase 1 record: `#guard_axioms` [done]

`Tests/ExactnessAxioms.lean` has `#guard_axioms c₁ c₂ …`, a checked `#print axioms` (it fails on a
missing constant or on any postulate beyond `propext`, `Classical.choice`, `Quot.sound`, and has a
negative test), with one guard per main theorem of Phase 1: the pure-ℝ grid (`isNearestFloat_of_lattice`,
…), the bridge, FMA, `toReal_scaleB`, `sterbenz`, `fastTwoSum_spec`/`twoSum_spec`/`twoProd_spec`,
`roundToIntMagic_spec`, `toReal_ofBits`. Later phases add their theorems there.

## Phase 1 record: magic-number rounding to an integer [done]

* **Statement** (`roundToIntMagic_spec`, `Data/Scalars/IEEE/ErrorFree.lean`; pure-ℝ core
  `IsNearestFloat.magic_round`): for a finite `x` with **`|toReal x| ≤ 2^(p-2)`** and `2^p` a
  finite float (`TwoPowInRange F p`; true for `Float` and `Float32`, checked in
  `Tests/IEEEErrorFree.lean`), `roundToIntMagic x = (x + c) - c` with `c = 1.5·2^(p-1)` is finite,
  `toReal` of it is an integer `n` with `|n| ≤ 2^(p-2)`, and `n` is a nearest integer to `x`
  (`∀ m : ℤ, |n - x| ≤ |m - x|`).
* **Range.** `x + c ∈ [2^(p-1), 2^p]`, where the floats are exactly the integers (spacing 1); the
  subtraction `r - c` is exact by Sterbenz. The range is sharp: for `x = 2^(p-2) + 1` the sum
  `2^p + 1` is a tie between multiples of `2` (the result `2^(p-2)` or `2^(p-2) + 2` is not the
  integer `x`), and for `x < -2^(p-2)` the sum is below `2^(p-1)`, where the floats have spacing
  `1/2`.
* **Ties.** The theorem is stated for any tie-breaking of the rounding (`IsNearestFloat`): on a
  tie `x = m + 1/2` it returns `m` or `m + 1`. With IEEE round to nearest even it is the even one
  (`c` is even for `p ≥ 3`, so `r` and `r - c` have the same parity): `0.5 ↦ 0`, `1.5 ↦ 2`,
  `2.5 ↦ 2`, `-0.5 ↦ 0`, as tested for both types. That is the C `rint` / `roundeven`, **not** the
  library's `ROps.round` and C `round` (ties away from zero): they agree exactly off the ties
  (`toReal_roundToIntMagic_of_not_tie : toReal (roundToIntMagic x) = ⌊toReal x + 1/2⌋` when
  `toReal x ≠ m + 1/2` for all integers `m`). The evenness of the tie is a property of the format's
  rounding rule that the grid vocabulary abstracts away, so it is documented and tested, not
  proved.

## Phase 1 record: benchmarks [done]

`lake exe fmaBenchmark [n] [runs] [order]` (`Benchmarks/FmaBenchmark.lean`; `Benchmarks/fmaBenchmark.sh`
runs it pinned to an odd P-core thread and gated on idle, 4 rounds with alternating `order`). Packed
storage only: `Float` in a `FloatArray`, `Float32` in a `ByteArray` (`Bytes.readFloat32`/`writeFloat32`,
an inline `memcpy`); no boxing. Each row times a baseline and a candidate alternately, run by run
(`timePair`). `n = 10⁶`, 20 runs per round, i7-1280P pinned to CPU 11. Measured after the review of PR #9
(compiled with `-mfma -ffp-contract=off`, `fma` bound directly with `@[extern "fma"]`, inline
`vfmadd`, checked by `Benchmarks/fmaCodeCheck.py`). Conditions: round 0 ungated (the 10 minute gate
limit passed with load 3.97 and CPU 10 and 11 at 13 %); rounds 1–3 passed the gate (load 3.41, 2.36,
2.22; CPU 10 at 2 %, 3 %, 2 %; CPU 11 0 %). Wall times 10.96, 11.03, 9.43, 9.80 s (user ≈ wall, no
suspend). ns per element (minimum over 4 rounds × 20 runs), including the loop, the loads and the
stores of the output. The P-core clock moved between rounds (the baseline minima of one row differ by
up to 25 % between rounds), so the "ratio" is candidate / baseline of the same round: median over the
four rounds, range in brackets:

| row | baseline | candidate | ratio |
|---|---|---|---|
| `fma` map, `Float` (independent iterations) | `a*b+c` 5.21 | `fma` 5.17 | 0.99 (0.99–1.03) |
| `fma` map, `Float32` | 18.51 | 18.18 | 0.99 (0.98–1.00) |
| `fma` chain, `Float` (dependent, a dot product) | `a*b+acc` 2.52 | `fma` 2.40 | 0.96 (0.93–0.98) |
| `fma` chain, `Float32` | 7.71 | 7.48 | 0.98 (0.97–0.99) |
| `twoSum`, `Float` | `a+b` 4.01 | 7.03 | 1.74 (1.72–1.76) |
| `twoSum`, `Float32` | 14.19 | 21.92 | 1.48 (1.46–1.56) |
| `fastTwoSum`, `Float` | `a+b` 4.53 | 8.00 | 1.75 (1.74–1.77) |
| `fastTwoSum`, `Float32` | 13.85 | 20.41 | 1.50 (1.47–1.52) |
| `twoProd`, `Float` | `a*b` 4.82 | 8.29 | 1.75 (1.70–1.76) |
| `twoProd`, `Float32` | 11.22 | 15.89 | 1.43 (1.40–1.47) |
| library `twoSum` / `fastTwoSum` / `twoProd` against a hand-inlined copy, `Float` | 6.27 / 6.69 / 7.85 | 6.81 / 6.91 / 7.78 | 1.03 / 1.00 / 1.00 (1.00–1.09 / 0.97–1.03 / 0.99–1.01) |

Reading: the compiled `fma` is an inline `vfmadd` and costs the same as `a*b+c` in a throughput loop
(ratio 0.99; difference −0.04 ns `Float`, −0.2 ns `Float32`, median over the rounds) and slightly less in a
dependent chain (ratio 0.96 `Float`, 0.98 `Float32`: one fused operation has a shorter latency than a
multiplication followed by an addition). The `Float32` rows are dominated by the `Nat`-offset
`ByteArray` access of the driver (about 15 ns per element before any arithmetic). TwoSum, Fast2Sum
and TwoProd cost about 3.5, 3.8 and 3.7 ns per element more than one plain `+` / `*` (six, three and
two operations plus the second store; difference of the same round, median over the rounds, ranges
3.0–3.7, 3.5–4.0, 3.4–3.9); `twoProd` is no longer dominated by a call. For comparison, with the
wrapper call into `libNumLeanNative` (`numlean_float_fma`, which called libm) the ratios were 1.22
(map) and 1.30 (chain), the `fma` cost about 1.1 ns (`Float`) and 0.7 ns (`Float32`) more than
`a*b+c`, and `twoProd` 4.9 ns more than one `*` (ratio 2.03).

Finding of the benchmark, fixed in this step: `fastTwoSum`, `twoSum` and `twoProd` are generic in
`[ROps F] [IEEEBinary F]` and returned a pair; without `@[inline]` a call at `Float` was not
specialised (dictionary calls, three allocations, boxed floats): about 65–78 ns per element, 7 times
the inlined copy. They are `@[inline]` now and match the hand-inlined copy (ratio 1.00).

## Phase 1: FMA and the error-free transformations [done]

Workflow-step-build: changed

Done (gate passed; `lake build NumLeanAll Tests` 3786 jobs, no warnings). Names and files: the table
under "Names (final, Phase 1)"; records: the three "Phase 1 record" sections above.

- [x] FMA: the model function, the extern (C `fma`/`fmaf` bound directly, no `c/` file), the placement decision (rule 4), and its law: exactly one
  rounding of `toReal a * toReal b + toReal c` (the standard-model bound follows from the layer's
  rounding family), finiteness facts. Tests: compiled `fma` agrees with the model on a table of
  hard cases (exact ties, cancellation, subnormal results, overflow), for `Float` and `Float32`
  (`Tests/Fma.lean`: 45 + 27 rows by `decide +kernel` and `#guard`, plus 20000 random triples per type).
- [x] Exact scaling by `2^k` within the exponent range (`toReal (x * 2^k) = toReal x * 2^k` when no
  overflow and no loss to subnormals), and the existing exact constants used by it (`twoPow`).
- [x] Sterbenz lemma (no underflow hypothesis: it also holds in the subnormal range).
- [x] Fast2Sum (`|b| ≤ |a|`; the exponent-condition variant was not added), TwoSum (no ordering
  hypothesis, subnormals allowed), TwoProduct via FMA: `toReal s + toReal t = toReal a + toReal b`
  (resp. `toReal p + toReal e = toReal a * toReal b`) exactly, plus `|t| ≤ u · |s|`, under explicit
  no-overflow hypotheses (and the product bound for TwoProduct, see the deviation below).
- [x] Magic-number round-to-integer: sharp range `|x| ≤ 2^(p-2)`, stated in "Phase 1 record:
  magic-number rounding".
- [x] Bits → exact value: `toReal (ofBits b)` equals the rational read off the sign, exponent and
  mantissa fields, generic in the format; at binary64 `ofBits64` (a local restatement, nothing
  imported from LeanSpecialFunctions).
- [x] Benches: recorded in "Phase 1 record: benchmarks".

Decisions and deviations the phase settled (they bind Phases 2 and 3):

- **`twoProd_spec` hypothesis is `exactProductBound F = 2^(emin + 2p - 1)`, not `underflowBound F`.**
  The error of a product is a float only when the exponents of the factors add up to at least `emin`;
  `underflowBound F ≤ |a b|` is not enough (`Float`: `a = (1+2^-52)·2^-40`, `b = (1+2^-52)·2^-1000`).
  Any later use of `twoProd` (double-double `mul`) carries this bound, about `2^-969` for `Float`.
- **`IsNearestFloat.mono` needs `x < x'`**; with `x ≤ x'` it is false for tie-breaking (`x = x' = 2.5`).
- **`IEEEBinary` gained the field `ofBits` (law `unpack_ofBits`)**: without it no `x : F` with a given
  `toReal` can be produced, and no existence statement "some `x : F` has `toReal x = y`" is stated.
  Exactness lemmas are stated at the operation level instead (`toReal_add_of_isBinaryFloat`, …). Any
  further class field is the owner's decision.
- **Nearest-float statements exist for `+ - * fma` only**; division and square root do not have
  them yet, so a Phase 2 `div` that needs them is new infrastructure and is out of scope under
  Phase 2's condition.
- `OfBits.lean` is imported from `NumLean.lean` only (it needs `Float64.Rounding`; the `IEEE.lean`
  umbrella would make an import cycle).
- `shift_val` in `Ops.lean` is public now (used by `Fma.lean`); `isFinite_normalize` moved from
  `Floor.lean` to `Ops.lean`. Other changes to existing code only add declarations.
- **Generic `@[inline]` rule.** A generic function over `[ROps F] [IEEEBinary F]` that returns a pair
  or a structure must be `@[inline]`, else a call at `Float` is not specialised and costs 7 times the
  inlined code (boxing, allocation). `fastTwoSum`, `twoSum`, `twoProd` are; Phase 2 operations must be
  too; benchmarking them against a hand-inlined copy is recommended.
- Axiom audit: `Tests/ExactnessAxioms.lean` (`#guard_axioms`); every later phase adds its main
  theorems there. `Tests/Audit.lean` covers the whole library globally.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`; every
main theorem has a `#print axioms` guard in the tests (at most `propext`, `Classical.choice`,
`Quot.sound`); the hard-case tests pass for both types; the placement decision of rule 4 and the
name table recorded here; bench numbers recorded here. The run continues (owner decision of 2026-10-23: all phases in
one run; the owner reviews the PR at the end).

## Phase 2 record: benchmarks [done]

`lake exe doubleDoubleBenchmark [n] [runs] [order]` (`Benchmarks/DoubleDoubleBenchmark.lean`;
`Benchmarks/doubleDoubleBenchmark.sh` runs it pinned and gated, as `fmaBenchmark.sh`).
`DoubleDouble.add`, `mulF` and `mul` for `DoubleDouble Float`, generic in `[ROps F] [IEEEBinary F]`
and `@[inline]`, specialised at `Float`. Packed storage only: the `hi` and `lo` parts of the
operands in `FloatArray`s (`xh, xl, yh, yl`), the `Float` operand of `mulF` in a `FloatArray`, the
two result parts written to two `FloatArray`s; no `DoubleDouble` is stored and no float is boxed in
the loops (check below). The element loops are tail recursive with the floats as parameters (no
`for` over an `MProd` state, whose pair of floats would be boxed at the loop boundary; this was not
measured, the loops were written this way from the start). Data: `n = 10⁶` normalized pairs,
`|hi| ∈ [1/2, 3/2)` with random sign, `|lo| ≤ 2⁻⁵⁴|hi|`; the chains use operands within `2⁻¹⁰` of 1;
no overflow, no subnormals. Each row times a baseline and a candidate alternately, run by run
(`timePair`); 20 runs per round, 4 rounds with `order` 0, 1, 0, 1.

Machine and conditions: i7-1280P (hybrid), `taskset -c 11` (an odd P-core thread). Each round waits
until both threads of the core (CPU 10, 11) are idle (at most 3 % over 3 s) and the 1-minute load is
below 6. Measured after the review of PR #9 (`fma` is an inline `vfmadd`, see the Phase 1 record).
All four rounds passed the gate (load 3.23, 3.10, 3.77, 2.97; CPU 10 at 2 %, 3 %, 1 %, 2 %; CPU 11
0 %). Wall times 33.5, 33.3, 32.5, 40.1 s (user 33.2, 33.2, 32.5, 35.3 s: in round 3 about 5 s of the
wall time were not CPU time of the process; its ratios lie inside the ranges of the other rounds).

ns per element (minimum over the 4 × 20 runs; each includes the loop, the loads of the operands and
the stores of the results). "Plain" is one `+` / `*` of the high parts, stored once. The P-core clock
moved between rounds (the baseline minima of one row differ by up to 25 %), so the ratio is
candidate / baseline of the same round: median over the four rounds, range in brackets.

| row | baseline | candidate | candidate / baseline (range over rounds) |
|---|---|---|---|
| `add` against plain `+` | 3.90 | 8.82 | 2.26 (2.25–2.29) |
| `mulF` against plain `*` | 3.91 | 7.17 | 1.81 (1.76–1.84) |
| `mul` against plain `*` | 4.15 | 8.29 | 2.01 (1.99–2.13) |
| `add`, hand-inlined copy against library | 8.51 | 8.25 | 1.00 (0.97–1.00) |
| `mulF`, hand-inlined copy against library | 6.80 | 6.65 | 1.00 (0.98–1.00) |
| `mul`, hand-inlined copy against library | 7.27 | 7.58 | 1.00 (0.99–1.04) |
| `add` chain (latency): `acc + x` against `acc.add x` | 2.25 | 11.84 | 5.22 (5.20–5.27) |
| `mulF` chain: `acc * c` against `acc.mulF c` | 2.29 | 8.58 | 3.88 (3.75–3.91) |
| `mul` chain: `acc * c` against `acc.mul c` | 2.21 | 12.11 | 5.27 (5.23–5.47) |
| chains, hand-inlined copy against library (`add` / `mulF` / `mul`) | 11.66 / 10.79 / 14.42 | 11.58 / 10.74 / 14.55 | 1.00 / 1.01 / 1.01 (0.99–1.06 / 0.99–1.08 / 1.00–1.01) |

Reading: against one plain operation (which already costs about 4 ns for the loads, the loop and the
store), `add` costs about 5.5 ns more (20 float operations, no `fma`), `mulF` 3.4 ns (one
multiplication, two `vfmadd`, Fast2Sum) and `mul` 4.4 ns (two multiplications, three `vfmadd`, two
additions, Fast2Sum), that is 2.3, 1.8 and 2.0 times the plain operation in a throughput loop
(difference of the same round, median over the rounds). The `fma` is an inline `vfmadd` and costs
no more than an `a*b+c`, so `mulF` and `mul` are now cheaper than `add`, which has more operations.
In a dependent chain the same operations cost 11.8, 8.6 and 12.1 ns per element, the latency of 20 or more dependent floating point operations. The generic `@[inline]`
operations match the hand-inlined copies (ratios 0.97 to 1.08, noise): no inlining fix was needed in
this phase. For comparison, with the `fma` as a call into `libNumLeanNative` (about 1 ns each) the
throughput ratios were 2.41 (`add`), 2.59 (`mulF`), 3.29 (`mul`) and the chains 5.13, 4.10, 5.93.

C check (`python3 -I Benchmarks/doubleDoubleLoopCheck.py` on
`.lake/build/ir/Benchmarks/DoubleDoubleBenchmark.c`, exit code 1 if a loop body is not clean).
All ten specialised element loops (`map2to1`, `map3to2`, `map4to2`, `chain1`, `chain2` at `Float`)
compile to a single C loop (`goto _start`) whose body contains only `lean_float_array_get`/`set`
(in place), `lean_float_*` operations, `fma` calls (C `fma`, compiled to `vfmadd`; 2 per element in
`mulF`, 3 in `mul`, 0 in `add`) and the `Nat` increment of the index: no `lean_alloc_ctor`, `lean_box_float`,
`lean_unbox_float`, `lean_apply_*`, closure or `lean_inc` per element. `lean_alloc_ctor` (and, for
the chains, two `lean_box_float`) occur only in the exit branch, once per call, for the final pair.
Lean's compiler shares the specialisation of the library and of the hand-inlined copy (one
`runAll___lam__N` and one `spec__K` serve both sides of each such row), so those two sides are the
same machine code, and their ratios measure only the noise of the harness (0.97–1.08).

Machine-code check (`python3 -I Benchmarks/fmaCodeCheck.py`, which disassembles the object Lake built
from that C file): the specialised loops with `fma` calls in C (`mulF`: 2, `mul`: 3) contain the same
number of `vfmadd` instructions and no call to `fma`; the loops without (`add`, the plain baselines)
contain no fused instruction. The check passes for this benchmark and for `fmaBenchmark`.

## Phase 2 record: error constants [done]

`u = unitRoundoff F = 2^(-p)`. "Observed" is the largest `|z - exact| / (u² |exact|)` over the rows of
`Tests/DoubleDouble.lean` at binary64 (`Float`; `Float32` in brackets), including the adversarial rows.

| operation | algorithm | proved bound, hypotheses | JMP 2017 / Muller–Rideau 2022 | gap | observed |
|---|---|---|---|---|---|
| `add` | AccurateDWPlusDW (JMP Alg. 6) | `5u²/(1-4u)`; `3 ≤ p`, both operands `IsNormalized`, `2(\|x.hi\| + \|y.hi\|) ≤ maxFinite F`; no underflow hypothesis | `3u²/(1-4u)`, `p ≥ 3` | about `2u²` above; JMP's bound is asymptotically optimal | 2.9999999999999988 (`jmpWorst`, JMP's example; 2.9999993); random families ≤ 1.23 (1.48) |
| `mulF` | DWTimesFP3 (Alg. 9) | `2u²/(1-u)²`; `2 ≤ p`, `x` normalized, `y` finite, `2\|x.hi y\| ≤ maxFinite F`, `x.hi y = 0 ∨ productBound F ≤ \|x.hi y\|` | `2u²` (JMP Alg. 9 as cited by xprec/twofloat) | only the `(1-u)⁻²` factor | 1.606 (1.615) |
| `mul` | DWTimesDW3 (Alg. 12) | `6u²/(1-4u)`; `3 ≤ p`, both normalized, `2\|x.hi y.hi\| ≤ maxFinite F`, `x.hi y.hi = 0 ∨ productBound F ≤ \|x.hi y.hi\|` | JMP: `5u²`; Muller–Rideau 2022 improve it (xprec's documentation cites `4u²`) | about `1u²` above JMP, about `2u²` above M–R | 3.073 (3.080), `x = y` rows |

Sources. From a primary source: Muller's NAC 2024 slides give the `add` bound `3u²/(1-4u)` and the
Muller–Rideau correction for DWTimesDW (Alg. 11: `6u² → 5u²/(1+u)²`); JMP's `add` example reaching
`2.99999999999999877 u²` is reproduced by the tests (`jmpWorst`). The Alg. 9 (`2u²`) and Alg. 12
(`5u²`, `4u²`) numbers come from library documentation (xprec, twofloat) and were **not** checked
against the papers. The observed maxima are below every bound, as they must be.

Why the gaps. These proofs bound each rounding by the standard model, plus Sterbenz and exact-lattice
arguments for the cancellation cases (`Mathlib/Rounding/DoubleWord.lean`); JMP use a finer ulp-level
analysis that uses the partial cancellation of the roundings. Tightening the constants is future work;
every use in LeanSpecialFunctions only needs `O(u²)`.

Hypothesis conventions (rule 3):

- `DoubleDouble.IsNormalized` is JMP's double-word number (`hi` a nearest float of `hi + lo`, ties
  any way), with finiteness of both parts included; it implies `|lo| ≤ u |hi|`.
- `3 ≤ precision F` for `add` and `mul` (`Float`: 53 and `Float32`: 24 are checked by `decide +kernel`);
  `mulF` needs only `2 ≤ precision F`.
- No-overflow margins: `2 (|x.hi| + |y.hi|) ≤ maxFinite F` (`add`), `2 |x.hi y.hi| ≤ maxFinite F`
  (`mul`), `2 |x.hi y| ≤ maxFinite F` (`mulF`).
- No underflow for the products: `productBound F = η/u³ = 2^(emin + 3p - 1)` (`underflowBound_eq_productBound`;
  `exactProductBound F ≤ productBound F`), or a zero product. `add` needs no underflow hypothesis.

Names (final, Phase 2). Namespace `NumLean.DoubleDouble` (the type is `NumLean.DoubleDouble`), files under `NumLean/`.

| Concept | Name | File |
|---|---|---|
| the type | `DoubleDouble F` (`hi lo : F`), `ofF`, `DoubleDouble.toReal` (protected), `IsNormalized`, `toReal_ofF`, `isNormalized_ofF`, `IsNormalized.abs_lo_le`, `IsNormalized.abs_lo_le_two_zpow` | `Data/Scalars/DoubleDouble/Basic.lean` |
| renormalization | `normalize` (Fast2Sum), `normalize_spec` (`\|lo\| ≤ \|hi\|`), `normalize_spec_of_exponent_le` | `Data/Scalars/DoubleDouble/Basic.lean` |
| addition | `add`, `add_spec`, `add_spec_of_isBinaryFloat`, `add_spec_of_not_isBinaryFloat` | `Data/Scalars/DoubleDouble/Add.lean` |
| products | `mulF`, `mulF_spec`, `mul`, `mul_spec`, `productBound`, `underflowBound_eq_productBound`, `exactProductBound_le_productBound` | `Data/Scalars/DoubleDouble/Mul.lean` |
| pure-ℝ analysis of `add` | `accurateDWPlusDW_bound_c`, `_bound_v`, `_bound_tl_vl`, `_bound_w`, `_bound_exact`, `_lattice`, `_exact_of_lattice`, `IsBinaryFloat.abs_add_abs_le_of_not_isBinaryFloat_add` | `Mathlib/Rounding/DoubleWord.lean` |
| new grid lemmas | `IsNearestFloat.abs_le_two_zpow_of_abs_lt`, `IsNearestFloat.isBinaryFloat_sub_of_exponent_le` | `Mathlib/Rounding/ErrorFreeGrid.lean` |
| Fast2Sum, exponent condition | `IEEEBinary.fastTwoSum_spec_of_exponent_le` | `Data/Scalars/IEEE/ErrorFree.lean` |
| fused multiply-add finite | `IEEEBinary.isFinite_fma_of_abs_le`, `isFinite_zero` | `Data/Scalars/IEEE/Exact.lean`, `Binary.lean` |
| tests, bench | `Tests/DoubleDouble.lean`, `Tests/ExactnessAxioms.lean` (Phase 2 section), `Benchmarks/DoubleDoubleBenchmark.lean` | |

Decisions:

- `fastTwoSum_spec_of_exponent_le` and the grid lemmas above were added (`add` needs Fast2Sum when
  `vh`'s partner can exceed it in size); `fastTwoSum_spec` was kept, now derived from the new theorem.
- No `ROps`, law-class or notation instances for `DoubleDouble F` (rule 6). All operations are
  `@[inline]`; the benchmark shows they match hand-inlined code ("Phase 2 record: benchmarks").
- Double-double plus float is `add x (ofF y)`; `DWPlusFP` was not added.
- `div` was not added. It is optional in the phase text; LeanSpecialFunctions step 3 does not need it
  (exp/log reconstruction uses `add` and `mul`; log range reduction uses tabulated reciprocals); there
  are no nearest-float statements for division yet, and its proof would be another case analysis the
  size of `add`'s.

## Phase 2: Double-double [done]

Done (gate: Phase 2 steps s1–s8; `lake build NumLeanAll Tests` passes with no new warnings). Names and
files, error constants and hypotheses: "Phase 2 record: error constants"; benches: "Phase 2 record:
benchmarks".

- [x] `DoubleDouble F` (rule 6): `ofF`, `toReal`, normalization (Fast2Sum), `add` (accurate variant,
  not the sloppy one), `mul` by `F` and by `DoubleDouble F` via TwoProduct/FMA. `div` was not done
  (reason in the record). Each has a proved relative error bound in units of `u²`; the constants and
  the gap to Joldes–Muller–Popescu are recorded.
- [x] The hypotheses (no overflow, no underflow) stated as in rule 3.
- [x] Tests: random and adversarial inputs checked against exact rational arithmetic
  (`Tests/DoubleDouble.lean`); `#guard_axioms` for the main bounds (`Tests/ExactnessAxioms.lean`).
- [x] Bench: ns/op of `add`/`mul`/`mulF` for `DoubleDouble Float`.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`; tests
and guards pass; error constants and benches recorded here: confirmed.

## For LeanSpecialFunctions step 3

A record for the reader of the LeanSpecialFunctions plan (faithful `exp`/`log` for `Float`/`Float32`
from a table and a polynomial). It plans and implements nothing. Names are in "Names (final,
Phase 1)" and "Names (final, Phase 2)"; the README section "Exactness toolkit" says how to use them.

**Available.**
- `IEEEBinary.fma` (`Float.exactFma`, `Float32.exactFma`): one rounding, an inline `vfmadd`
  that costs the same as `a*b+c` (ratio 0.99 in a throughput loop, 0.96 in a dependent chain;
  "Phase 1 record: benchmarks"). This needs `-mfma -ffp-contract=off` in every package that compiles
  the calling code (`NumLean/Interfaces/README.md`, 'Using NumLean from another Lake project');
  without `-mfma` it is a call to libm `fma`, correct but slower.
- `sterbenz`, `fastTwoSum`, `twoSum`, `twoProd` with their `_spec` theorems (`IEEE/Exact.lean`,
  `IEEE/ErrorFree.lean`); at `Float` `fastTwoSum`, `twoSum` and `twoProd` cost about 3.8, 3.5 and 3.7 ns per
  element more than one plain `+` / `*` (inline `vfmadd`).
- Exact scaling `scaleB x k = x * twoPow F k` (`toReal_scaleB`, `Exact.lean`).
- `roundToIntMagic`: nearest integer for `|x| ≤ 2^(p-2)`, ties to even; it is not `ROps.round`
  ("Phase 1 record: magic-number rounding to an integer").
- The bits bridge `toReal_float_ofBits : toReal (Float.ofBits b) = ofBits64 b` (and the `Float32`
  one), which closes step 2's trust gap for coefficients given by their bits (`IEEE/OfBits.lean`).
- `DoubleDouble` `add`, `mulF`, `mul` with proved bounds, at about 8.8, 7.2 and 8.3 ns per element
  in throughput (2.3, 1.8 and 2.0 times a plain operation; inline `vfmadd`) ("Phase 2 record: benchmarks").
- A worked reduction `x - k·L` with TwoProduct, exact and checked at `Float`: `Tests/CodyWaite.lean`
  (shown in the README section).

**Constants and their gap to JMP** ("Phase 2 record: error constants"). `add`: `5u²/(1-4u)` against
JMP's `3u²/(1-4u)`; `mulF`: `2u²/(1-u)²` against `2u²`; `mul`: `6u²/(1-4u)` against JMP's `5u²`
(Muller–Rideau 2022 improve it). The reference numbers for Alg. 9 and 12 come from library
documentation, not from the papers. The proved bounds are `O(u²)`, about `2⁻¹⁰⁴` relative at
binary64, far below the `2⁻⁶⁰`–`2⁻⁶⁶` that step 3 needs, so the gaps do not matter for it.

**`div` is not provided.** Log range reduction uses tabulated reciprocals, so step 3 does not need
it, and division has no nearest-float statement (only the standard-model `IEEEBinary.div_error_le`),
so a double-double division would be another case analysis the size of `add`'s ("Phase 2 record:
error constants", Decisions).

**Still missing** (each checked against the code):
- A fast run-time `2^k` for an integer `k` (the reconstruction step). `twoPow F k` exists, with
  `toReal_scaleB`, but it goes through the model's `pack` (`IEEE/Binary.lean`) and is meant as a
  constant. The classical `Float.ofBits` of `(k + 1023) <<< 52`, and its `toReal`, are not stated:
  `toReal_float_ofBits` would give it, but there is no lemma for this bit pattern.
- Extracting the integer `k` from the float returned by `roundToIntMagic`. Present:
  `ROps.floorInt` with `IEEEBinary.floorInt_exact` (`floorInt x = ⌊toReal x⌋` for finite `x`) and
  `IEEEBinary.cellIndex_exact` (a table index is `max 0 (min ⌊toReal x⌋ n)`), also `toNat_toUInt64_eq_floor`
  (`IEEE/Floor.lean`). Missing: the composition for `roundToIntMagic x` (its `toReal` is the integer
  `n`, so `floorInt` gives `n`; no theorem says so).
- Nearest-float statements for `/` and `sqrt`: only the standard-model bounds `div_error_le`,
  `sqrt_error_le` exist; no `isNearestFloat` statement for either.
- Exactness of the widening `Float32 → Float`: there is no lemma (the `Float32` conversions in
  `Float32/Rounding.lean` are from naturals).
- The `ElementaryFnAccuracy` instance for `exp` and `log` itself is step 3's goal. The special
  values (NaN, `±∞`, signed zeros, overflow of `exp`) are outside the toolkit; its lemmas assume
  finite operands and no overflow.

## Phase 3: Documentation [done]

Done (gate: Phase 3 steps s1–s5; `lake build NumLeanAll Tests` passes with no new warnings; docs
reviewed by the gate).

- [x] README: `NumLean/Interfaces/README.md` has "Exactness toolkit: error-free transformations and
  double-double" (where things live, hypotheses, how a kernel uses them) and the worked Cody–Waite
  example, compiled as `Tests/CodyWaite.lean`.
- [x] Docstrings: the rule-3 conventions in the layer docstring of `IEEE/Binary.lean`; the test
  docstrings (`ExactnessAxioms`, `DoubleDouble`) and `DoubleDouble/Mul.lean` agree with the
  recorded constants.
- [x] "For LeanSpecialFunctions step 3" above: what is available, the Phase 2 constants and the gap
  to JMP, `div` not provided, and the verified list of what is missing.
- [x] Tidying: `two_le_precision` moved next to `one_le_precision`; the stray blank line before
  `fastTwoSum_spec` removed.

Settled by the phase: `two_le_precision` is now `NumLean.IEEEBinary.two_le_precision (F)` in
`IEEE/ErrorFree.lean`, next to `one_le_precision` (no copy in `NumLean.DoubleDouble`; its one caller is
`mulF_spec`). `Tests/CodyWaite.lean` (imported in `Tests.lean`) is generic in `[ROps F] [IEEEBinary F]`:
`@[inline] reduce` (`twoProd`, then `x - p` and `-e`) and `reduce_spec`, with hypotheses on `toReal` and
`IsFinite`, results named `let r`, `let ρ`, `r + ρ = x - k·L` exactly; the `Float` instance checks it
with `#guard`s in ℚ on 11095 rows with `|k| ≥ 2`. The README shows the same code, proof elided. The
rule-3 hypothesis conventions are in the layer docstring of `IEEE/Binary.lean`.

The original task list follows.

- `NumLean/Interfaces/README.md`: where FMA and the exactness lemmas live, how a kernel uses them
  (a short worked example: Cody–Waite style `x - k·ln2` with TwoProduct, shown as a test, not
  as a library function).
- Module docstrings of the new files; the hypotheses conventions of rule 3 in the layer's
  docstring.
- A short "For LeanSpecialFunctions step 3" section here: what is now available, what is still
  missing (if anything) for faithful `exp`/`log`. Include the Phase 2 constants and their gap to
  JMP ("Phase 2 record: error constants"), and that `div` is not provided.
- Tidying left by the Phase 2 gate (cosmetic): move `two_le_precision` (now in
  `DoubleDouble/Mul.lean`) to `NumLean.IEEEBinary` next to `one_le_precision`, since it is a fact about
  the format (rule 1); remove the stray double blank line before `fastTwoSum_spec` in
  `Data/Scalars/IEEE/ErrorFree.lean`.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; docs reviewed by
the gate.

## Review round 1 (PR #9): direct `fma` extern and `-mfma -ffp-contract=off`

Owner review of PR #9 (2026-10-23).

- **Wrapper removed.** `c/float_fma.c` (`numlean_float_fma`/`numlean_float32_fma`) is deleted;
  `NumLean.Native.fma`/`fmaf` are `@[extern "fma"]`/`@[extern "fmaf"]`, as core binds `sqrt`. The
  wrapper made the compiled FMA 1.22× slower than `a*b+c` in the Phase 1 benchmark, because every
  call went through `libNumLeanNative` and then libm. `FmaNative.lean` stays precompiled (it imports
  only `Init`), since the interpreter needs the compiled boxed wrapper of the extern for `#guard`.
  The logical bodies, `implemented_by`, the trusted-code statement and the run-time tests are unchanged.
- **Flags.** `lakefile.lean` sets package-level `moreLeancArgs := #["-mfma", "-ffp-contract=off"]`,
  which reaches every target that compiles Lean code. With `-mfma` clang compiles `fma` to an inline
  `vfmadd` (otherwise a libm call). `-ffp-contract=off` must come with it, so that clang never fuses
  an `a * b + c` of Lean code, which would change the rounding the proofs assume.
- **Downstream rule.** Specialised code is compiled in the calling package, so every downstream
  package must set the same flags; documented in `NumLean/Interfaces/README.md` (section 'Using
  NumLean from another Lake project'; Exactness toolkit, Fused multiply-add and rule 5). The top-level
  `README.md` is outside this program's files; the owner may add a pointer to that section.
- **Check.** `Benchmarks/fmaCodeCheck.py` verifies `vfmadd` and no call to `fma`/`fmaf` in the
  specialised loops of the benchmark objects.
- **Re-measured numbers (r5).** Rebuilt with the flags; `python3 -I Benchmarks/fmaCodeCheck.py`
  (exit 0: 55 loop functions of `FmaBenchmark` and 11 of `DoubleDoubleBenchmark`, `vfmadd` in every
  loop whose C calls `fma`, no call to `fma`/`fmaf`, no fused instruction in the other loops) and
  `python3 -I Benchmarks/doubleDoubleLoopCheck.py` (exit 0: clean loop bodies, `fma` calls 2 in
  `mulF`, 3 in `mul`, 0 in `add`) passed before the runs. `Benchmarks/fmaBenchmark.sh OUT 4 1000000
  20 11` and `Benchmarks/doubleDoubleBenchmark.sh OUT 4 1000000 20 11`, pinned to CPU 11, 4 rounds with
  alternating `order`. `fmaBenchmark`: round 0 ungated (gate limit reached with load 3.97, CPUs 10 and
  11 at 13 %), rounds 1–3 gated (load 3.41, 2.36, 2.22), wall 10.96, 11.03, 9.43, 9.80 s.
  `doubleDoubleBenchmark`: all rounds gated (load 3.23, 3.10, 3.77, 2.97), wall 33.5, 33.3, 32.5,
  40.1 s (user 35.3 s in the last round). Result: the compiled `fma` costs the same as `a*b+c`
  (map ratio 0.99, range 0.99–1.03; chain 0.96, range 0.93–0.98), against 1.22 and 1.30 with the
  wrapper; `twoProd` is 1.75 times a plain `*` (was 2.03), 3.7 ns more per element (was 4.9);
  `DoubleDouble.add`/`mulF`/`mul` are 2.26, 1.81 and 2.01 times a plain operation (were 2.41, 2.59,
  3.29) and 8.8, 7.2 and 8.3 ns per element (were 7.7, 8.6, 10.4 with the wrapper; the absolute
  numbers move with the clock of the P-core, the ratios are the reading); the dependent chains 5.22, 3.88, 5.27 times (were 5.13, 4.10, 5.93).
  The ratios of one round vary between rounds by 0.01–0.05 (the chains of `DoubleDouble.mul` by 0.24);
  the tables carry the ranges. The tables and readings of "Phase 1 record: benchmarks", "Phase 2
  record: benchmarks" and "For LeanSpecialFunctions step 3" are updated.
