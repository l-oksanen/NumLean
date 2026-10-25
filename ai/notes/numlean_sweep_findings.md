# Cleanup C4: NumLean-wide sweep findings (2026-10-24, master `fe103be`)

Five read-only reviewers, one per slice, against the owner principles (laws in ops classes, readable
statements, no duplicates, right file, missing vocabulary, naming, Lean style). IDs: `S` Scalars,
`T` Tensor/ArrayType/Buffer/ByteRepr, `I` Interfaces, `V` Vector/HTuple/FinHTuple/Prod/Misc, `M`
Mathlib/Rounding/Meta/Tactic. Line numbers are as of `fe103be`.

**This file is the inventory; `numlean_sweep_plan.md` is the brief.** Owner decisions there override
the "Fix:" text and the questions at the end of each slice below (several findings are rejected or
changed there). Reviewers did not build anything; verify every claim before acting on it.


---

# C4 sweep — slice S: `NumLean/Data/Scalars/` (2026-10-24, master @ fe103be)

Read: all 73 files (~8.9k lines). Proofs skimmed, statements/defs/instances read in full.
Already-known items (Complex64/32 `Algebra.lean` parallel copies, generic IEEEBinary instance
builder, `IsNaN`, N20 `RawComplex64`, editor backups incl. `Complex32/#Algebra.lean#`) are not repeated.

## 1. Laws in the ops classes

- **S1** `IEEE/Binary.lean:155-171` (+ `Float64/Floor.lean:67-80`, `Float32/Floor.lean:56-68`) — `IEEEBinary`
  carries `two63`, `unpack_two63` and `cellIndex_def`, i.e. the full body of `ROps.cellIndex` (a
  LinearInterp helper) copied into the IEEE class, and the same body is then written out again as
  `NumLean.Float.cellIndex` and `NumLean.Float32.cellIndex`. Fix: one generic
  `IEEEBinary.cellIndex (x : F) (n : ℕ)` defined from `two63`/`floorInt`; per-type `ROps.cellIndex :=
  IEEEBinary.cellIndex`, drop the field `cellIndex_def` (becomes `rfl`) and the two per-type defs.
  **Cross-slice**: whether `cellIndex` belongs in `ROps` at all (Interfaces/Rounding/ROps.lean,
  `Rounding/LinearInterp.lean`) is for the Interfaces slice. ~40 lines.
- **S2** `Complex64/Algebra.lean:225`, `Complex32/Algebra.lean:225`, `Real/Algebra.lean:41` — every
  complex `RCOps R K` instance restates `machinePrec` (`2.22e-16`, `1.19e-7`, `0`) that is already the
  `machinePrec` of `ROps R`. The constant is a property of the real scalar; two sources can drift.
  Fix: derive it (default field `machinePrec := ROps.machinePrec (R := R)` or drop it from `RCOps K`).
  **Cross-slice** (field lives in `Interfaces/Algebra/RCLike/Basic.lean`). 3 instances.
- **S3** `Real/Algebra.lean:27-28`, `Real/ComplexModel.lean:34-57` — the order on `ℂ` is defined with Bool
  equality `z.im == w.im` (copied from the float instances, where `==` is intentional for signed zeros/NaN).
  On `ℂ` it is just noise: `LawfulRCOps` then needs four `beq_iff_eq` rewrites and the `change … = true`
  statement at line 40. Fix: `le z w := z.re ≤ w.re ∧ z.im = w.im` (decidable classically; instance is
  noncomputable anyway); the `le_*` proofs shrink to Mathlib's `Complex.le_def`-style one-liners. ~25 lines.

## 3. Duplicates

- **S4** `Complex32/RealAction.lean` vs `Complex64/RealAction.lean` (91 + 112 lines) — the real action
  (`SMul`/`Axpy`/`Inner` of the real scalar on `Buffer K` tensors) is written twice, with diverging
  names (`realScal32`/`realAxpy32`/`realDot32` vs `realScal`/`realAxpy`/`realDot`, instances
  `instSMulFloat32Complex32Tensor` vs `instSMulFloatComplex64`), diverging logical bodies (one
  accumulator vs four lanes) and diverging run-time strategy (hand-written `unsafe` tail-recursive
  `realDot32Loop` vs native kernel). Not covered by the known `Algebra.lean` item. Fix: one generic
  definition over `[RCOps R K] [ComplexPairOps R K]` with `Buffer K` storage (logical body = the
  `mapInPlace`/`zipWithInPlace`/fold version), and Complex64 attaches its native kernels via
  `implemented_by` on a specialization; names `Tensor.realScal`/`realAxpy`/`realInner` once. Also
  drop `size_data_complex32`/`size_data_complex64` (both are literally `x.size_data`). ~120 lines.
- **S5** `Float64/Floor.lean` vs `Float32/Floor.lean`, `Float64/Fma.lean` vs `Float32/Fma.lean` — `exactFloor`,
  `exactCeil`, `exactRound`, `floorInt`, `cellIndex`, `exactFma` are character-for-character copies
  differing only in `.binary64`/`.binary32` and the `implemented_by` target. Fix: a generic
  `IEEEBinary.ofUnpacked₁/₃ (f : Format → UnpackedFloat → …)` helper (or one macro), so each
  per-type def is one line `@[implemented_by C-fn] def exactFloor := ofUnpacked₁ floorToIntegral`;
  `floorInt` is generic already via `IEEEBinary.unpack`. Distinct from the known "instance builder"
  item (these are the defs the instance points to). ~110 lines → ~30.
- **S6** `Float64/Algebra.lean` vs `Float32/Algebra.lean` (143 + 144 lines) — `NatCast`/`IntCast`/`NNRatCast`/
  `RatCast`/`Inv`/`NatPow`/`Pow Int`/`SMul`×3/`AddGroupOps`/`GroupOps`/`FieldOps`/`Star`/`RNorm`/
  `RCOps`/`ROps`/`Axpy` instances are identical modulo type name and 4 constants (`machinePrec`, `π`,
  `minSubnormal` bits, `ofRat` format). Same pattern as the known Complex item but for the real
  types. Fix: generate both from one template (macro or a `ROps.ofCoreFloat`-style builder taking
  the constants), keep only the 4 constants per type. Ask together with the known Complex
  item. ~140 lines.
- **S7** `Float64/Rounding.lean` vs `Float32/Rounding.lean` (270 + 210 lines), outside the `IEEEBinary`
  instance block — `unitRoundoff_eq_two_zpow`, `underflowBound_eq_two_zpow`, `pow10`, `ofNat_small`,
  `ofScientific_error_le`, `unpack_pi`/`isFinite_pi`/`pi_error_le` are parallel copies; `pow10` alone
  is 23 + 11 copy-pasted 5-line cases differing only in `(M, E)`. Fix: (a) one generic
  `IEEEBinary.ofScientific_error_le_of_table` taking the table bound, fast-path thresholds and the
  `pow10` fact; (b) prove `pow10` with one combinator,
  `interval_cases e <;> exact (toReal_of_unpack_eq_finite rfl).imp_right (·.trans (by norm_num))`
  (let `rfl` fix `M`, `E`). ~180 lines.
- **S8** `IEEE/Ops.lean:217-384` — the whole `sub` block (`sub_spec`, `isFinite_sub_of_isFinite`,
  `sub_isCanonical`, `isFinite_of_isFinite_sub`, `toReal_sub_error_le`, `isNearestFloat_toReal_sub`,
  `toReal_sub_finite_of_abs_lt`) duplicates the `add` block line by line. Core's `UnpackedFloat.sub`
  matches `add x y.neg` case by case (checked against `Init/Data/Float/Model/Unpacked/Operations/Sub.lean`).
  Fix: prove `sub_eq_add_neg : sub spec x y = add spec x y.neg` once, derive the seven `sub`
  lemmas from the `add` ones + `neg_isCanonical`/`toReal_neg`. Also inside `add`: the `hM`
  alignment block is written twice (`add_spec` 224-230 and `toReal_add_finite_of_abs_lt` 292-297),
  name it `toReal_aligned_add`. ~80 lines.
- **S9** `IEEE/OfScientific.lean:61-149` — `mul_finite_err`/`div_finite_err` (+ `mul_finite_isCanonical`,
  `toReal_mul_finite_error_le`, div analogues) repeat the finite case of `Ops.mul_spec`/`div_spec`
  (same `hs`, `hh`, `hv`, `habs` steps). Fix: make the `…_finite` lemmas the primary ones (in
  `Ops.lean`, hypothesis `he`) and have `mul_spec`/`div_spec` derive `he` from canonicity and call
  them. Also `isFinite_round`, `unpack_pack_finite_of_lt` are generic and belong in `Ops`/`Pack`. ~60 lines.
- **S10** `Float64/Bits.lean`, `Float32/Bits.lean`, `IEEE/Bits.lean` — `Float.toBits_injective` /
  `Float32.toBits_injective` are Batteries' `Float.toBits_inj`/`Float32.toBits_inj` (iff form; injective
  is `fun _ _ => toBits_inj.mp`); `Float.Model.ofBits_toBits` is used only by
  `Tests/BatteriesCompat.lean`. `IEEE/Bits.lean` is one lemma (`toNat_one_append`) plus a history
  docstring ("is now Batteries'", "The only lemma left here"). Fix: move `toNat_one_append` into
  `IEEE/Pack.lean` (its user), state `toBits_injective` as a one-liner from Batteries next to `ofBits`
  use, delete the three files. 3 files, ~100 lines.
- **S11** `Float64/Algebra.lean:140`, `Float32/Algebra.lean:141`, `Complex64/Algebra.lean:239`,
  `Complex32/Algebra.lean:241`, `Real/Algebra.lean:56-66` — six hand-written `Axpy K K` instances
  `a * x + y` and two `LawfulAxpy` proofs by `simp`, while `Interfaces/Algebra/Axpy.lean` provides
  `Axpy.ofSMulAdd` + `Axpy.lawfulAxpy_ofSMulAdd` for exactly this. Fix: `instance : Axpy ℝ ℝ :=
  Axpy.ofSMulAdd ℝ ℝ` etc. 8 instances.
- **S12** `Float64/Algebra.lean:18-19`, `Float32/Algebra.lean` (`ratToFloat`, `ratToFloat32`) — pure aliases of
  `Float.ofRat`/`Float32.ofRat`, used only by the `NNRatCast`/`RatCast` instances in the same file. Fix:
  delete, use `Float.ofRat`. 2 defs.
- **S13** `UInt8/Basic.lean:12-13` — `instance : OfNat UInt8 n := ⟨UInt8.ofNat n⟩` duplicates core's
  `UInt8.instOfNat` (`Init/Data/UInt/BasicAux.lean:69`, same body); `NatCast UInt8` should be checked
  against Mathlib's `UInt8` ring instance (possible non-defeq diamond once `Mathlib.Data.UInt` is
  imported). Fix: delete the `OfNat`; take `NatCast` from Mathlib/core. 2 instances.
- **S14** `DoubleDouble/Basic.lean:79-104` — `normalize_spec` and `normalize_spec_of_exponent_le` share
  their whole proof body. Fix: derive `normalize_spec` from `normalize_spec_of_exponent_le` the way
  `fastTwoSum_spec` is derived from `fastTwoSum_spec_of_exponent_le` (`ErrorFree.lean:120-136`). ~12 lines.

## 4. Right file / layout

- **S15** stale docstrings that contradict the library: `Complex32/RealAction.lean:18` and
  `Complex64/RealAction.lean:17` ("NumLean states no laws about floating-point arithmetic (design
  rule 9)"), `Complex64/Basic.lean:16` and `Complex32/Basic.lean:19` ("NumLean proves nothing about
  `Complex64`") — `Complex*/Rounding.lean` and `Complex*/TensorRounding.lean` now prove
  `LawfulRoundingRCOps`/`LawfulRoundingComplexTensorRingOps`. Also history words:
  `Real/ComplexModel.lean:9` ("hierarchy cleanup A7"), `IEEE/OfBits.lean:24-26` (LeanSpecialFunctions
  plans), `Float64/Bits.lean:15-17`. Fix: rewrite to the current state. 7 docstrings.
- **S16** `example`s in library code (19 in 7 files): `Integers.lean:26-32` (4), `UInt8/Algebra.lean:9`
  (the file's only content — delete the file), `Real/RealModel.lean:30-40` (4),
  `Complex32/RealAction.lean:85-89` (2), `Complex32/Algebra.lean:238`, `Complex64/TensorAlgebra.lean:69-79`
  (2 instance-selection checks), `FastLiterals.lean:62-96` (4 diamond checks). Fix: move to
  `Tests/` (the diamond/instance checks are good tests, keep them there). Small.
- **S17** `Complex64/Algebra.lean:14-17`, `Complex32/Algebra.lean` — `signBit` and `copySign` are real-float
  utilities (`Float → Bool`, C `copysign`) defined in the `Complex64`/`Complex32` namespaces. Fix: move to
  `NumLean.Float.signBit`/`copySign` (and Float32) next to the other real-float defs, or into `ROps`
  if generic code needs them. 4 defs.
- **S18** `Complex64/Impl/TensorAlgebra.lean:25-34` — `pushIndex`/`pushStrides` (serialize an `HTuple`
  shape/offset/stride into a flat `Array Nat` descriptor) are generic `Layout` helpers living in
  `namespace Complex64`; any future native kernel (Float64 BLAS, NumLeanOpenCL) needs the same. Fix:
  move to the `Layout`/`HTuple` module as `Layout.toDescriptor`-style API. Also the directory name
  `Impl/` is a layer word (principle 6): fold the file into `Complex64/TensorAlgebra.lean` or name it
  `Complex64/NativeTensorAlgebra.lean`. **Cross-slice**: `Data/ArrayType/Impl/` has the same pattern.
- **S19** `Real.lean:11`, `Real/ComplexModel.lean:24`, umbrella files — layout of the scalar folders is
  inconsistent: `HasDefaultFlatRepr ℝ` lives in the umbrella `Real.lean`, `HasDefaultFlatRepr ℂ` in
  `Real/ComplexModel.lean`, every other type in `X/HasFlatRepr.lean`; `UInt8/` has three files
  (Basic, example-only Algebra, HasFlatRepr) while UInt16…Int64 share `Integers.lean`; `Float32/Basic.lean`
  is empty (only re-exports `FastLiterals`); `Complex32.lean` imports `RealAction` but `Complex64.lean`
  does not; `Scalars.lean` omits `IEEE`, `DoubleDouble`, `*/Rounding`. Fix: `Real/HasFlatRepr.lean`
  for both `ℝ` and `ℂ`; merge `UInt8/` into `Integers.lean`; delete `Float32/Basic.lean`; make the
  umbrellas symmetric. Small, mechanical.
- **S20** `Real/Algebra.lean:20-24` — `RNorm.ofNorm` (generic opt-in `RNorm K ℝ` from Mathlib `Norm`) is a
  generic def in the ℝ instance file. Fix: move to `Interfaces/Algebra/RNorm.lean` next to `RNorm`.
- **S21** `IEEE/ErrorFree.lean:38-47` — `one_le_precision`, `two_le_precision`, `unitRoundoff_eq_zpow` are
  basic facts about `precision`/`unitRoundoff` defined in `Binary.lean:187-196`, but live in the
  Fast2Sum file; `roundToIntMagic_spec` (`:313`) re-derives `two_le_precision` inline. Likewise
  `IEEE/Exact.lean` has `abs_toReal_le_maxFinite` and `maxFinite_nonneg` under a "## Sterbenz" header.
  Fix: move them to `Binary.lean` § "The binary grid". ~6 lemmas.

## 5. Missing vocabulary

- **S22** `DoubleDouble/Add.lean:89-90,166-167`, `DoubleDouble/Mul.lean:139-140,381-382` — every main
  theorem re-proves `0 < unitRoundoff F` (exists as `IEEEBinary.unitRoundoff_pos`) and
  `unitRoundoff F ≤ 1/8` from `3 ≤ precision F` (resp. `≤ 1/4` from `2 ≤ p`). Fix: lemma
  `unitRoundoff_le_two_zpow_neg (h : k ≤ precision F) : unitRoundoff F ≤ 2 ^ (-k)` and use
  `unitRoundoff_pos`. 4 sites.
- **S23** `IEEE/ErrorFree.lean:409-417` — `toReal_roundToIntMagic_of_not_tie` concludes
  `= ((⌊toReal x + 1/2⌋ : ℤ) : ℝ)`, which is Mathlib's `round (toReal x)` (`round_eq`); and
  `roundToIntMagic_spec` spells "nearest integer" as `∀ m : ℤ, |n - x| ≤ |m - x|` (Mathlib:
  `round_le`). Fix: state the off-tie result as `toReal (roundToIntMagic x) = round (toReal x)`. 1–2
  statements.

## 6. Naming

- **S24** `Complex32/Algebra.lean:169-176` — `def npowRec`/`zpowRec : Complex32 → …` are declared in
  `namespace NumLean`, so `NumLean.npowRec` shadows Mathlib's root `npowRec`/`zpowRec` everywhere
  `NumLean` is open; Complex64 uses `npowRecComplex64` instead (inconsistent). Both carry a
  `-- todo: make log(n)`. Fix: drop both and use Mathlib's `npowBinRec` (already `O(log n)`, needs only
  `One`/`Mul`) and `zpowRec` with it, closing the TODOs. 4 defs, 2 TODOs. (Naming/TODO issue, not the
  known duplication.)
- **S25** `Float64/Basic.lean:10`, `Complex64/Basic.lean:11`, `Float64/RealModel.lean:11` — `abbrev
  Float64 := Float` is used exactly twice in the library (`Complex64.re/im`, `RealModelOps Float64
  (Buffer Float)` — mixed in one line); everything else, including the `Float64/` folder's own
  instances, says `Float`. Fix: see the owner question below; either way one spelling.
- **S26** `IEEE/Binary.lean:428-611` (+ field names of `LawfulRoundingROps`) — `zero_add_exact`,
  `neg_exact`, `abs_exact`, `max_exact`, `min_exact`, `floor_exact`, `ceil_exact`, `round_exact`,
  `sub_floor_exact`, `floorInt_exact`, `cellIndex_exact` state `toReal (op x) = op (toReal x)`; Mathlib
  naming derived from the defs is `toReal_neg`, `toReal_abs`, `toReal_max`, `toReal_floor`, …
  (`UnpackedFloat` in `Ops.lean:579` already uses `toReal_neg`). `isNaN_eq_false_of_isFinite`
  (`:422`) is a Bool `= false` statement (IsNaN known, skip if covered). Fix: rename with the class
  fields. **Cross-slice** (fields are in `Interfaces/Rounding/ROps.lean`). ~12 names.
- **S27** `IEEE/OfRat.lean:27` — `NumLean.ratToUnpackedFloat spec q` is a model function sitting outside
  `Float.Model.UnpackedFloat`, unlike its siblings `UnpackedFloat.ofNat`/`ofScientific`/`fma`/
  `floorToIntegral`. Fix: `Float.Model.UnpackedFloat.ofRat spec q`. Similarly
  `IEEE/OfBits.lean:157-234`: `ofBits64 : UInt64 → ℚ` reads like `Float.ofBits` but returns the exact
  value (rename `bitsValue64`/`bitsValue32`), and `NumLean.toReal_float_ofBits` →
  `NumLean.Float.toReal_ofBits`. 5 names.
- **S28** `DoubleDouble/Basic.lean:39,41-42` — `DoubleDouble.ofF` names the type variable `F`; and the
  protected `DoubleDouble.toReal` forces `NumLean.toReal x.hi` 11× in this file's statements while
  `Add.lean`/`Mul.lean` write plain `toReal x.hi`. Fix: `ofFloat` (or a `Coe F (DoubleDouble F)`), and
  `open … in`/a local notation so statements read `toReal x.hi` uniformly. Small.
- **S29** `Real/ComplexModel.lean:27,30` — `toComplex_complex (z : ℂ) : RCOps.toComplex (R := ℝ) z = z`
  and `ofComplex_complex … (R := ℝ) (K := ℂ)` carry the `(R := …) (K := …)` noise the owner bans; names
  are also uninformative. Fix: `RCOps.toComplex_eq_self`/`ofComplex_eq_self` with `R` inferable (or
  `@[simp]` on `ℂ` with `R` an outParam-driven variable). 2 lemmas.

## 7. Lean style

- **S30** `Complex32/RealAction.lean:44-57` — hand-written `unsafe` tail recursion `realDot32Loop` with a
  `USize` counter plus a separate `realDot32Impl`; the owner rule is `for` loops over hand-written
  tail recursion. Falls away with S4; if kept, a `for i in [0:n]` over `Buffer.uget` (measure first).
- **S31** `Complex64/TensorRounding.lean:23-33` — the instance re-lists all nine fields of the generic
  proof (`tensorSum_error_le := h.tensorSum_error_le`, …) by hand. If it is only needed to re-read the
  generic proof at the native instance, `{ h with }` (or a direct term with `(T := …)`) is one line and
  cannot silently miss a field added later. Small.

---

Summary:
1. Biggest themes: per-type copies that should be one generic construction (Float64/Float32 Floor/Fma/Algebra/Rounding, Complex32/64 RealAction, `sub` vs `add` in the model, OfScientific vs Ops `mul`/`div`, 6 hand-rolled `Axpy`); `cellIndex` threaded through the IEEE class; stale "no float laws" docstrings and library `example`s; Mathlib-style names (`*_exact` → `toReal_*`, `npowRec` shadowing Mathlib).
2. Estimated size: M (≈ 800–1000 lines removed/merged, mostly mechanical; S4/S5/S6/S7 are the bulk).
3. Owner decisions: (a) `Float` vs `Float64`: (i) drop `NumLean.Float64` and rename folder `Float64/` → `Float/`, (ii) keep folder name, drop the abbrev, (iii) use `Float64` everywhere in NumLean; (b) Float64/Float32 (and Complex) instance templates: (i) macro, (ii) builder structure taking the 4 constants, (iii) leave the copies; (c) does `cellIndex` stay in `ROps`/`IEEEBinary` at all, or move to LinearInterp as a generic function of `floorInt`?

---

# C4 sweep, slice T: `Data/Tensor/`, `Data/ArrayType/`, `Data/Buffer/`, `Data/ByteRepr/` (2026-10-24)

NumLean master @ `fe103be`, read-only. Paths are relative to `NumLean/Data/` unless they start with `NumLean/`.
Known leftovers from the brief (Rounding.lean:23 docstring, `sum_fromFin`/`card_index`, `loopUnderflow`,
Complex64/32 `Algebra.lean`, editor backups) are not repeated.

## 1. Laws in the ops classes

- **T1** `Tensor/Algebra/ToRn.lean:282-304`: `toRn_zero` and `toCn_apply_eq_toRn` take `[LawfulRoundingROps K]` only
  to get `toReal 0 = 0`. That law is exact and holds for floats, but it is stated twice:
  `LawfulRCOps.toReal_zero` (`NumLean/Interfaces/Algebra/RCLike/Basic.lean:215`) and
  `IsRoundingModel.toReal_zero` (`NumLean/Interfaces/Rounding/ROps.lean:160`). `MatrixRounding.lean:182,354`
  also reaches `toReal_one`/`toReal_zero` through `LawfulRoundingROps`. **Fix:** make `toReal 0 = 0` and
  `toReal 1 = 1` fields of the ops class (`ToReal`/`ROps`, default proof), then drop the rounding hypothesis from
  `toRn_zero` and `toCn_apply_eq_toRn`. Size: 2 classes, about 6 call sites. **cross-slice** (Interfaces).
- **T2** `Tensor/Algebra/Lawful.lean:309-341, 522-528`: generic scalar facts are proved privately inside the tensor
  file: `star_zero'`, `star_sum'`, `reK_sum` (`re` of a finset sum), and an inline `hmap` (`toReal` of a sum).
  The first is a missing scalar law (`star 0 = 0`). The others are `map_sum` for a bundled additive `re`/`toReal`.
  **Fix:** put `star_zero` in the `RCOps` lemma layer, and define `RCOps.reAddMonoidHom` and `toRealAddMonoidHom`
  (or lemmas `re_sum`/`toReal_sum`) in Interfaces. Size: about 40 lines out. **cross-slice.**

## 2. Readable statements

- **T3** `Tensor/Bucket.lean:15-40, 54-97, 142-212, 430-467`: `Bucketed.Certificate` and `LinearCertificate` are
  16-fold `∧`. They are read through `h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2` projection lemmas (`Certificate.keys_size` …
  `offset_span_iff`, 15 lemmas), which are then restated for `Bucketed` (`inverse_permutation`, `sortedness`,
  `stability`, `offset_span_iff`, `offsets_valid`). `(keys.get! (permutation.get! i).toNat).toNat` appears about 25
  times. **Fix:** turn both certificates into `structure`s with named fields, so the projection lemmas and the
  `Bucketed.*` restatements disappear. Name `keyAt`/`sourceAt` (they already exist as `let`s at :336-338) and use
  them in the field statements. Size: L in lines (about 630 → 350), S in effort.
- **T4** Flat components are written five ways: `ArrayType.get x.data k (x.lt_size_data k.2)` (`Lawful.lean:242,
  378-389`: `dot_eq_sum_data`, `toReal_re_inner_self`, `toReal_rnorm_eq_sqrt_sum`), `x.flat[k]` (`ToRn.lean:163-214`),
  `flatEquiv x k`, `Tensor.getComp xs i j hj` (`Basic.lean:87`, used in `Lawful.lean:652`
  `norm_getElem_sq_eq_sum_getComp`), and `HasFlatRepr.lean:146` `blockComp`. **Fix:** state everything with
  `flatEquiv x k` (it is the Mathlib-facing map). Keep `x.flat[k]` only as one bridge lemma. `blockComp` should be
  `getComp`. Size: about 10 statements.
- **T5** `Tensor/Algebra/Equiv.lean:381-457`: six public "index lemmas" restate def bodies in their statements:
  `getElem_flat_of_layout_eq`, `getElem_flat_cast`, `getElem_flat_layout_id_cast`, `getElem_flat_rowMajor_cast`,
  `getElem_matVecMul_eq_tensorGemv`, `getElem_matMul_eq_tensorGemm`. The statements spell out
  `(Layout.id h(nI)).cast h(nI) h(nI * 1)`, `⟨h(i.1), i.2⟩` and `'(FinHTupleMap.eval_toScalar_lt_fin _ _)`, and
  only `MatrixRounding.lean` uses them. **Fix:** make them private next to their user, or state them with the named
  layouts of T6/T15. Size: 6 theorems.
- **T6** `Tensor/Basic.lean:318` `flat : Tensor K (Fin (nI * nX))` is the root of every `* 1` cast. Scalar tensors
  get `Fin (nI * 1)`, which forces `.cast h(n) h(n * 1)` (24 sites in VMul/Equiv/MatrixRounding),
  `Tensor.replicate (I := Fin (nJ * 1)) 0` (VMul.lean:54,65,78; View.lean:381-395), `getElem_ofFlat_scalar`,
  `getElem_flat_cast` and `finCongr (Nat.mul_one nI)` (MatrixRounding.lean:78-85). `flatLength`
  (`HasFlatRepr.lean:133`) already exists to make `flatLength n 1 ≡ n` hold by `rfl`. **Fix:** use
  `Fin (flatLength nI nX)` in `flat`/`ofFlat`/`flatEquiv`/`toRn`, and most casts and the `*_scalar` lemmas
  disappear. Size: M. (Owner question below.)
- **T7** `Tensor/MaxEntry.lean:42-50`: the statement of `foldl_max_spec` repeats the fold
  `Fin.foldl n (fun m i => ROps.max m (y i)) m₀` five times. **Fix:** name it with
  `let m := …`. It is also not a tensor fact (it is over `Fin n → R`), so move it next to `Rounding.foldl_max_spec`
  in `ROps`. Size: 1 theorem.
- **T8** `Tensor/Basic.lean:77-85, 285-304`: the `@[simp] getElem_mk` statement contains a `tbounds` proof term.
  `atLayout_id_fromFin`/`sum_id_atLayout` carry `Fin (HTuple.numel (h(n) : HTuple Nat _))` and
  `fromFin (I := FinHTuple h(n)) j`. **Fix:** state `getElem_mk` with `offset i` and
  `offset_add_width_le_nI_mul` (the existing named bound). For the sum lemma, reindex once by an equivalence lemma
  `FinHTuple h(n) ≃ Fin n`. Size: 3 theorems.
- **T9** `Tensor/Ragged.lean:93-148`: the segment length `xs.finish i - xs.start i` appears in 5 signatures
  (`Fin (xs.finish i - xs.start i)`). `start_add_length_le_values : start + (finish - start) ≤ nValues` is
  `end_le_values` in disguise. **Fix:** add `def segmentLength` and drop `start_add_length_le_values`. Size: S.

## 3. No (near-)duplicates

- **T10** `HasFlatRepr.lean:34-104, 168`: `Tensor.writeBlock`, together with its `unsafe` `writeBlockLoop`/
  `writeBlockImpl` and three lemmas, writes `src[0..j)` at `ks[off..off+j)`. That is exactly
  `ArrayType.copyRange src 0 ks off j` (one `memcpy` for `Buffer`, with `toArray_copyRange` as its law). The
  instance `set` has the bounds in hand. **Fix:** `set ks off x h := ArrayType.copyRange x.data 0 ks off (nI * nX) …`
  and delete the 70 lines (the loop also breaks rule 7).
- **T11** `Tensor/View.lean:111-296`: the pattern `(x.layout.pair (.id h(nX))).linearize` +
  `have hi := TensorIndexTypeOfRank.size_eq_shape_size …` + `.cast _ _ rfl (by simp [← hi])` is repeated 12 times
  (`set`, `fill`, `HAdd`, `HSub`, `Neg`, `SMul`, `dot`, `sum`). `View.extractMap` (:113) is exactly this map.
  **Fix:** rename it (`View.flatLayout`) and use it everywhere. Related: `NDArray.lean:126 tensorShapeSize` (a
  camelCase theorem) restates `TensorIndexTypeOfRank.size_eq_shape_size` (25 uses in Tensor/). Keep one,
  `TensorIndexType.card_eq_numel`. Size: about 80 lines.
- **T12** `Tensor/View.lean:379-443` vs `Tensor/Algebra/VMul.lean:48-81`: `View.vecMatMul/matVecMul/matMul` and
  `Tensor.vecMatMul/matVecMul/matMul` are two implementations of the same three products. Six mixed
  Tensor/View `VMul` instances build `{ data := x, layout := .id ishape }` by hand, although `Tensor.toView` (:193)
  exists. **Fix:** keep the Tensor versions as the specified ones (Equiv.lean proves their entries). Define the View
  versions so that `View.matMul A.toView B.toView = A *ᵥ B` holds by `rfl` or is proved once. Replace the mixed
  instances by a `Coe (Tensor X I) (View X I I)`. Size: about 60 lines.
- **T13** `Tensor/Algebra/Ops.lean:38-84`, `Tensor/CopyInto.lean:34-44`: `let map := Layout.id h(nI * nX);
  let hmap : map.Injective := by simpa [map] using FinHTupleMap.injective_id h(nI * nX)` appears 10 times, and each
  instance body is repeated verbatim in its `*_def` theorem. **Fix:** add `Layout.injective_id` (a plain lemma, no
  `simpa`). Then each body is one line and `*_def` is `rfl` on one line. Size: about 40 lines.
- **T14** "Entry k of a scalar tensor is storage element k" is stated six times: `Tensor.getElem_flat`
  (Basic:339), `get_data_eq_getElem_flat` (Lawful:76), `Tensor.getElem_eq_arrayType_get` (declared with `_root_`
  in `ArrayType/TensorType.lean:35`, the wrong file), `getElem_eq_getElem_flat_scalar` and `getElem_ofFlat_scalar`
  (Equiv:230-239), `flatEquiv_apply'` (ToRn:130). **Fix:** keep one per direction in `Basic.lean` (with T6, the
  scalar versions are `rfl`). Size: 6 → 2.
- **T15** Norm and inner formulas are stated many times. `rnorm_def` (Ops:118), `dot_def` (VMul:28),
  `inner_eq_dot` (Lawful:459), `norm_def`, `norm_eq_sqrt_re_dot`, `norm_eq_sqrt_dot`, `norm_sq_eq_toReal_re_inner`,
  `toReal_rnorm_eq_sqrt_sum`, `toReal_re_inner_self`, `norm_toRn` (Lawful), `norm_toRn_sq`/`norm_toRn_eq_sqrt`
  (ToRn), `norm_eq_sqrt_sum` (Lawful:669), `norm_toEuclidean` (Equiv), `rnorm_eq_norm` (LawfulRNorm:20),
  `toReal_rnorm_eq_norm₂` (AdjointSpace:17). Three of them are unused: `norm_eq_sqrt_re_dot`, `norm_eq_sqrt_dot`
  and `inner_eq_dot`. **Fix:** keep `norm_def`, `norm_toRn`, `norm_toRn_sq`, `norm_eq_sqrt_sum` and
  `inner_eq_sum_star`, and make the rest private or delete them. Merge `AdjointSpace.lean` (1 theorem, 21 lines)
  and `LawfulRNorm.lean` into `Lawful.lean`. Size: about 10 lemmas, 2 files.
- **T16** Block-index arithmetic `i * w + j < m * w` is proved again in many places:
  - `Basic.lean:126-153` `getElem_set_ne` proves the block disjointness by hand in 25 lines, flagged
    "todo: this proof should be seriously simplified". That fact is `Buffer.mul_add_le_or` (`Buffer/Ops.lean:34`).
  - The same fact also appears as `Buffer.mul_add_le_mul`/`mul_add_le_of_lt_div` (Buffer/Basic:30-38),
    `add_mul_le_of_le_div` (Ops:364), `Tensor.offset_add_width_le_nI_mul`/`index_lt_size` (Basic:46-59) and
    `blockComponent_lt` (`NumLean/Data/Vector/TensorType/CopyGather.lean:11`).

  **Fix:** put one `Nat` block-arithmetic file in `NumLean/Mathlib/…` and use it everywhere. Size: S–M.
  **cross-slice.**
- **T17** `Buffer/Ops.lean:473` `Buffer.toNat_add_one_of_lt` duplicates `USize.toNat_add_one_of_lt`, which itself
  exists twice (`NumLean/Meta/ForAll/RcoNative.lean:399`, `NumLean/Interfaces/Fold/RcoNative.lean:132`, with
  `UInt64` twins). `Buffer.toNat_add_of_lt_size` (`InPlace.lean:635`) belongs with them. **Fix:** one `USize`
  lemma file. Size: S. **cross-slice.**
- **T18** `ByteRepr/Scalars.lean:119-213`: the `Int8/16/32/64` instances are 4 copies (about 24 lines each) of
  "`ByteRepr` through a bijection with `UIntN`". **Fix:** add a builder `ByteRepr.ofEquiv (to : X → U)
  (of : U → X) (of_to)`. `:215-365`: the `Complex64`/`Complex32` instances (2 × 75 lines: `read`/`write`/`uread`/
  `uwrite`, plus `read_write` and `read_congr_offset` proofs) are copies of "two components at `off` and
  `off + k`". **Fix:** one pair builder over the component, keeping the native `uread`/`uwrite` impls as arguments.
  This is not the known `Algebra.lean` copy. Also, the private `congrArgTwo` (:32) is core's `congrArg₂`.
  Size: about 200 lines.
- **T19** `ByteRepr/Lemmas.lean:218-368`: the per-type lemma quartets (5 types × 4 lemmas) differ only in
  width/`ofNat`. The whole `readT_congr` family (:235, 265, 295, 325, 355) is unused. **Fix:** delete the
  `_congr` family, and derive `readT_writeT` from one generic `readLE_writeLE_of_lt` lemma in one line each.
  Size: about 60 lines.
- **T20** `Tensor/Notation.lean` vs `Tensor/SliceNotation.lean`: identical meta helpers `natLitValue?`
  (Notation:127 / SliceNotation:90), `isAtom` (79 / 202), `flatTensorType?` ≡ `tensorType?` (116 / 331), and
  `shapeOfIndexType?` ≈ `canonicalShapeTreeOfIndexType?`. `elabTensorOfFnNotation` (Notation:202-222) repeats the
  arity/uncurry block 3 times. **Fix:** move the helpers to one private meta file, and give the uncurry step a
  helper. Size: about 60 lines.
- **T21** `ArrayType/Impl/TensorAlgebra.lean`: `gerColsStrided` is `axpyStrided` with the arguments in a
  different order (`A[a] + ax * y[y]`), so reuse `axpyStrided`. The soundness paragraph ("Offsets and strides are
  `USize` … sound because arrays have fewer than `USize.size` elements …") is copied verbatim into 9 wrapper
  docstrings, 4 in `Impl/TensorType.lean` and 1 in `TensorScatter.lean`. It belongs in the module doc only, which
  already says it. `map.offset.toScalar.toUSize` is spelled 24 times; name it `Layout.offsetUSize`. Size: S.
- **T22** `Tensor/Lookup.lean`, `Ragged.lean`, `Bucket.lean`: there are five copies of the pattern
  `decideX` + `instance … := decideX` + `mk?`/`mk?_eq_some`/`mk?_eq_none`. In this pattern, `decideOffsetsValid`
  (Ragged:26) and `decideCertificate` (Bucket:45) use `infer_instance`. That is the core `∀ i : Fin n` instance
  that `Lookup.lean:11-31` describes as not stack-safe, while the stack-safe `decidableForallFin` (Lookup:28)
  has no users. `Bucket.lean:179-289` `LinearCertificateChecked` + `linearCertificateChecked_iff` copies every
  clause of `LinearCertificate` twice (110 lines) to get the same instance. `LookupMap` (Lookup:37-46) has both
  fields and a `Valid` def that restates them, whereas `Ragged` has one `valid` field. **Fix:** use
  `decidableForallFin` for every bounded `∀`, delete the `Checked` copy, and give all four types one `valid` field
  of their `Valid` Prop. Size: about 150 lines.

## 4. Right file / layout

- **T23** Dead code:
  - `Tensor/FinIndex.lean`: an abbrev that only `NumLean.lean` imports.
  - `Tensor/Ops.lean`: an empty re-export of `Algebra.Lawful` under a misleading name, imported by
    `NumLean/Interfaces/RealModel.lean` and `Data/Tensor.lean`.
  - `Layout.Compact`/`Layout.Compact.injective` (Layout:64-74).
  - `Layout.row`/`Layout.col` (Layout:76-86, each with "todo: this should produce …").
  - In SliceNotation: `shapeTreeOfExpr`, `shapeTreeOfExpr?`, `shapeTreeOfTerm` (:51-103), plus the unused params
    `_shape` (:152) and `_dim` (:167).
  - In Basic: `extComp`, `size_eq_card`, `get_ofVector` (duplicates `getElem_ofVector`).
  - `Ragged.segment_access` (rfl, unused).
  - In Lawful: private `toReal_ofReal'` and `toReal_rnorm_scalar`.
  - `NDArray.size_data_of_shape_eq`, a public helper (make it private).
  - `LookupMap.table_size_eq` (restates a field).

  Size: about 150 lines.
- **T24** `Tensor/View.lean`: scratch and stale text.
  - A "-- todo" inside the main docstring (:19).
  - Commented notation sketches (:47-50, :78-90).
  - "-- maybe call this copy?" (:106).
  - About 8 typos in docstrings ("hold off", "unitialize", "crucuial", "preven", "vertions", "wans't",
    "underlining"), plus `Algebra/Ops.lean:43` "temporari".

  History words in docs: `Lawful.lean:278` "(hierarchy cleanup, rule 3)", `:443` "(gap N15)",
  `MatrixRounding.lean:20` "Phase 5", `TensorScatter.lean:12` and `Impl/TensorAlgebra.lean:11` "port of the
  earlier Float-specific kernel". Size: S.
- **T25** `Tensor/Algebra/ToRn.lean` holds things that do not belong there:
  - `Matrix.EntrywiseOrder.instLattice` + `Matrix.abs_apply` (:47-64), a Mathlib extension. Move it to
    `NumLean/Mathlib/LinearAlgebra/Matrix/EntrywiseOrder.lean`.
  - The basic API `equivFun`, `flatEquiv`, `data_ext` and `lt_size_data` sits in a file named after `toRn`. Move it
    to `Basic.lean`/`Equiv.lean` (`Lawful.lean:26 lt_size_data_of` is a sibling).

  Size: S.
- **T26** Generic non-tensor facts sit in specific files:
  - `nat_all_eq_true_iff_forall_fin` and `decidableForallFin` are in `Tensor/Lookup.lean` (25 uses).
  - `Buffer.heq_of_size_eq`/`heq_of_size_eq_of_prop` (Buffer/Basic:128-154) are public `HEq` lemmas.
  - `Buffer.read_eq_of_offset_eq` (Ops:188) is a `ByteRepr` congruence.
  - The public twins `congr_usizeFn`/`congr_usizeFn₂` (InPlace:283, 481) are `subst; rfl`; use `congrArg`/`congr`.
  - The private `read_congr_rel` (InPlace:432) is `hab.2`.

  **Fix:** move the first group to `NumLean/Mathlib/…` or the `ByteRepr` file, and inline the trivial ones.
  Size: S.

## 5. Missing vocabulary

- **T27** `Buffer UInt64` index reads `(b.get! i).toNat` appear 191 times in Lookup/Ragged/Bucket. `Ragged.lean:83`
  already has `Tensor.offsetNat` for this, as a `@[noinline]` in the wrong namespace. **Fix:** add
  `Buffer.getNat!` (or a `Buffer UInt64`-specific name) in `Buffer/` and use it in all three files. Together with T3,
  this makes the certificates readable. Size: M (mechanical).
- **T28** `Tensor/Algebra/MatrixRounding.lean:229-233, 258-262, 283-287, 405-409, 440-444`: the nonnegativity block
  `Rounding.gemvUnderflow_nonneg (N := nJ) (unitRoundoff_nonneg) (underflowBound_nonneg) zero_le_one
  (GammaValid.mono … (by omega) hn)` is copied 5 times, and `gamma_nonneg (unitRoundoff_nonneg) hn` 6 times.
  **Fix:** add lemmas `LawfulRoundingROps.gemvUnderflow_nonneg_of`/`gamma_nonneg_of` that take only `hn`. Size: S.
  **cross-slice** (Interfaces/Rounding).
- **T29** `ArrayType/ComplexTensorRounding.lean:111-187`: the scalar complex bounds `axpy_error_le`/`ger_error_le`
  are hidden as `where` auxiliaries of the instance theorem, whereas the real side uses named scalar lemmas
  (`isRoundingModel.add_mul_error_le`/`add_mul_mul_error_le`, `TensorRounding.lean:72,82`). **Fix:** move them to
  `RCOpsNorm` as `LawfulRoundingRCOps.norm_add_mul_error_le`/`norm_add_mul_mul_error_le`. Size: 2 lemmas.
  **cross-slice.**

## 6. Naming

- **T30** `ArrayType/TensorAlgebra.lean:201-266`: 7 lemmas `getElem_tensorScal_eval` … `getElem_tensorGemm_eval`
  (35 uses) state `atLayout`, not `getElem`, and `_eval` is noise. **Fix:** rename to `atLayout_tensorScal` ….
  `tensorSum_eq`/`tensorDot_eq` (:115, :138) are too generic; rename them to `tensorSum_eq_vector_tensorSum` to
  match the law fields (:290). Size: M (mechanical, cross-file).
- **T31** `*ᵥ` (`VMul`, `NumLean/Interfaces/Algebra/MatrixOps.lean:36`) is used for the matrix–matrix product.
  `getElem_matMul`, `matrixEquiv_mul : matrixEquiv (A *ᵥ B) = matrixEquiv A * matrixEquiv B` and all
  `matMul_*_error_le` read `A *ᵥ B`, but in Mathlib `*ᵥ` means `mulVec` only. **Fix:** use `HMul` (`A * B`) for
  tensor matMul. Owner question below. **cross-slice.**
- **T32** Theorem names:
  - `Tensor.gather_access`/`Bucketed.gather_access` → `getElem_gather`.
  - In Ragged, `start`/`finish` sit beside `start_le_end`, `end_le_values` → `start_le_finish`,
    `finish_le_nValues`.
  - `Bucketed.offsets_valid_for_ragged` → `offsetsValid`.
  - `add_inj_view_inj_view`/`add_inj_view_tensor`/`sub_*` (View:228-259) → `InjectiveView.add_toView`.
  - The prime names `inner_add_left'`, `inner_smul_left'`, `norm_smul'` (Lawful:356-440) → `dot_add_left`,
    `dot_smul_left`, `norm_smul_eq`.
  - `LinearCertificateChecked` is an implementation word (it goes with T22).

  Size: S.

## 7. Lean style

- **T33** `Tensor/Bucket.lean:556-603`: `bucketCounts`, `bucketOffsets`, `bucketCursors` and `bucketMaps` are four
  `let rec loop … termination_by` builders. None of them is a hot kernel, so write them as `for` loops in
  `Id.run do`. `bucketCursors` is a prefix copy of `offsets` (`Buffer.copyRange`/`extract`). Size: about 50 lines.
- **T34** `Tensor/View.lean:302-314`: one `variable` block carries 8 index types (`I J K IX IA IY IB IC`), each with 4
  binders, for the whole matrix section (binder soup). The section also requires `[HasFlatRepr X Rs 1]`, i.e. a
  generic `X` of width 1. **Fix:** use `R` directly, and use one `variable` per operation group. `K` is used as an
  index type (`VMul.lean:45`, `View.lean:100`, `MatrixRounding.lean:310`) although `K` is the scalar elsewhere;
  `Equiv.lean` already uses `L`. Size: S.
- **T35** `Tensor/Basic.lean:38-44`: `def size (_xs) := nI`, `def shape`, `def rank` have no return types, and
  `size` shadows `ArrayType.size` in proofs. **Fix:** add the types, and drop `size` (only `Tests/NDArray.lean` uses
  it). Size: S.

## Summary

- **Biggest themes:**
  - Duplicate and parallel APIs: View vs Tensor matmul, 6 copies of the flat-entry lemma, about 15 norm formulas,
    `writeBlock` = `copyRange`, Int/Complex `ByteRepr` copies, Notation helpers.
  - Missing names, which make statements unreadable: the 16-way certificate `∧`s, 191 `get!…toNat`, the repeated
    `View` linearised layout, the `* 1` layout casts.
  - Generic `Nat`/`USize`/`HEq`/`Matrix` facts living in tensor and buffer files.
- **Estimated size:** L overall. It splits into independent S/M pieces: Bucket/Lookup/Ragged (T3, T22, T27, T33);
  Algebra norm/flat cleanup (T4, T14, T15); View (T11, T12, T34); ByteRepr builders (T18, T19); dead code (T23).
- **Owner decisions needed:**
  - (a) T6: change `flat`/`flatEquiv`/`toRn` to index by `Fin (flatLength nI nX)` so scalar tensors lose the
    `* 1` casts (M, touches the rounding statements), or keep `nI * nX` and only hide the casts in named layouts?
  - (b) T31: tensor matrix–matrix product as `A * B` (`HMul`) or keep `*ᵥ` for all three products?
  - (c) T12: should the `View` matmul be primary with `Tensor` as `toView`, or the reverse? I recommend `Tensor`
    as primary, since the specs live there.

---

# C4 sweep, slice I: `NumLean/Interfaces/` (2026-10-24, master @ fe103be)

Read-only review of all 72 files (~10.1k lines). Paths are relative to `NumLean/Interfaces/` unless
they start with `NumLean/` or `Tests/`. The rounding files (`Rounding/*`) were covered by the
PR #5 sweep and are only reported where something is new.

## 1. Laws in the ops classes / class hierarchy

- **I1. The four norm laws are stated in three classes.** `rnorm_zero`, `rnorm_neg`, `rnorm_add_le` and
  `eq_zero_of_rnorm_eq_zero` are fields of `LawfulNormedAddGroupOps` (Algebra/NormedGroup/Basic.lean:41-46),
  `LawfulNormedRingOps` (Algebra/NormedRing/Basic.lean:21-27) and `LawfulNormedFieldOps`
  (Algebra/NormedField/Basic.lean:21-27). The two later classes extend `LawfulRingOps`/`LawfulFieldOps`
  instead of the normed group class. Every Mathlib instance (NormedGroup/NormedRing/NormedField `Lawful.lean`) and
  every bridge (`metricSpaceOfRNorm` with 4 explicit hypotheses, NormedGroup/Lawful.lean:100) then
  repeats the four fields.
  Fix: `LawfulNormedRingOps K extends LawfulNormedAddGroupOps K, LawfulRingOps K` (adds only
  `rnorm_mul_le`). `LawfulNormedFieldOps` extends that and adds `rnorm_mul`. Then `metricSpaceOfRNorm` takes
  `[LawfulNormedAddGroupOps E]` instead of four hypotheses. Size: about 3×4 fields, 3×4 instance lines,
  and the 3 calls at the bridges (~40 lines). `LawfulRNorm.rnorm_add_le` (Algebra/RNorm/Lawful.lean:25) is a
  fourth statement over ℝ, which is defensible because of the L2-vs-max product norm in its docstring.
- **I2. The module laws are stated twice.** `LawfulNormedAlgebraOps` (Algebra/NormedAlgebra/Basic.lean:21-26)
  repeats the six fields of `LawfulModuleOps` (Module/Lawful.lean:14-19) word for word. Fix: `extends
  LawfulModuleOps R A`, and the Mathlib instance (NormedAlgebra/Lawful.lean:19-24) gets the fields from the
  module instance. 6 fields.
- **I3. `LawfulFieldOps` copies four `LawfulGroupOps` fields.** `div_eq_mul_inv`, `zpow_zero`, `zpow_succ`
  and `zpow_neg` (Algebra/Field/Basic.lean:33-38) are copied from Group/Basic.lean:72-77, because
  `LawfulGroupOps` also contains `inv_mul_cancel`, which is false in a field at 0. Fix: split out a
  `LawfulDivInvMonoidOps` (the Mathlib `DivInvMonoid` analogue) that both classes extend. 4 fields plus the
  instance lines in Field/NormedField `Lawful.lean`.
- **I4. `toReal` laws that hold for every instance, floats included, sit in the Lawful classes.**
  `toReal_zero` and `toReal_neg` (`LawfulRCOps`, RCLike/Basic.lean:215-217) are re-stated in
  `IsRoundingModel.toReal_zero` and `LawfulRoundingROps.neg_exact`. `toReal_one` is in
  `LawfulRoundingROps` (Rounding/ROps.lean:72) and is derived again for `LawfulROps` (`toReal_one_eq`). Since
  `toReal` sends NaN/±∞ to `0` (ToReal.lean:13), `toReal 0 = 0`, `toReal 1 = 1`, `toReal (-x) = -toReal x`
  and `toReal (abs x) = |toReal x|` hold unconditionally for floats.
  Fix: make the first three fields of `ToReal`, or of one `ToReal` law mixin shared by all law classes, and
  drop the `IsFinite` hypothesis of `neg_exact`/`abs_exact`. `LawfulRCOps` then states only laws of `K`.
  About 6 fields and their instance proofs.
- **I5. The data classes `NormedRingOps` and `NormedFieldOps` add no data, and their blanket instances make
  them synonyms.** `instance [RNorm K R] [RingOps K] : NormedRingOps R K` (NormedRing/Basic.lean:32) and the
  matching `NormedFieldOps` instance (NormedField/Basic.lean:32) exist at priority 50 alongside
  `instNormedRingOpsOfNormedCommRing`/`instNormedFieldOpsOfNormedField` (same priority). That gives two
  instance paths to `NormedFieldOps ℝ ℝ` and to `RNorm K ℝ` for RCLike `K`: via `NormedAddMonoidOps.toRNorm`
  and via `RCOps → NormedFieldOps`. The defeq is witnessed only by the twin rfl lemmas
  `norm_eq_toReal_rnorm` (NormedGroup/Lawful.lean:85) and `norm_eq_toReal_rnorm_of_rclike`
  (RCLike/Lawful.lean:75). No test in `Tests/VectorSpaceDiamonds.lean` covers it (I could not run the LSP
  to confirm). Fix: either drop the blanket instances, or drop the two classes and use `[RNorm K R]
  [RingOps K]`. Also add a `#synth`/rfl diamond test for `RNorm ℂ ℝ` and `NormedFieldOps ℝ ℝ`.
- **I6. Instance-diamond risks from global instances off ops classes.** `ROps.instLE`/`instLT`
  (RCLike/Basic.lean:438-442) are default-priority global instances for every `ROps R`. At `R = ℝ` they
  compete with `Real.instLE`, and because they are declared later Lean tries them first, so `≤` on ℝ goes
  through `instROpsOfRCLikeReal` (noncomputable, prio 50). The same holds for `SMul ℕ K`, `NatPow K` and
  `Pow K ℤ` from `AddMonoidOps`/`MonoidOps`/`GroupOps` (Group/Basic.lean:20,36,52,68) at Mathlib types.
  These are defeq at instance transparency, but only `SMul ℕ` is tested (Tests/VectorSpaceDiamonds.lean:199).
  Fix: add `LE ℝ`, `NatPow ℝ` and `Pow ℝ ℤ` checks to the diamond tests, or lower `ROps.instLE`/`instLT` below
  1000. Small.
- **I7. Empty or redundant classes.**
  - `LawfulNormedAddMonoidOps` and `LawfulNormedMonoidOps` (NormedGroup/Basic.lean:18,28) are empty
    `extends`.
  - `LawfulRealModel` (RealModel.lean:34) is an empty `extends LawfulRealModelOps`, differing only in
    `semiOutParam`, and `LawfulRealModelOps` is never used outside the slice.
  - `TensorIndexType` (TensorIndexType.lean:42) is an empty `extends TensorIndexTypeOfRank`, differing only
    in outParams.
  - `Size` (IndexType.lean:15) is an empty marker used only as a parent of `IndexType`, so 7 instances write
    `toSize := ⟨⟩`.
  - `DefaultIndexOfRank` (SetElem.lean:97) is used only in commented-out code.

  Fix: merge or delete; for the outParam variants, the docstring should say why two classes exist. 5 classes.
- **I8. Dead multiplicative normed hierarchy.** `NormedMonoidOps`, `NormedGroupOps`,
  `LawfulNormedMonoidOps` and `LawfulNormedGroupOps`, their Mathlib instances, the bridge
  `instNormedCommGroupOfOps` with `metricSpaceOfRNorm'`/`rnorm_div_eq_rnorm_inv_mul` (NormedGroup/*), and the
  two Prod instances (NumLean/Data/Prod/Algebra/NormedGroup.lean:44-48) have no consumer. Also,
  `LawfulNormedMonoidOps` is tagged `algebra_ops` instead of `algebra_lawful` (NormedGroup/Basic.lean:27).
  Fix: delete. About 120 lines. **cross-slice** (Data/Prod).
- **I9. Lawful classes whose laws hold for every implementation.** By the precedent of `ArrayType`,
  `TensorType` and `CopyInto` ("data-movement laws hold for every element type"):
  - `LawfulSetElem` (SetElem.lean:18): get-after-set laws.
  - `LawfulRcoNativeStep` (Fold/RcoNative.lean:65): enumeration is complete and nodup.
  - `LawfulFold` (Fold/Basic.lean:65): `fold = foldl entries`. Its `mem_entries`/`entries_nodup` are laws of
    `FoldEntries`, not of `Fold`.

  None of these is violated by floats; they exist only because some instance (`USize`) lacks a proof.
  Fix: move the fields into `SetElem`, `RcoNativeStep` and `FoldEntries`/`Fold`; or, if kept, document the
  exception. **Owner decision (see summary).**
- **I10. `HasFlatRepr.Lawful*` classes hold for floats yet are named Lawful, and carry an unneeded float-false
  hypothesis.** There are 15 one-field classes (HasFlatRepr/Lawful.lean:13-99). `getComp (x + y) = …` holds
  componentwise for float `X` as well. `HasFlatRepr.LawfulAddMonoidOps`/`LawfulAddGroupOps` (:67-75) take
  `[RingOps K] [LawfulModuleOps K X]` without using them. As a result the scalar instance (:135) needs
  `LawfulModuleOps R R`, so `Float` never gets it. Their names also clash with the exported
  `NumLean.LawfulAddMonoidOps`/`LawfulAddGroupOps`.
  Fix: drop the unused binders, rename the family (e.g. `HasFlatRepr.AddCompat`, or one class "the ops of
  `X` act componentwise"), and drop the Lawful prefix.
- **I11. `NormedAlgebraOps` (Algebra/NormedAlgebra/Basic.lean:12) has no norm.** It is `SMul` plus
  `algebraMap`. Fix: name it `AlgebraOps`; its lawful class carries the norm law (`rnorm_smul_le`). The
  rename touches ~20 sites.

## 2. Readable statements

- **I12. `(Ks:=Ks) (K:=K) (r:=r)` noise in every TensorRingOps statement.** It appears in
  TensorAlgebra.lean:103-182 and 198-722 (~45 occurrences). `K` and `r` are determined by the arguments; only
  `Ks` is needed. Fix: drop `(K:=K) (r:=r)`. Better still, give `TensorRingOps` a `Tensor`-namespace API so
  the calls read `xs.tensorSum (Ks := Ks) xmap`.
- **I13. Every sum lemma comes in two forms.** `tensorSum_eq_sum`/`_sum'`, `tensorDot_eq_sum`/`_sum'`,
  `get_tensorGemv`/`'` and `get_tensorGemm`/`'` (TensorAlgebra.lean:400-590), plus `tensorSum_id`/
  `tensorDot_id` vs `tensorDot_id_eq_sum` (:592-619). One form sums over
  `(entries (0...shape)).toFinset` with anonymous-constructor binders; the other over
  `Fin shape.numel` with `let i := fromFin i`. Neither is the readable `∑ i : FinHTuple shape, xs[xmap i]`.
  The same `∑ j : Fin N, x (fromFin j)` pattern is in all 18 rounding law fields. Fix: one statement over the
  index type, the rest private. Depends on the open `IndexType`/`Fintype` question (decision below). About 8
  theorems.
- **I14. Hypothesis that only repeats an instance.** In the `CommRing` section of TensorAlgebra.lean
  (:397-722), all 10 theorems take `[LawfulRingOps K]` on top of `[CommRing K]`, although
  `instLawfulRingOpsOfCommRing` provides it. Fix: drop the binder, or state the section over `[RingOps K]
  [LawfulRingOps K]` without `CommRing`.
- **I15. Stated hypothesis that the proof ignores.** `List.foldl_eq_of_perm_of_nodup_pairwise_commutes`
  (Fold/Commute.lean:58) takes `(_hnodup : entries.Nodup)`. Fix: drop it, then the lemma is
  `List.Perm.foldl_eq'` plus a `by_cases`.

## 3. Duplicates

- **I16. `RcoNativeStep` exists twice.** `NumLean/Meta/ForAll/RcoNative.lean` (766 lines) re-declares
  `Meta.ForAll.RcoNativeStep`, `rcoNativeEntriesFrom`, `rcoNativeEntries`, `LawfulRcoNativeStep`, the
  Nat/Int/UInt64/USize instances and the enumeration lemmas, all copies of Fold/RcoNative.lean. Fix: one
  definition in Interfaces, which the `for_all` loops import. ~350 duplicated lines. **cross-slice** (Meta).
- **I17. The per-type enumeration proofs are copied three times.** `rcoNativeEntriesFrom_{nat,int,uint64}_
  {ge,nodup,mem}` plus `rcoNativeEntries_*_{nodup,mem}` (Fold/RcoNative.lean:203-447) are 15 private
  theorems, ~240 lines, proving the same thing per type. Also `USize` has a `RcoNativeStep` but no
  `LawfulRcoNativeStep`. Fix: two step laws in `RcoNativeStep` (`i < upper → i < next i` and "nothing
  strictly between `i` and `next i`") over a linear order, so nodup and completeness are proved once and
  `USize` gets the lawful instance for free.
- **I18. Copy-paste in Order.lean.** Order.lean:28-119 has three identical `linearOrderOf`/`ltOf`/`leOf`
  blocks. Order.lean:166-317 is 13 scalar types × 12 identical instance lines (~150 lines). The `List.lexLT`,
  `lexLE`, `colexLT`, `colexLE`, `elementwiseLT` and `elementwiseLE` defs (:335-366) are unused.
  `List.elementwiseLT`/`LE` are Mathlib's `List.Forall₂ (· < ·)`/`(· ≤ ·)`, and `lexLT` is core's `List.lt`.
  Fix: a generic `instance [LT α] : LT (LexOrder α)` (with LE and Decidable), or a single macro for the
  scalar list; delete the List defs. About 250 → 40 lines.
- **I19. Mathlib duplicates.**
  - `Zero/One/Add/Sub/Neg/Mul/Div/Inv/Star.ofEquiv` (Algebra/Equiv.lean:8-78) duplicate Mathlib's transfer
    instances `Equiv.zero`/`Equiv.add`/… (Mathlib.Algebra.Group.TransferInstance), with the arrow in the
    other direction. They are also declared in the root namespaces of core classes.
  - `HasFlatRepr.sigmaEquivProd` (HasFlatRepr/Sigma.lean:14, with a "todo: move") = `Equiv.sigmaEquivProd`.
  - `Fold.List.Perm.of_nodup_of_forall_mem_iff` (Fold/Commute.lean:16) = `List.perm_ext_iff_of_nodup`.
  - `List.subtype_ext_of_map_val_eq` (Fold/Basic.lean:43) = `List.map_injective_iff.2 Subtype.val_injective`.
  - `RCOps.re_foldl_add_init`/`im_foldl_add_init` (RCLike/Basic.lean:111-124) are two copies of core's
    `List.foldl_hom`.
  - `map_finRange_add_eq_range'` (Fold/Fin.lean:192) can come from `List.range'_eq_map_range`.
  - The `tensor_getElem_congr` private lemma (TensorAlgebra.lean:622) duplicates `getElem_congr`.

  About 15 declarations.
- **I20. Copies inside the Fold files.**
  - The private `List.foldl_add_eq_add_sum` exists twice, identical: Fold/Lemmas.lean:17 and
    Fold/Fin.lean:19.
  - `foldl_guarded_eq_filterMap` is public in Fold/Lemmas.lean:156 and copied privately in
    Fold/Embedding.lean:158.
  - `fold_ext` (Lemmas.lean:183, ~100 lines) re-proves `fold_getElem_setElem_ext` (:40) for `Vector`, which
    has a `LawfulSetElem` instance.
  - `sum_entries_eq_fin_sum`/`prod_entries_eq_fin_prod` and `fold_eq_fin_sum`/`fold_eq_fin_prod`
    (Fin.lean:87-133) should be one lemma each with `@[to_additive]`.
  - `finViewZeroNat` (Fin.lean:161) is `finViewNat 0 n`.

  About 200 lines.
- **I21. Two near-identical RCLike builders.** `rclikeOfRCOps` (`RCOps ℝ K`, RCLike/Lawful.lean:176) and
  `inferRCLike` (`ROps R` with `ToReal`, :410) each fill the same ~20 `re`/`im`/`I`/`conj` fields, and both
  are tested to be Mathlib's `RCLike ℝ` (:397, :493; again in Tests/RNormBridge.lean:60). Fix: one builder
  over `[RCOps R K] [ToReal R] [LawfulROps R]` whose `algebraMap` is `algebraMap ∘ ofReal`. About 40 lines.
- **I22. Field restated as a theorem.**
  - `TensorScatterAddOps.toVector_tensorScatterAdd` (TensorScatter.lean:37) = `LawfulTensorScatterAddOps.
    toVector_tensorScatterAdd`.
  - `ArrayType.get_eq_getElem` (ArrayType.lean:206) = field `get_eq`.
  - `FinRangeView.toFin_fromFin_apply`/`fromFin_toFin_apply`/`entries_eq_finRange` (Fold/Fin.lean:53-66)
    = the fields.
  - `LawfulFold.entries` (Fold/Basic.lean:78) = `NumLean.entries`, a twin used in ~20 statements as
    `LawfulFold.entries (ρ := σ) (α := β) ys`.

  Fix: delete; put `@[simp]` on the fields.
- **I23. The tuple-index macro body is pasted four times.** SetElem.lean:66-95 has four macros that each
  rebuild the same `items` loop. Fix: one `meta def tupleIndexTerm`.

## 4. Right file / layout

- **I24. Stale `IndexType` docstring.** IndexType.lean:17-25 describes `toIdx`/`fromIdx` on `UInt64` and
  `left_inv`/`right_inv` "both carry the hypothesis `n < 2 ^ 64`". The class has `toFin`/`fromFin` and no
  hypothesis. Fix: rewrite.
- **I25. Scratch code in library files.**
  - RealModel.lean:40-61 has a `@[reducible] def hhihi`, 4 `example`s, a "todo: move NatCast…" note and a
    stray file-level `variable`.
  - SetElem.lean:37-39 and 102-160 contain ~60 commented-out lines (an old elaborator, `+=` macros,
    `#check`s) and `registerTraceClass getElem_notation` (:100), which is used only by the commented-out
    code.
  - Fold/Filter.lean:76-89 has a commented-out theorem ending in `sorry`.
  - RCLike/Basic.lean:319-320 has the commented-out `decLL`/`decLE` fields.

  Fix: delete. About 100 lines.
- **I26. 34 bridge round-trip `example`s live in library files.** They are in Group/Ring/Field/
  NormedGroup/NormedRing/NormedField/NormedAlgebra/RCLike `Lawful.lean`, Module/Lawful.lean:42,
  ToReal.lean:38 and ComplexModel.lean:70-72. Some are duplicated in Tests/RNormBridge.lean. Fix: move them
  to `Tests/` (one `BridgeRoundTrip.lean`).
- **I27. Empty, duplicated or vague files.**
  - Module/Basic.lean contains only a comment saying there is no `ModuleOps`. Fold it into Module.lean.
  - Algebra/RNorm.lean:9-11 repeats the `export` of Algebra.lean:11-13 and imports `Field` only for it;
    `RNorm` has no docstring.
  - Algebra/MatrixOps.lean holds only `VMul`. Its docstring hangs on the notation, not on the class, has
    typos ("Lucklily", "intepreted"), and the notation `*ᵥ` collides with Mathlib's scoped `Matrix.mulVec`
    notation.
  - The `public section` line is doubled in Fold/Basic, Commute, RangeIso, Embedding, Fin and RcoNative.
  - The `### The specification storage` heading (ArrayType.lean:416) is empty.
- **I28. Generic lemmas sit in the wrong namespace or file.**
  - Fold/Basic.lean:27-59 declares `NumLean.List.*`.
  - Fold/Commute.lean:16-67 declares `NumLean.Fold.List.*` and `NumLean.Fold.LawfulFold.*`. Because they
    are declared inside `namespace Fold`, `LawfulFold.fold_eq_foldl_perm` is not reachable by dot notation.
  - `NumLean.UInt64/USize.toNat_add_one_of_lt` are in Fold/RcoNative.lean:117.
  - `ArrayType.div_lt_of_lt_mul'`/`mod_lt_of_lt_mul'`/`block_index_lt` (ArrayType.lean:34-45) are Nat facts.
  - `FoldMap.foldl_get_eq_foldl_filter_affectors` (Fold/Filter.lean) is a `List.foldl` lemma unrelated to
    `Fold`.
  - The `finEquivZeroRange` def (RcoNative.lean:458) sits between instances.

  Fix: move them to `NumLean/Mathlib/…` or `Data/…` under `List.`/`Nat.`.
- **I29. Interfaces imports Data.** RealModel.lean imports `Data.Tensor.Ops`; TensorAlgebra.lean,
  TensorType.lean and TensorScatter.lean import `Data.Tensor.Basic`/`Data.Vector.*`; Fold/Filter.lean
  imports `Data.Vector.Basic`. That inverts the layering. This is noted only; moving
  `RealModel`/`ComplexModel` to `Data/` or a top-level `Model/` is the cheap part.

## 5. Missing vocabulary

- **I30. `FinRangeView` re-encodes an `Equiv`.** Its `toFin`/`fromFin` fields and the two inverse laws
  (Fold/Fin.lean:36-46) are an `Equiv`, which `rangeIsoFin` (:68) rebuilds. Fix: a single field
  `equiv : {a // a ∈ xs} ≃ Fin size`.
- **I31. Repeated "the identity layout covers `idx`" proof.** The 5-line `hmem : idx ∈ (Layout.id
  h(n)).rangeNat` proof is pasted in `get_tensorAxpy_id`/`get_tensorScal_id`/`get_tensorMul_id`
  (TensorAlgebra.lean:313-361), together with the `hinv` block. Fix: `Layout.mem_rangeNat_id` and
  `Layout.rangeNatInv_id` simp lemmas, after which the three proofs are `simp`. **cross-slice** (Data/Tensor
  Layout).
- **I32. The re/im list-sum helpers are pasted twice.** `hsre`/`hsim` (`(l.map f).sum.re = …`) appear twice
  in Rounding/RCOpsLoop.lean (:55-58, :120-123). Fix: `Complex.re_list_sum`/`im_list_sum` lemmas. Small.

## 6. Naming

- **I33.** Fixes, about 10 renames:
  - Use `_ne`, not `_neq`: `LawfulSetElem.getElem_setElem_neq` (SetElem.lean:23) and
    `HasFlatRepr.getComp_setComp_neq` (HasFlatRepr/Basic.lean:148). Mathlib and `ArrayType.get_set_ne` use
    `_ne`.
  - `ComplexPairOps` (RCLike/Basic.lean:147) is a `Prop` class of laws named `…Ops`. It could be
    `IsComplexPair`.
  - The history word "old names" appears in the Rounding/ROps.lean:27 docstring.
  - The `LawfulROps.eval_eq_ofReal` docstring says "16 unary" laws; there are 18 (Rounding/Elem.lean:93).
  - The notation pairs `<ˡ` (lex) vs `<ₗ` (colex) differ only in the position of the l (Order.lean:132-135).

## 7. Lean style

- **I34. Binder soup in the Fold files.** The 6-line header `{ρ σ α β} {dρ dσ} [FoldEntries ×2] [Fold ×2]
  [LawfulFold ×2]` is repeated in ~16 declarations of Fold/RangeIso.lean and Fold/Embedding.lean. The
  structures `RangeEquiv`, `RangeIso`, `RangeEmbedding` and `RangeMonoEmbedding` need only `FoldEntries`,
  not `Fold`/`LawfulFold`. Fix: `variable` sections, and drop the unused class binders from the structures.
- **I35. Hand-written tail recursion.** `ArrayType.copyRangeLoop` (ArrayType.lean:426) could be a `for`
  loop if measured equally fast. Low priority.

## Summary

- Themes: law classes that repeat each other's fields (norm ×3, module ×2, DivInv ×2, `toReal` laws ×3)
  and Lawful classes for laws that floats satisfy (`HasFlatRepr.Lawful*`, `LawfulSetElem`/`LawfulFold`/
  `LawfulRcoNativeStep`, `toReal_zero`/`neg`); a duplicated `RcoNativeStep` in Meta/ForAll plus ~650 lines
  of per-type/per-wrapper copy-paste (RcoNative, Order, Fold lemmas); scratch and comment debris in
  RealModel/SetElem.
- Size: M overall (I1–I4, I7–I8, I16–I20 are mechanical; I10/I13 touch statements used in Data/Tensor).
- Owner decision: Should laws with no float exception (`LawfulSetElem`, `LawfulFold`,
  `LawfulRcoNativeStep`, `HasFlatRepr.Lawful*`, `toReal_zero/one/neg`) (a) move into their data classes
  (principle 1 read strictly), (b) stay separate but lose the `Lawful` prefix (`…Compat`/`Is…`), or (c) stay
  as they are, with a documented exception "Lawful = laws that need proof obligations some instance lacks"?
  Second, should `NormedRingOps`/`NormedFieldOps` (pure synonyms) be deleted or kept with the blanket
  instances removed?

---

# C4 sweep, slice V: Vector / HTuple / FinHTuple / Prod / Misc / top-level Data (2026-10-24)

NumLean master @ `fe103be`. Paths relative to `NumLean/NumLean/` unless noted. Read-only review; nothing built.

## 1. Laws in the ops classes

- **V1** `Data/Prod/Algebra/Inner.lean:24` `toReal_rnorm_prod_sq`: takes the component laws as hypotheses
  `(hA : ∀ a, toReal (rnorm a)^2 = re ⟪a,a⟫) (hB : …)`. This is a law in the wrong place: it belongs in a class.
  `LawfulRNormInner` (`rnorm_eq_norm₂`) already covers it. Fix: state the lemma for `[LawfulRNormInner 𝕜 A] [LawfulRNormInner 𝕜 B]`,
  or add `toReal_rnorm_sq_eq_re_inner` as a field. Callers: `Mathlib/AdjointSpace/Basic.lean:587` and `Tests/VectorSpaceDiamonds.lean:177,182`, which use hand-proved `tensor_toReal_rnorm_sq_*` hypotheses. **cross-slice** (Mathlib/AdjointSpace). Size: S.
- **V2** `Interfaces/Algebra/NormedRing/Basic.lean:19` (**cross-slice**): `LawfulNormedRingOps` extends
  `LawfulRingOps` and restates `rnorm_zero/rnorm_neg/rnorm_add_le/eq_zero_of_rnorm_eq_zero` from
  `LawfulNormedAddGroupOps`, so the same law appears in two classes. In this slice the visible result is V12. Fix: extend
  `LawfulNormedAddGroupOps` as well and keep only `rnorm_mul_le` new. Size: S.
- **V3** `Data/HTuple/RangeIteratorSpec.lean:20`: the law class `LawfulForInProfile` has **no instances**. Both
  instances are commented out with `sorry` (39-61), so the `@[spec] Spec.forIn'_rco_htuple` (80) can never fire.
  Fix: prove the leaf and prod instances, or delete the file. If you delete it, `Range.toList`, `length_toList`
  and `mem_of_mem_toList` (Range.lean:82-168) lose their only user (see V8). Size: S to delete, M to prove.
- **V4** `Data/HTuple/Order.lean:270,283`: `elementwiseLE_refl/trans` are loose lemmas with 0 external uses, and there is no
  `Preorder (ElementwiseOrder (HTuple α p))` instance. `Prod` has one (`Prod/Order.lean:98`); `Vector`
  (`Vector/Ops.lean:25-30`) has only bare `LT/LE`. Fix: give the HTuple and Vector elementwise orders a `Preorder`/`PartialOrder` instance
  (via `elementwiseLE_iff_get`, or by lifting from `Index p → α`) and drop the loose refl/trans. Size: S.

## 2. Readable statements

- **V5** `Data/Vector/TensorAlgebra/Lemmas.lean:14,28,83,99,162,187,250,286`: sums are stated as
  `∑ i ∈ (NumLean.entries (0...shape)).toFinset, …`, which leaks the enumeration model. Each one also has a primed twin over
  `∑ i : Fin shape.numel, let i := fromFin (I:=FinHTuple shape) i; …`. `FinHTuple shape` is already a
  `Fintype` (`FinHTuple/Basic.lean:169`). Fix: state each once as `∑ i : FinHTuple shape, xs[xmap i]` and delete the
  four `'` twins (Sum, Dot, Gemv, Gemm). The same applies to `FinHTuple/Fold.lean:76,122`
  (`sum_zeroRange_eq_fin`, `sum_map_entries_zeroRange` go through `Fin numel` and `equivFin.symm`).
  **cross-slice**: the primed forms are re-exported in `Interfaces/TensorAlgebra.lean:410,434`, used in
  `Tensor/Algebra/Lawful.lean:244`, and cited in `Interfaces/Rounding/TensorRingOps.lean:20`. Size: M.
- **V6** Proof terms inside statements. Examples: `getElem A (amap (i.prod k) : Nat) (by apply amap.eval_toScalar_lt; rw [HTuple.elementwiseLT_prod]; exact ⟨…⟩)` in
  `Lemmas.lean:162-310` (Gemv/Gemm/Ger, plus the primed versions), `TensorType.lean:99-140` (copySlice lemmas),
  `LayoutMap.lean:75-86` (`let jNat : Nat := j'; getElem xs jNat (by simpa …)`), and `TensorScatter.lean:19-60`.
  About 50 `getElem x (…) (by …)` sites in the Vector dir. `Foldl.lean` already shows the better
  form, `x[(xmap j : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _)`, and the `get_tensor_elem_tactic`
  macro (`FinHTupleMap.lean:91-100`) can discharge these bounds. Fix: write `A[amap (i.prod k)]` and let
  `get_elem_tactic` close the bound. Add a `GetElem (Vector K n) (FinHTuple shape)`-through-layout lemma or
  notation if the tactic can't do it (see V20). Size: M.
- **V7** `Lemmas.lean:162,250` `getElem_tensorGemv/Gemm` assume `[CommRing K]`, but the statement only needs
  `[AddCommMonoid K] [Mul K]` (as in `tensorDot_eq_sum`). Fix: weaken the hypotheses. Size: S.

## 3. Duplicates (internal, per-type, Mathlib/core)

- **V8** HTuple range traversal is implemented several times:
  `foldHTuple` (`HTuple/Fold.lean:17`, the `Fold` instance), `FoldProfile.foldRange` (`HTuple/RangeIterator.lean:95-136`,
  used only by `Benchmarks/FloatArrayTensorBenchmark.lean`), `ForInProfile.forInRangeStep` (46-90) and
  `EnumForInProfile` (159-221). There are also two list models of the same enumeration: `Range.toList` (Range.lean:82, used only by the
  instance-less spec of V3) and `foldHTupleEntries` (Fold.lean:38). Fix: one traversal per purpose (Fold for no-break loops,
  ForIn for break) and one entry model, then delete `FoldProfile` and `Range.toList`. Which one is the fast path is an owner decision (see summary). Size: M.
- **V9** `Data/Vector/RangeIterator.lean` (160 lines) is a copy of `HTuple/RangeIterator.lean`:
  `forInLeafStep` is verbatim (Vector:41 vs HTuple:21), and `ForInRank` mirrors `ForInProfile`, `Valid`, `card`, `linearIndex`,
  `Enum`, `Enum.Valid` and `instForIn'Enum`. Only users: `Tests/VectorRangeIterators.lean` and `Benchmarks/…:101`.
  Fix: delete it, or make the Vector range a specialization of the HTuple range on a list profile. Size: S.
- **V10** Pointwise algebra instances are proved field by field: `HTuple/Algebra.lean:121-485` (~360 lines, Semigroup …
  CommSemiring, Module, refined Module) and `Vector/Algebra.lean:14-87`. Fix: transfer along an injective `get`
  (`Function.Injective.commSemiring`/`.module` with the existing ops as data, so codegen does not change).
  HTuple stops at CommSemiring while Vector has `Ring`, which is inconsistent. Size: M.
- **V11** `Data/Prod/Algebra/Ring.lean:52-93`: `LawfulRingOps (A × B)` repeats all 18 semiring fields from 22-48.
  `Group.lean:14-56` does the same job in 3 lines each through the `Bridge` instances. Fix:
  `toLawfulSemiringOps := inferInstance` plus the 7 ring fields, or the Bridge one-liner. Size: S.
- **V12** `Data/Prod/Algebra/NormedRing.lean:35-58`: the `rnorm_zero/neg/add_le/eq_zero_of_rnorm_eq_zero` proofs are copied
  verbatim from `NormedGroup.lean:94-118`. This is caused by V2. Fix: once V2 is done, `toLawfulNormedAddGroupOps := inferInstance`. Size: S.
- **V13** `Data/HTuple/Ops.lean:13-52`: seven hand-written recursions (`zero one add mul neg sub smul`) duplicate
  `map`/`map₂`; `npow` (Algebra.lean:138) already uses `map`. `innerWith` (Basic.lean:370) is `foldMap` of
  `map₂`. Fix: define them via `map`/`map₂` (both are `@[inline, specialize]`; measure), add `get_map₂`, and the
  seven `get_*` inductions in Algebra.lean:35-119 become one-liners. Size: S–M.
- **V14** `FinHTupleMap.lean:586-904` has Nat twins of every range notion: `range`/`rangeNat`, `rangeInv`/`rangeNatInv`,
  `tupleFun`/`indexFun`, `eval_rangeInv`/`eval_rangeNatInv`, `rangeInv_eval`/`rangeNatInv_eval`, `*_lt_src`,
  `{tuple,index}Fun_injective`, `invFun_{tuple,index}Fun_eq_*`, and `mem_range{,Nat}_*` (≈9 pairs). Fix: define `rangeNat` as
  `toScalar '' f.range` (or drop it) and derive the Nat forms from `mem_range_iff_mem_rangeNat`. Size: M.
- **V15** `Misc/CuTe.lean` (529 lines) is a parallel universe of the core types. `Cute.Shape := HTuple Nat`,
  `Shape.size` restates `numel`, `Coord` ≅ `FinHTuple` (with its own `InBounds` ≅ `<ₑ`), `Coord.linearIndex` =
  `colMajorIndex`, `colMajorStride`/`rowMajorStride` over `Int` duplicate the HTuple ones, and its own `Layout` duplicates
  `HTupleMap`. No library user; only `Misc/CuTe/Visualize.lean` and `Tests/Visualize.lean` import it. See the owner decision in the summary. Size: S
  (move) / L (merge).
- **V16** Core/Mathlib duplicates:
  `Idx.lean:209,214` `Nat.pos_left_of_mul_pos`/`pos_right_of_mul_pos` = core `Nat.pos_of_mul_pos_right`/`_left`;
  `Idx.lean:144` `UInt64.toNat_toUInt64_of_lt` = core `UInt64.toNat_ofNat_of_lt'` (used `Tensor/Lookup.lean:109,122`);
  `FinHTuple/Fold.lean:47,54` private `List.map_flatMap'`, `List.map_append'` = core `List.map_flatMap`, `List.map_append`
  (unused, as is `List.range_flatMap_rowMajor_outer` :42); `Idx.lean:23-34` four lemmas
  (`eq_of_val_eq`, `val_eq_of_eq`, `val_inj`, `ext`) where `@[ext] structure` + `val_inj` suffice;
  `Sigma.lean:10-48,147-153` the `Unit` ops restate Mathlib's `PUnit` instances. Also, the Nat/UInt64 lemmas land in
  `NumLean.Nat.*`/`NumLean.UInt64.*` while `UInt64.equivFin` is `_root_`. Size: S.
- **V17** Coercion lemma soup on `FinHTuple h(n)` (`FinHTuple/Basic.lean:233-325`). There are three spellings
  (`toNat`, `toFin.val`, `val.toScalar`) and nine simp lemmas between them: `coe_toFin_nat` and `coe_toFin_nat'` are the same,
  and `toNat_eq_val_toScalar` / `coe_eq_toNat` / `coe_eq_val_toScalar` overlap.
  `HTuple/Algebra.lean:388,391` `natCast_eq_toScalar` and `coe_natCast_leaf` are the same statement. Fix: pick one
  simp-normal form (`(i : Nat)`) and delete the rest. Size: S.
- **V18** `HTuple/Order.lean:436-448`: `elementwiseLE_zero_{nat,usize,uint32,uint64}` are per-type copies (the code comment asks "Can
  we state a general theorem…?"). Fix: one lemma `(h : ∀ a : α, 0 ≤ a) → 0 ≤ₑ x`, with four one-line simp
  instances, or a tiny `ZeroLE α` class. Size: S.
- **V19** Restated or `.symm` lemmas:
  - `HTuple/Fold.lean:195` `fold_htuple_outer_inner_eq_prod` is the `.symm` of the rfl lemma at :177.
  - `Prod/Fold.lean:122` `fold_rco_outer_inner_eq_prod` is unused and has a stray `--` and blank lines at 135-137.
  - `TensorScatter.lean:31,120` `tensorScatterAdd_eq_orderedFold` and `tensorScatterContributionSum_eq_finsetSum` are unused restatements of the definitions by rfl.
  - `htupleProdRangeIso` (`HTuple/Fold.lean:263-297`) proves `entries_perm` and `entries_eq` with the same 15-line script; perm follows from eq.
  - The prod cases of `mem_foldHTupleEntries` and `foldHTupleEntries_nodup` (80-124) re-prove `Prod/Fold.lean:45-84`.

  Fix: delete the `.symm` and rfl restatements. Add `RangeIso.mk'` deriving `entries_perm` from `entries_eq` (**cross-slice**:
  `Interfaces/Fold/RangeIso.lean:19-31`). Get the HTuple prod case from the Prod lemmas through the iso. Size: S.

## 4. File layout, dead code, scratch

- **V20** Dead or commented-out code:
  - `Vector/TensorType/CopySlice.lean` is 100% commented out (with `sorry`) and still imported by `Vector.lean:12` and `NumLean.lean:175`. `Vector.lean` imports this dead file but not the live `CopyGather`.
  - `FinHTupleMap.lean:35` `-- todo: remove this` GetElem instance.
  - `FinHTupleMap.lean:312-324,352-358,905-921`: commented-out `cast'`, `simpCast'`, and `ext` with `sorry`.
  - `Lemmas.lean:127` commented `tensorProd_eq_prod`.
  - `HTuple/Basic.lean:114` commented `Mul Profile`.
  - `HTupleMap.lean:29` todo.

  Unused API:
  - `HTuple.zipWith` (Basic:355, an alias twin of `map₂`), `foldMap` (365), `Profile.refines?` (90); `eraseProfile` (541) is used only in Tests.
  - `Fold.finViewZeroHTuple`/`fold_zeroHTuple_eq_fin_foldl` (`FinHTuple/Fold.lean:147-161`) and `Fold.finViewRcoProd`/`fold_rco_prod_eq_fin_foldl` (`Prod/Fold.lean:171-195`) are used only in Tests, and their docstrings promise "a later refinement".
  - The grind attribute `grind_prod_order` (`Prod/OrderInit.lean`, tagged on 8 lemmas) is never consumed by any `grind only`; `get_tensor_elem` is consumed only in `perf/repros`.

  Size: S.
- **V21** `Misc/VerifiedTensor.lean` (160 lines) is scratch. It holds wrapper theorems that restate `Fold.RangeIso.fold_eq`, `RangeEquiv.fold_eq_of_pairwise_commutes`,
  `fold_rco_prod_eq_outer_inner` and `zeroRangeRangeEquivFin` word for word, plus `opaque` placeholder types and four
  `theorem … : True := trivial` placeholders (122,132,142,151). It is imported into the `NumLean` root (`NumLean.lean:300`).
  Fix: delete it and move the plan text to `ai/notes`. Size: S.
- **V22** Tests in library files:
  - `HTuple/RangeNotation.lean:210-296` (~85 lines of `example`/`#guard_msgs`/`#check`).
  - `HTuple/Algebra.lean:826-833`.
  - `Prod/Algebra/Group.lean:58-72` and `Ring.lean:94-100` (instance-diamond `example`s).

  Fix: move them to `Tests/`. Separately, the whole `hr[…]` notation (298 lines) has **no user** outside its own examples, and
  `RangeParts.embed` is computed for "later indexing elaborators" that don't exist. See the owner decision in the summary. Size: S.
- **V23** Generic facts in specific files:
  - `HTuple.numel_*` and `numel_eq_range_card_zero` live in `FinHTuple/Basic.lean:14-29`; they belong in HTuple/Basic.
  - `Fold.fold_layout_ext` (`FinHTuple/Fold.lean:164`, Vector-specific) belongs next to `Layout.map` in `Vector/LayoutMap.lean`. That file in turn defines the container-generic `Tensor.Layout.map/map₂` under `Data/Vector/`.
  - `sqrt_sq_add_sq_le` (`Prod/Algebra/NormedGroup.lean:67`) and `sqrt_sq_add_sq_le_mul` (`NormedRing.lean:22`) are ℝ facts in `NumLean` namespace inside Prod files.
  - `nat_lt_of_mem_zero_div` (`HTuple/Order.lean:653`) is a Nat fact in `HTuple.Range`.
  - The UInt64 lemmas in `Idx.lean:127-165` are generic.
  - `blockComponent_lt` (`Vector/TensorType/CopyGather.lean:11`, root `NumLean`, used by Interfaces/ArrayType) is a Nat fact. Alternatively, express `copyGather` via `finProdFinEquiv` instead of manual `/`,`%` on `Vector K (n*width)` (multi-index rule).

  Size: S.
- **V24** Stale or copy-paste docstrings and sections:
  - `Vector/TensorType.lean:19,32,41,60,95,117`: the same "Copy a **splice** … reference implementation of `TensorType.copySlice`" docstring sits on `swapSlice`, `swapSliceSelf` and the getElem lemmas. `getElem_copySliceSelf` (99) has an unused `{m}` that `set_option linter.unusedVariables false` (`TensorType.lean:13`, `Core.lean:11`) hides.
  - `FinHTupleMap.lean:495`: the `Bijective` docstring is copied from `Injective`. "For very" appears at 591 and 597.
  - `HTupleMap.lean:136,143,155,162`: four docstrings say "`linearize` computes…" about lemmas of `rowMajorMap`/`colMajorMap`.
  - `HTuple/Order.lean:453`: `section Lexocographic` (typo) also wraps the Range-membership section (479-663).
  - Repo root: `ProbeRowMajor.lean` is git-tracked and imports the nonexistent `Tests.FloatArrayTensorBenchmark`.

  Size: S.

## 5. Missing vocabulary

- **V25** `HTuple.inner` (`HTuple/Algebra.lean:486-824`): ten lemmas (`inner_smul_right … inner_map_leaf`, `inner_basisTuple`, …) each
  re-do a structural induction. The missing lemma is `inner_eq_sum : x.inner y = ∑ i : Index p, x.get i • y.get i`
  (`Fintype (Index p)` from `Index.equivFin`); after it most of these become `Finset` one-liners. Size: M.
- **V26** "`⟨i, (HTuple.Range.mem_iff_le_lt.mp hi).2⟩` / `.2` of `mem_iff_le_lt`" is spelled out ~20 times
  (`LayoutMap.lean` 11, `Core.lean` 3, `Lemmas.lean` 3, `TensorScatter.lean:469,480`, …), although
  `FinHTuple.ofEntry` (`FinHTuple/Fold.lean:118`) exists. Fix: use `ofEntry`, and add `lt_of_mem_zero_range`. Size: S.

## 6. Naming

- **V27** `HTuple/Basic.lean:133-146`: the `Profile.tmul` lemmas are named `mul_leaf/mul_unit/mul_prod/leaf_mul`, but there is no `Mul Profile`.
  These names also read like the pointwise `HTuple.mul_leaf/mul_prod` (`Ops.lean:180,184`). Fix: rename to `tmul_leaf`, `tmul_unit`, `tmul_prod`, `leaf_tmul`. Size: S.
- **V28** `HTuple.inner` is not an inner product (no conjugation; it is the `R`-module pairing `∑ idxᵢ • strideᵢ`), and
  it collides with Mathlib's `inner`. Conventional term: `linearCombination` (Mathlib `Fintype.linearCombination`), or `dot`.
  Related: `innerWith`. Size: S (rename).
- **V29** Equivalence and fold naming soup:
  - `FinHTuple.equivFin`, `equivZeroRange`, `zeroRangeEquivFlatFin`, `zeroRangeEquivFin`, `zeroRangeRangeEquivFin` and `finEquivZeroRange` are all in use. "Flat" and "RangeRange" are noise.
  - `card_eq_htuple_card` (states `= ns.numel`) should be `card_eq_numel`.
  - `foldHTuple`, `foldHTupleEntries` and `htupleProdRangeIso` sit in root `NumLean` and mix in snake-case names (`fold_htuple_prod_eq_pair`, `entries_htuple_prod`). Move them into `HTuple.Range` with dot-notation names.
  - `Vector.get_tensorScatterAdd` should be `getElem_tensorScatterAdd`.
  - `FinHTupleMap.linearize` vs `colLinearize` is asymmetric.

  Size: S.

## 7. Lean style

- **V30** Binder soup:
  - `Prod/Fold.lean` repeats the same 6–8 instance binders (`[Membership α (Std.Rco α)] … [LawfulFold (Std.Rco β) β inferInstance]`) on 10 declarations; `HTuple/Fold.lean` does the same on 9.
  - `Vector/TensorAlgebra/{Core,Lemmas,Foldl}.lean`, `TensorType.lean` and `TensorScatter.lean` repeat `{m n : Nat} {r : Rank} {shape : Shape r} (xs : Vector K n) (xmap : Layout shape h(n))` on ~35 declarations.
  - `HTuple/RangeIterator.lean` repeats the 8-binder iterator block 5× (and its Vector copy repeats it again).
  - `HTuple/Basic.lean` re-binds `{α : Type u} {β : Type v}` per declaration.

  Fix: `variable` sections. Also `{K : Type}` (`TensorScatter.lean:44`) and `{X Y : Type}` (`Prod/Algebra/LawfulRNorm.lean:13,44`) are needlessly universe-monomorphic. Size: M (mechanical).

## Summary

- Biggest themes:
  - Duplicated traversal and iterator machinery: HTuple has ×3 traversals, Vector has a copy of the HTuple iterators, and there are two entry models.
  - Hand-proved per-field algebra and Nat-twin APIs (HTuple/Vector algebra, Prod Ring/NormedRing copies, FinHTupleMap `range`/`rangeNat`).
  - Statements that leak models: `entries.toFinset` sums, `Fin numel`+`fromFin` twins, and `by …` bound proofs inside statements.
  - Dead or scratch code in the library root: CopySlice, VerifiedTensor, RangeIteratorSpec, unused `hr[…]` notation, commented `sorry` blocks.
- Size: **M–L** overall. Dead-code removal, renames and Mathlib-duplicate fixes are S. V5/V6/V8/V10/V14 are M each.
- Owner decisions:
  - (a) `Prod/Order.lean:77-80` installs a global **lexicographic** `LE/LT (α × β)`, while Mathlib's componentwise `LE (α × β)` (`Mathlib/Order/Basic.lean:875`) is also in scope. That gives two non-defeq instances everywhere `Data.Prod.Fold` is imported (via HTuple.Fold). Options: drop it and use the explicit `LexOrder` wrapper, as for the HTuple orders; make it `scoped`; or keep it and document the diamond.
  - (b) `Misc/` (CuTe, VerifiedTensor) and `HTuple/RangeNotation`: keep them in the core lib, move them to a separate `lean_lib`/`Experimental`, or delete?
  - (c) Which HTuple loop is canonical? Options: `Fold` instance + `ForInProfile` only (drop `FoldProfile` and the Vector iterator), or promote `FoldProfile` as the `Fold` instance if benchmarks show it faster.

---

# C4 sweep, slice M: `NumLean/Mathlib/`, `NumLean/Rounding/`, `NumLean/Meta/`, `NumLean/Tactic/`

NumLean master @ `fe103be`, read-only, 2026-10-24. Paths are relative to the NumLean root.
"Users" means importers or name references in `NumLean/`, `Tests/`, `Benchmarks/`, not counting the
`NumLean.lean` umbrella. Items already listed in the brief's "do not report" section are left out.

## 4. Dead code, layout, stale text (largest by size, so listed first)

- **M1** Dead SciLean ports in `NumLean/Mathlib/`, with no users in NumLean, Tests or Benchmarks
  (only the umbrella imports them):
  `Calculus.lean` + `Calculus/TDeriv.lean` (541 lines, `HasTDerivAt`, `tderiv`) and the whole
  `FiberedAddTorsor/` (396 lines, used only by TDeriv); `IsContinuousLinearMap.lean` (470 lines,
  `fun x =>L[R]` notation and fun_prop rules, plus a commented-out block at :436 and a stale
  `set_option deprecated.oldSectionVars true` at :93); `AdjointSpace/Calculus.lean` (59 lines,
  three `-- todo: move this`); `AdjointSpace/Submodule.lean` (126 lines, ℂ-only, Loges'
  `submoduleToLp`, which is just `M.comap (WithLp.linearEquiv 2 ℂ (E × F))`).
  `AdjointSpace/Adjoint.lean` (183 lines, `HasAdjoint`, `adjoint`) is used only by
  `Tests/AdjointSpace.lean:119-123`.
  Fix: delete them, or move them back to SciLean. Size: about 1.8k lines (see decision Q1).
- **M2** `Tactic/ApplyRuleSets/` (552 lines, `apply_rulesets`, `register_ruleset`) has no users at
  all: no tactic call, no `register_ruleset`, no test. Fix: delete it (or move it to SciLean). Size:
  6 files.
- **M3** `Meta/ForAll/RcoNat.lean` (327 lines) is the superseded Nat-only backend. `ForAll.lean`
  imports `RcoNative` but not `RcoNat`, and `RcoNative` has its own `instRcoNativeStepNat`.
  Only the umbrella imports `RcoNat`, and there it registers a second set of
  `default_instance` `ForAllIn'`/`LawfulForAllIn'` instances on `Std.Rco Nat`
  (`RcoNat.lean:248-317`, priorities low/100…500) next to the RcoNative ones. That is a latent
  instance clash in any file that imports `NumLean`. Fix: delete it. Also
  `ForAllSimple` (`ForAll/Basic.lean:100-104`) has zero uses: delete.
- **M4** The whole `Meta/ForAll` runtime stack (`Basic`, `HTuple` 168, `RcoNative` 766, the
  `for_all_fast` half of `Notation`, about 1.2k lines) serves only `for_all_fast`. `for_all_fast`
  has 21 uses, all in `Tests/ForAllNotation.lean`, `Benchmarks/Blas1FixedCostBenchmark.lean` and
  `Benchmarks/ShortRowBenchmark.lean`, and none in library code (library code uses `for_all` → `Fold`,
  48 uses). See decision Q2 and M9/M10.
- **M5** Layer inversion: `Mathlib/AdjointSpace/Basic.lean:10-11` imports
  `NumLean.Data.Prod.Algebra.Inner` and `NumLean.Meta.HierarchyGraph`, and it contains a NumLean
  `RNorm` theorem (`toReal_rnorm_prod_eq_norm₂`, :580; see M17). The two inner-product
  instances are also split across layers: `instInnerPi`/`inner_pi_def` live in
  `Mathlib/AdjointSpace/Basic.lean:524-529`, but `instInnerProd`/`inner_prod_def` live in
  `Data/Prod/Algebra/Inner.lean:16-22` (with `[Add K]` there and `[AddCommMonoid K]` here).
  Fix: put both instances side by side, in `Data/Prod/…` and `Data/Pi/…` (both NumLean-owned per
  design rule 4), import those from the AdjointSpace file, move the RNorm theorem out, and drop
  the `@[hierarchy_graph]` dependency or move the tag to the NumLean side. **cross-slice**
  (Data/Prod).
- **M6** There are three "Rounding" trees: `NumLean/Rounding/` (the example algorithms
  `linearInterp`, `logSumExp`, `softmax`), `NumLean/Mathlib/Rounding/` (the real-analysis model) and
  `NumLean/Interfaces/Rounding/`. The algorithms live in namespace `NumLean.Rounding`, next to the
  model's `gamma` and `SumTree`. Fix: rename `NumLean/Rounding/` to `NumLean/Algorithms/` (or
  `Examples/`) and put the defs in the `Tensor` namespace (see M24).
- **M7** Misplaced lemmas:
  `SumTree.All_sequential` (`Mathlib/Rounding/Loop.lean:26`) belongs in `SumOrders.lean` next to
  `sequential`;
  `eq_zero_or_two_zpow_le_abs_of_lattice` (`DoubleWord.lean:313`) is a generic lattice fact that
  belongs in `BinaryFormat.lean` next to `abs_sub_le_of_lattice`;
  `cellIndex_eq_clamp_floor` (`Rounding/LinearInterp.lean:53`) is a generic `ROps`/`LawfulRoundingROps`
  fact sitting in an example file, so move it to `Interfaces/Rounding/ROps.lean` (**cross-slice**).
- **M8** Stale or scratch text:
  `Meta/RewriteBy.lean` is in `namespace SciLean` (:26), has `-- import Mathlib` (:24) and the typo
  "expreesion" (:41), and its `rewriteByConv` (:55) is unused; `rewrite_by` itself is used only by
  `Meta/Deriving/Algebra.lean`, and `deriving AddGroupOps, GroupOps` only by
  `Tests/AlgebraDeriving.lean`.
  `Tactic/TBounds.lean:7-11` has the module doc "Discusting AI generated tactic … effectivelly" and
  `import Mathlib.Tactic` (the whole tactic library) for a Nat tactic.
  `Meta/ForAll/Notation.lean:62-65` has a commented-out unexpander.
  `Meta/Visualize/Basic.lean:33-35` `Visualize.str`/`obj` are unused aliases of
  `Json.str`/`Json.mkObj`, as are `Visualizer.toRpc`/`javascriptFor` (:39-47) and
  `abbrev HighRankLayoutVis` (`Visualizers.lean:284`).
  `generateHierarchyGraph`/`generateHierarchyGraphJson` (`HierarchyGraph.lean:235,277`) are unused
  wrappers of the `…WithTags` versions.

## 3. Duplicates

- **M9** `Meta/ForAll/RcoNative.lean` and `Interfaces/Fold/RcoNative.lean` (766 + 483 lines) are
  near-verbatim copies in two namespaces (`NumLean.Meta.ForAll` and `NumLean`). Both contain the
  `RcoNativeStep` class, `rcoNativeEntriesFrom`/`rcoNativeEntries`, `UInt64/USize.toNat_add_one_of_lt`,
  the four `instRcoNativeStep{Nat,Int,UInt64,USize}`, the `_ge/_nodup/_mem` proofs for Nat/Int/UInt64,
  and `instLawfulRcoNativeStep*`. As a result, `NumLean.RcoNativeStep` and
  `NumLean.Meta.ForAll.RcoNativeStep` both exist.
  Fix: keep one copy (Interfaces/Fold) and build the `ForAllIn'` loops on it, or retire
  `for_all_fast` (Q2). Size: about 450 lines. **cross-slice** (Interfaces/Fold).
- **M10** `Meta/ForAll/Notation.lean`: the `for_all` and `for_all_fast` elaborators
  (`elabDoForAll` :143-215 and `elabDoForAllFast` :218-293, plus the control-info and macro_rules
  pairs at :66-141) differ only in the keyword, the error strings and the target constant
  (`NumLean.Fold.fold` vs `ForAllIn'.forAllIn'`; `diff` shows 20 changed lines out of 75). Fix: one
  elaborator parameterised by keyword and target constant. Size: about 140 lines.
- **M11** Per-type copies of the enumeration proofs: in each RcoNative file there are three
  copies of `rcoNativeEntriesFrom_{nat,int,uint64}_{ge,nodup,mem}` (Meta :471-690,
  Fold :204-450) and three identical `instLawfulRcoNativeStep{Nat,Int,UInt64}` bodies (Meta
  :693-764, 22 lines each). USize has no Lawful instance in either file. Core already has this:
  `Std.Rco.toList`, `Std.Rco.nodup_toList`, `Std.Rco.mem_toList_iff_mem` for every
  `UpwardEnumerable`+`LawfulUpwardEnumerable` type (Nat, Int, UInt64, USize;
  `Init/Data/Range/Polymorphic/Lemmas.lean:966-990`).
  Fix: state `rcoNativeEntries xs = xs.toList.attach`-style (or prove it once generically from a
  successor law `i < next i ∧ ∀ j, i < j → next i ≤ j`, added to `RcoNativeStep`) and get nodup/mem
  from core. Then a single generic `LawfulRcoNativeStep` instance replaces the per-type ones.
  Size: about 400 lines across both files. **cross-slice** (Interfaces/Fold).
- **M12** Arity copies `…MProd{2,3,4,5,6}Loop`, `…_eq_foldl` and the two instances per arity appear
  in `RcoNative.lean:108-385` and `RcoNat.lean:92-327`, about 5 × 4 near-identical blocks each.
  Fix: if the arity specialisation is needed for codegen, generate the blocks with a macro and prove
  `_eq_foldl` once against a generic tuple fold. Otherwise drop them. Size: about 280 lines
  (RcoNative) + RcoNat (M3).
- **M13** `SumTree.sumLeaves` (`Mathlib/Rounding/SumTree.lean:36`) is `SumTree.eval` at `R := ℝ`
  (same recursion, `[Add ℝ]`). `sumLeaves_sub` (:161, list induction) is `List.sum_map_sub` after
  `sumLeaves_eq`. Fix: delete `sumLeaves` and write `t.eval g`; `eval_error_le` then reads
  `|toReal (t.eval f) - t.eval (toReal ∘ f)| ≤ γ_d * t.eval (|toReal ∘ f|)`. Size: about 6 lemmas, 3
  files (`Loop.lean:93-111`, `Tests/Rounding.lean`).
- **M14** Lemmas Mathlib already has:
  `Int.floor_intCast_div_natCast` (`Mathlib/Data/Int/Floor.lean:19`) is
  `by rw [Int.floor_div_natCast, Int.floor_intCast]` (Mathlib
  `Algebra/Order/Floor/Ring.lean:293`, any linearly ordered floor field). Its docstring claim
  "Mathlib has it for ℚ only" is false. Drop the lemma or make it a one-line `simp` lemma
  with a corrected doc.
  `private abs_add_add_le` (`Mathlib/Rounding/DoubleWord.lean:102`) is Mathlib's `abs_add_three`
  (already used in `Rounding/LinearInterp.lean:121`).
  `realAtan2 y x` (`Mathlib/Analysis/SpecialFunctions/Reference.lean:198`) is `Complex.arg ⟨x, y⟩`
  (same range `(-π, π]`, `arg 0 = 0`). Prove `realAtan2 y x = Complex.arg ⟨x, y⟩`, or define it so,
  and the `of_pos`/`of_neg_*` lemmas follow from Mathlib's `arg` API.
- **M15** Copy-paste inside proofs:
  `Mathlib/Analysis/LinearInterp.lean:239-247` and `:252-260` repeat the same 9-line cell calc
  (`|f k + (s-k)Δ - (f k + (σ-k)Δ)| = (s-σ)|Δ| ≤ L(s-σ)`). Extract it as
  `abs_linearInterp_sub_le_of_mem_cell`.
  `Mathlib/Analysis/SpecialFunctions/ExpLog.lean:79-83` and `:126-130` prove
  `exp (u a) - 1 ≤ u a exp (u a)` twice. Extract it as `Real.exp_sub_one_le_mul_exp` (`0 ≤ x`; Mathlib has
  no such name).
- **M16** `Meta/HierarchyGraph.lean:238-281` hand-writes a JSON encoder (`classNodeJson`,
  `instanceEdgeJson`, `hierarchyGraphJson`, …) for structures that already `deriving ToJson`. The
  `Visualizer` instance (:291) uses `Lean.toJson graph`, while `#visualize_hierarchy_graph` (:319) and
  `#hierarchy_graph_json` use the hand-written one. The two already differ: `priority?` is a string
  in one and a number in the other. Fix: delete the hand-written encoder and use `toJson`
  everywhere. Size: about 45 lines.
  Same pattern in `Meta/Visualize/Basic.lean:23-27`: `javascript` and `javascriptMeta` are two
  `include_str` of the same file, each with its own `/* numlean-visualize-v50 */` tag. Use one
  definition and one version constant.
- **M17** `toReal_rnorm_prod_eq_norm₂` (`Mathlib/AdjointSpace/Basic.lean:580`) threads the
  `LawfulRNormInner` law as hypotheses `hA hB : ∀ a, toReal (rnorm a)^2 = re ⟪a,a⟫` (principle 1),
  and it repeats the proof of the Prod `LawfulRNormInner` instance
  (`Data/Prod/Algebra/LawfulRNorm.lean:48-52`). It is used only in `Tests/AdjointSpace.lean:142-147`.
  Fix: delete it and have the tests use `LawfulRNormInner.rnorm_eq_norm₂`. The same hypothesis
  pattern is in `toReal_rnorm_prod_sq` (`Data/Prod/Algebra/Inner.lean:24`). **cross-slice**.
- **M18** AdjointSpace near-duplicates: `real_inner_self_nonneg'` (`Basic.lean:392`, a `re` on ℝ)
  is `AdjointSpace.re_inner_nonneg`; `ofLp_inner_left`/`fromL2_inner_left` and
  `toLp_inner_left`/`toL2_inner_left` (:256-264) are rfl-twins. Of the 17 primed `inner_*'` lemmas,
  only `inner_conj_symm'`, `inner_smul_left'`, `inner_add_left'`, `real_inner_comm'`,
  `isBoundedBilinearMap_inner'` have users, and only in Tests or the dead M1 files. Fix: keep a
  minimal API (see M23 for names) and delete the rest. Size: about 15 lemmas.
- **M19** `Meta/ExposedProxyType.lean` (188 lines) is a fork of Mathlib's
  `ProxyType.ensureProxyEquiv` that only adds `forceExpose` and the single-constructor fast path.
  This is fine as a stop-gap, but mark it as such in the doc ("delete when Mathlib's version exposes
  under the module system") so it does not drift silently.
- **M20** `FiberedAddTorsor/MProd.lean` copies the `Prod` instance (`Prod.lean`) field by field. This
  is moot if M1 deletes it; otherwise transport the instance along `MProd ≃ Prod`.

## 2. Readable statements

- **M21** `Rounding/LogSumExp.lean`: the public bounds spell everything out.
  `logSumExpNaive_error_le` (:196-209) and `softmaxNaive_error_le` (:239-257) have 8-12-line
  conclusions. Across the file, `Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n`
  appears 21 times, `∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry)` 10 times, and the
  shifted bounds (:736-835) repeat `ElementaryFnAccuracy.ulpBudget R ElementaryFn.log * unitRoundoff R`.
  The private `sumExp_facts` already introduces `let S ŝ M`.
  Fix: statements with `let S := Real.logSumExp …` / `θ` / `D` / `M` / `b'`, the docstring's
  notation made real, plus the vocabulary of M26. Size: 8 theorems. (This file was not in the
  PR #5 sweep's B2 list.)
- **M22** `Tensor R (Fin n)` instead of `R^[n]` appears in all 15 signatures of `Rounding/LogSumExp.lean`
  and `Rounding/LinearInterp.lean`. The module docs already say `R^[n]`. `LinearInterp` repeats
  `(fun j : Fin (n + 1) => toReal f[j])` 5 times (:70,128,155,159,164); use `toRealVec f` (it exists,
  `Data/Tensor/Algebra/ToRn.lean:235`). Same for `toReal x[i]` sums in LogSumExp.
- **M23** `foldl_max_spec` (`Mathlib/Rounding/Loop.lean:230`) is a 4-way conjunction with
  `Fin.foldl n (fun m i => mx m (y i)) m₀` written out 5 times. Fix: `let m := …` in the statement,
  or split it into `isFinite_foldl_max`, `le_foldl_max`, `foldl_max_mem`.

## 5. Missing vocabulary

- **M24** Real reference functions for the example algorithms: `Real.logSumExp (v : ι → ℝ) :=
  log (∑ i, exp (v i))` and `Real.softmax v i := exp (v i) / ∑ j, exp (v j)`, with
  `Real.log_sum_exp_shift` (`ExpLog.lean:95`) restated as `logSumExp (v - c) = logSumExp v - c`.
  Every LogSumExp statement then compares `toReal (logSumExp x)` with `Real.logSumExp (toRealVec x)`.
- **M25** A `Fin.foldl` form of the loop lemmas: LogSumExp rewrites
  `Fin.foldl_eq_finRange_foldl` 8 times and converts list sums with an ad-hoc
  `hSum : ((List.finRange _).map f).sum = ∑ i, f i` 5 times (for example :486-488). Fix: a
  `foldl_zero_add_error_le_of_approx` variant over `Fin.foldl n (fun s i => s + h i) 0` with `∑ i`
  sums, in `Loop.lean`. Possibly also needed by the kernels in Interfaces/Rounding (**cross-slice**,
  unchecked).

## 6. Naming

- **M26** User-facing algorithms are in the wrong namespace: `NumLean.Rounding.linearInterp`,
  `Rounding.logSumExp`, `Rounding.softmax`, `Rounding.sumExp`, `Rounding.sumExpSub`
  (`Rounding/*.lean`). They are tensor operations, so put them in `NumLean.Tensor` (`x.softmax`,
  `f.linearInterp s`). "Rounding" is the proof layer, not the operation.
- **M27** AdjointSpace lemmas sit in the root `NumLean` namespace with primes:
  `NumLean.inner_add_left'`, `NumLean.Continuous.inner'`, `NumLean.ContDiffAt.inner'`,
  `NumLean.HasFDerivAt.inner'` (`Mathlib/AdjointSpace/Basic.lean:304-412`, `Calculus.lean:30-57`).
  Dot notation `hf.inner'` does not reach `NumLean.HasFDerivAt.inner'`, and the primes are history
  marks. Fix: put them in `NumLean.AdjointSpace` without primes (`AdjointSpace.inner_add_left`).
- **M28** Runtime loop classes in a `Meta` namespace: `NumLean.Meta.ForAll.ForAllIn'`,
  `LawfulForAllIn'`, `RcoNativeStep`, `ForAllInProfile` are runtime and lawful-iteration classes,
  not metaprograms. If they survive Q2, move them next to `Fold` (`NumLean/Interfaces/Fold`); only
  the `do`-notation elaborator belongs in `Meta/`.
- **M29** Loop lemma names: `foldl_zero_add_mul_error_le` (`Loop.lean:131`) is the `dotLoop` bound,
  so call it `dotLoop_error_le`. `SumTree.All_sequential` should be `all_sequential`.
  `realCbrt.pow_three_cbrt` (`Reference.lean:280`) states `realCbrt (x ^ 3) = x`, so the name is
  reversed (`cbrt_pow_three`). The lowercase-namespace style `realAtan2.of_pos`,
  `complexSqrt.mul_self` should be `realAtan2_of_pos` and so on (see Q3).

## 7. Lean style

- **M30** `structure HasAdjoint (f : E → F) (f' : F → E) where adjoint_inner_left …`
  (`AdjointSpace/Adjoint.lean:44`) is not declared `: Prop`, so it is data, unlike Mathlib's
  `IsLinearMap`. Moot if M1 removes the file.
- **M31** `Tactic/TBounds.lean:19-48`: `row_lt`/`row3_lt`/`row4_lt` and the `…_next_le` lemmas are
  hand-unrolled per rank, and `tboundsCore` (:100-160) builds every pair, triple and quadruple of
  hypotheses (O(h⁴·n) asserted facts). This is a known performance and design smell (gap N14
  touched it). The lemmas could be one statement over a `List` of (index, extent) pairs, which
  matches the multi-index rule. Low priority; listed for completeness.

---

Summary
- Themes: about 2.3k lines of dead SciLean ports in `Mathlib/` and `Tactic/` (TDeriv, FiberedAddTorsor, IsContinuousLinearMap, AdjointSpace extras, ApplyRuleSets, RcoNat); `Meta/ForAll` duplicates `Interfaces/Fold` (RcoNative ×2, per-type proofs ×3, elaborators ×2, and core's `Std.Rco.toList` lemmas cover the rest); LogSumExp statements need `let`-names, `R^[n]` and `Real.logSumExp`; a few Mathlib duplicates (`Int.floor_div_natCast`, `abs_add_three`, `Complex.arg`).
- Size: M for the deletions (mechanical), M for the ForAll/Fold merge, S for the rest.
- Decisions: Q1, delete the M1/M2 SciLean ports or move them back to SciLean (keep only `AdjointSpace/Basic`)? Q2, retire `for_all_fast` (fold it into `for_all`/`Fold` and delete the `Meta/ForAll` runtime stack) or keep it as a fast path built on the Interfaces/Fold `RcoNativeStep`? Q3, rename `realAtan2/realCbrt/realRound/complexSqrt` to `Real.atan2/Real.cbrt/…/Complex.sqrt` (Mathlib-style, but risks clashing with future Mathlib names) or keep the `real…` prefix?
