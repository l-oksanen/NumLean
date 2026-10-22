# Rounding: finite-precision guarantees in NumLean, out of the box (2026-10-21)

Owner decisions of 2026-10-20/21 (Tomáš). This note is the brief for every step; read it fully
before touching code, together with `NumLean/Interfaces/README.md` and the design rules of
`ai/notes/storage_plan.md`, `ai/notes/hierarchy_cleanup_plan.md` and
`ai/notes/vector_space_ops_plan.md`, which still hold except where this note says otherwise.
Never `lake update`, never `lake clean`, never build Mathlib (it is cached).

**Starts after the storage plan is merged** (merged 2026-10-21 as `9d3345a`) (kernel bodies on `Buffer`/`Tensor` are the target
of Phase 4).

## Why

People ask what NumLean guarantees in finite precision. The answer this plan builds: a-priori
rounding-error bounds, stated on the native `Float`/`Float32` that NumLean runs, at zero run-time
cost. Every bound has the form `|computed - exact| ≤ C(data, n) u + C'(data, n) η` with explicit
constants, so running the same program in higher precision provably converges to the exact
(`ℝ`) answer; the `ℝ` instance (`u = η = 0`) is that limit.

All mathematics already exists and is proved (no `sorry`, standard axioms only) in the
standalone prototype `~/Documents/LeanRounding` at commit `1d7c43f` (toolchain v4.34.1, Mathlib
as NumLean). This plan **ports** it into NumLean; it does not redesign the mathematics. Keep the
proofs; adapt names, namespaces (`NumLean`), and the interfaces (`ElemOps` → `ROps`/`RCOps`).
Prototype map (source → target) is in each phase; the complete module map is `### Prototype module map`
in Phase 6. The prototype directory is deleted by the owner after Phase 6 (decision of 2026-10-22):
nothing in it is edited and it gets no README pointing to NumLean.

## Design rules (fixed)

1. **Which Float facts are allowed** (revised 2026-10-21; supersedes "NumLean proves nothing about
   floating-point arithmetic"): a fact about `Float`, `Float32`, `Complex64`, `Complex32` or their
   tensors is allowed iff it holds for every IEEE-conforming evaluation, whatever the order and
   with or without FMA. Allowed: rounding-error bounds against `toReal` that hold for any
   summation tree; exactness of `neg`, `abs`, `max`/`min`, comparisons, `floor`/`ceil`/`round`,
   `0 + a`; NaN/finiteness protection. Not allowed: algebraic identities that pin the evaluation
   (associativity, distributivity, `axpy a x y = a * x + y`, `Lawful*` arithmetic instances,
   `rfl` spec lemmas). Exact algebra stays at `ℝ`/`ℂ`.
2. **A-priori bounds only.** Nothing in this plan changes run-time behaviour or adds run-time
   work, except the `floor`/`ceil`/`round` refactor (Phase 3), which must be at least as fast as
   today (benchmark, rule 7).
3. **The standard model is an interface**, in `NumLean/Interfaces/Rounding/`, as laws on the
   existing operation classes (`Lawful*` naming, `NumLean/Interfaces/README.md`):
   * `ToReal R` (data class, decided 2026-10-21): `toReal : R → ℝ`, the exact real number a
     value represents (`0` for NaN and ±∞). Noncomputable, so it cannot be a field of `ROps` (the `Float` instance
     would become noncomputable). **It is a parameter, not a parent**: law classes take
     `[ToReal R]` (Mathlib's mixin pattern) and do not `extends` it, because both the exact laws
     and the rounding laws use the same `toReal` and `ℝ` has both; with `extends`, `ℝ` would get
     two `ToReal` paths (a diamond). Phase 2 also moves the exact hierarchy onto it.
   * `LawfulRoundingROps R [ROps R] [ToReal R] : Prop` — laws only;
     `unitRoundoff R := toReal machinePrec / 2`, `underflowBound R := toReal minSubnormal / 2`
     (`minSubnormal : R` a new computable `ROps` constant, NumPy `finfo.smallest_subnormal`, `0` at
     `ℝ`), finiteness is `ROps.isFinite x = true`;
     `|fl(a ∘ b) - a ∘ b| ≤ u |a ∘ b|` for `+ -` (no `η`), `+ η` for `* /`; `sqrt` (`u √x + η`);
     exact `neg`, `abs`, `max`, `min`, `≤`, `<`, `floor`, `ceil`, `round`, `0 + a`, `toReal 0 = 0`;
     literals (`OfScientific`) correctly rounded; `pi` within `u π`; non-finite values propagate
     through `+ - *`; `toReal machinePrec = 2u`; `IsFinite x ↔ isFinite x = true`.
     (Prototype: `RoundingModel` + `RoundingModelZero` + `RoundingModelBasic`.)
     Since review round 1 finiteness is the `Prop` `ROps.IsFinite x`, not `isFinite x = true`; `LawfulRoundingROps` has the one field `isRoundingModel`. (superseded by review round 1)
   * `LawfulRoundingRCOps K` — complex scalars through their real and imaginary parts.
   * `ElementaryFnAccuracy R` (was `RoundingElemBudget`; tier 3, an **assumption**, no instance for `Float`/`Float32`):
     each transcendental `f` of `ROps` (exp, exp2, log, log2, log10, pow, sin, cos, tan, asin,
     acos, atan, atan2, sinh, cosh, tanh, asinh, acosh, atanh, cbrt) is within
     `ulpBudget f · u · |f x| + η` of the Mathlib function (a `k`-ulp libm gives `ulpBudget = 2k`).
     Core makes these opaque libm calls, so theorems take `[ElementaryFnAccuracy Float]` as a
     hypothesis. `ℝ` is an instance with budget `0`.
   * `LawfulRoundingTensorRingOps` (Phase 4, done) — the kernel bounds as laws, for real scalars;
     `LawfulRoundingComplexTensorRingOps` for complex scalars (norm form).
4. **`floor`, `ceil`, `round : R → R`** (decided 2026-10-21; today they are `R → Int`): NumPy/C
   semantics, exact for every finite value (`toReal (floor x) = ⌊toReal x⌋`), NaN/±∞ pass through;
   at `ℝ` they are `⌊x⌋`, `⌈x⌉`, round-half-away-from-zero, as reals. Interpolation gets a clamped
   index field `cellIndex : R → (n : Nat) → Fin (n + 1)` (law `cellIndex_eq`:
   `↑↑(cellIndex x n) = max 0 (min ⌊toReal x⌋ n)`; NaN and `-∞` give `0`, `+∞` gives `n`), and
   there are an exact `floorInt : R → Int` off the hot path (`0` on NaN/±∞, law `floorInt_eq`) and
   `minSubnormal : R` (`0` at `ℝ`). Laws: `toReal_floor`/`toReal_ceil`/`toReal_round`, the last
   through `NumLean.realRound`. This also fixes `Float32` floor saturating at `±2³¹` (`toInt32`).
5. **Order-independence is what makes the native kernels covered.** Every summation bound holds
   for any summation tree (any binary tree with `n` leaves has depth `≤ n - 1`), so the bounds
   proved for the Lean bodies also hold for the blocked/vectorized C kernels, provided the C code
   has no FMA contraction: keep `-ffp-contract=off` on every C file and add a comment saying the
   rounding theorems depend on it.
6. **Trust statement** (README): proofs are about Lean core's logical model `Float.Model`; the
   compiled code calls the C operators, which Lean already trusts to match the model. The tier-3
   functions are assumptions. Nothing else is trusted; no axioms.
7. **Benchmarks** (as in the storage plan): any change on a run-time path (only `floor`/`ceil`/
   `round` here) needs paired before/after numbers recorded in this note. Accumulate in `Int64` or
   `Float` in benchmark loops: Lean's small `Int` is only 32-bit, and a bignum accumulator
   dominated the first prototype measurements.

## Names (audit of 2026-10-21; confirmed by Tomáš the same day)

Prototype names were chosen for a standalone library; in NumLean they must follow the
convention of `Interfaces/Algebra/README.md` (since Phase 2: operations `*Ops`, the map `ToReal R`,
laws `Lawful*Ops`, Prop only; there is no `LawfulData*` layer any more), avoid
generic names at the `NumLean` level, and reuse what `ROps` already has.

**Interfaces** (`NumLean/Interfaces/Rounding/`)

| prototype | NumLean | why |
|---|---|---|
| `RoundingModel` + `RoundingModelZero` + `RoundingModelBasic` | `ToReal R` (data: `toReal`) + `LawfulRoundingROps R [ROps R] [ToReal R] : Prop` | `toReal` is noncomputable, so not in `ROps`; a parameter, not a parent, so the exact laws and the rounding laws share one `toReal` without a diamond |
| field `toReal` | `toReal`, from the class `ToReal R` (decided 2026-10-21) | Lean's `ToString`/`toString` pattern and Mathlib's `ENNReal.toReal`/`EReal.toReal` (which also send non-finite values to `0`); replaces today's `ROps.toReal`, so its 41 uses keep reading the same |
| field `IsFinite` | none: `ROps.isFinite x = true` | `ROps` already has `isFinite : R → Bool`; drops `Decide.lean` (superseded by review round 1) |
| field `u` | none: `unitRoundoff R := toReal machinePrec / 2` (a definition) | `ROps.machinePrec` is the machine epsilon already; no second constant |
| field `η` | none: **new computable `ROps` constant `minSubnormal : R`** (NumPy `finfo.smallest_subnormal`; `0` for `ℝ`), `underflowBound R := toReal minSubnormal / 2` | computable constants belong in `ROps`, like `machinePrec`; useful to users too |
| `RoundingModelElem`, `budget`, `UnaryFn`/`BinaryFn` | `ElementaryFnAccuracy R`, `ulpBudget`, `ElementaryFn` / `ElementaryFn₂` | "elementary functions" is the libm/IEEE term; says it is about accuracy; no `Lawful` prefix because it is an assumption with no `Float` instance |
| `ElemOps` | none: `ROps` | the mirror disappears |
| `Cx`, `toC`, `IsFin` | `RCOps K` with `re`/`im`; `toComplex`; `isFinite (re z) ∧ isFinite (im z)` | reuse `RCOps` |
| — | `LawfulRoundingRCOps K`, `LawfulRoundingTensorRingOps` | Prop-only: `toComplex z` is defined from `toReal` of `re`/`im` |

**Law and theorem names**: `*_error_le` for every `|computed - exact| ≤ bound` statement
(`add_error_le`, `tensorDot_error_le`, `tensorGemv_error_le`, `logSumExp_error_le`), `*_backward`
for backward forms (`tensorDot_backward`), `*_exact` for exactness (`floor_exact`, `neg_exact`,
`zero_add_exact`), `lt_iff_toReal_lt` (mirrors `LawfulROps.lt_iff_toReal_lt`),
`toReal_add_eq_mul_one_add` for the `(1 + δ)` forms. Drop the prototype's `_err`, `_spec`,
`_core`, `_rel` suffixes: `_rel` versions become the main ones, the uniform-`ε` versions get the
suffix `_of_huge_spread` (or are dropped).

**Toolkit** (`NumLean/Mathlib/Rounding/`, namespace `NumLean.Rounding`)

| prototype | NumLean | why |
|---|---|---|
| `gamma` | `Rounding.gamma` (notation `γ[n]` optional) | `gamma` alone clashes with the Gamma function |
| `SumTree`, `eval`, `sumBy`, `depth`, `size` | `Rounding.SumTree`, `eval`, `sumLeaves`, `depth`, `numLeaves` | `sumBy` is vague |
| `leftComb`, `halving` | `SumTree.sequential`, `SumTree.pairwise` | name the summation order |
| `approx_err`, `add_approx`, `mul_approx`, `affine_approx` | `SumTree.eval_error_le_of_approx`, `add_error_le_of_approx`, `mul_error_le_of_approx`, `affine_error_le_of_approx` | consistent `_error_le` |
| `backward_of_forward` | `exists_backward_of_forward` | it is an existence statement |
| `exp_perturb`, `exp_perturb_rel` | `exp_sub_exp_le_of_perturb`, `exp_sub_exp_le_mul_of_perturb` | say what is bounded |

**IEEE internals** (`NumLean/Data/Scalars/IEEE/`): extend core's namespaces so they can be
upstreamed: `UnpackedFloat.toReal` (prototype `val`), `UnpackedFloat.IsCanonical spec`
(`Canonical`), `ExtendedMantissa.Approximates em w` (`EMValid`), `UnpackedFloat.FitsExponentRange`
(`NoOverflow`), `UnpackedFloat.Sign.toReal` (`signVal`); `IsNum` is dropped for core's
`isFinite = true`; `sgnInt` is dropped for `Sign.apply`; `finish`, `stage2`, `float_pow10`,
`pow10_bound`, `eta_aux`, `two63` become `private`. Theorems in core style:
`roundWithAccuracy_isCanonical`, `abs_toReal_roundWithAccuracy_sub_le`, `toReal_add_error_le`, ….

**Error constants of algorithms**: no free-floating `thetaExp`, `dExp`, `epsShift`, `thetaShift`,
`thetaShiftRel`, `rhoShift`, `dotUnderflow`; put them in the algorithm's namespace with what they
measure: `LogSumExp.termError`, `LogSumExp.sumRelError`, `LogSumExp.shiftPerturbation`,
`tensorDot.underflowError` (or inline the expression in the statement when it is short). (superseded by review round 1)

**Algorithms and helpers**: `lseShift`/`softmaxShift` → `logSumExp`/`softmax` (the stable ones are
the default); `lse`/`softmax` (naive) → `logSumExpNaive`/`softmaxNaive` in examples only;
`vmax` → the tensor max reduction NumLean provides (add one if missing); `rvec`/`rmat` → the
existing transfer (`euclideanEquiv`, `matrixEquiv`) composed with `toReal`; `sciVal` →
`scientificValue`; `floorU`/`ceilU`/`roundU` → the model bodies of `ROps.floor`/`ceil`/`round`;
`floorInt`/`ceilInt`/`roundInt` keep their names; `cellIndex` for the interpolation index.

## Phase 1: Error-analysis toolkit and the `Float.Model` proofs [done]

- Pure `ℝ` toolkit (no NumLean types) under `NumLean/Mathlib/Rounding/`:
  `Gamma` (γₙ, `gamma_succ`, `gamma_add_two`, `gamma_add_le`), `SumTree` (`eval_err`),
  `SumOrders` (left-to-right, pairwise), `Approx` (`add_approx`, `mul_approx`, `approx_err`), the
  real lemmas from `Matrix.lean` (`backward_of_forward`, `euclid_norm_le_of_abs_le`),
  `Complex.lean` (`cnorm_le`, `abs_add_abs_le_cnorm`), `BLAS.lean` (`sqrt_perturb`,
  `abs_sqrt_sub_sqrt_*`), `Softmax*.lean` (`abs_log_sub_log_le`, `exp_perturb`,
  `exp_perturb_rel`, `log_sum_exp_shift`).
  These are stated over an abstract rounding model, which lives here too (`Model.lean`, decided
  below); the toolkit does not depend on `Tensor` or any NumLean module. Done: `Model`, `Gamma`,
  `SumTree`, `SumOrders`, `Approx`, `Backward`, `Norm`, `Sqrt`, `ExpLog` (aggregate
  `NumLean/Mathlib/Rounding.lean`); the Mathlib-equivalent check was done only for the `sqrt`
  lemmas (none found).
- `Float.Model` proofs under `NumLean/Data/Scalars/IEEE/` (prototype `LeanRounding/IEEE/*`,
  generic in `Format`, so they serve `Float` and `Float32`): `Mantissa` (round/sticky validity,
  round-to-nearest-even ≤ ½), `Round` (`roundWithAccuracy` canonical and within ½ ulp, exact case,
  `half_ulp_le*`), `Pack` (unpack canonical, pack/unpack round trip, overflow → ∞,
  `noOverflow_of_unpack`, `unpack_pack_resign`), `Ops` (add/sub/mul/div/neg, `round`/`normalize`),
  `Compare`, `Sqrt`, `OfScientific` (+ `round_exact`, `ofNat_exact`, `mul/div_finite_err`).
  **Dedupe with the storage plan's Phase 1 bit lemmas** (`Data/Scalars/Float64/Bits.lean`,
  `Float.ofBits (Float.toBits x) = x`): use one set of pack/unpack lemmas.
  Arrangement (s9): `Float64/Bits.lean` stays `Init`-only and keeps pack-then-unpack
  (`pack_unpack`, `toNat_one_append`); `IEEE/Pack.lean` imports it and adds unpack-then-pack,
  reusing `toNat_one_append`.
  Done: `Mantissa`, `Round`, `Pack`, `Ops`, `Compare`, `Sqrt`, `OfScientific` (aggregate
  `NumLean/Data/Scalars/IEEE.lean`), all generic in `Format`. `Float64/Bits.lean` changed only in
  a docstring.

Planner decision (2026-10-21): the toolkit is stated against the hypothesis structure
`NumLean.Rounding.IsRoundingModel toReal IsFinite u η` (no data, no class, no NumLean types).
Phase 3 proves `IsRoundingModel (toReal : R → ℝ) ROps.IsFinite
(unitRoundoff R) (underflowBound R)` from `LawfulRoundingROps` and applies the toolkit lemmas to
it. The prototype's `RoundingModelZero` laws (`toReal 0 = 0` and the exactness of `0 + a`) are fields of
`IsRoundingModel`, not hypotheses of the kernel lemmas.

Shape of the IEEE bounds, for Phase 3 (instantiating `IsRoundingModel` for `Float`/`Float32`):
the relative constant is `u = 2 ^ (-mantissaBits)` and the absolute one is
`η = 2 ^ minExponent / 2`. `toReal_{add,sub}_error_le` are relative (`≤ u |exact|`, no `η`);
`toReal_{mul,div,sqrt}_error_le`, the `*_finite_*` bounds and `toReal_ofScientific_error_le` add `η`.
Hypotheses, by group:
(a) `toReal_{add,sub,mul,sqrt}_error_le` take canonical operands (`IsCanonical`, from
`unpack_isCanonical`) and a finite result (`isFinite_of_isFinite_*` gives finiteness of the
operands back); `toReal_div_error_le` also takes finite `x` and `y`.
(b) `toReal_mul_finite_error_le` and `toReal_div_finite_error_le` are stated directly on
`.finite s m e hm` operands with `0 < m₁`, `0 < m₂`, no canonicity or finiteness hypothesis;
`mul_finite` also takes `he : e₁ + e₂ ≤ spec.targetExponent (totalExponent (m₁ * m₂) (e₁ + e₂))`.
(c) `toReal_ofScientific_error_le` has no float operands: it takes the prototype's `hη` and a
finite result.
(d) `toReal_neg` takes nothing (no canonicity).
`round_spec`-style conjunctions, `stage2`, `finish`, `roundWithAccuracy_spec` and the small
`Pack` helpers (`allOnes_ne_zero`, `zero_ne_allOnes`, `packedNaN_mantissa_ne_zero`) are private: a
later phase that needs one makes it public instead of re-proving it.

Status: Phase 1 done (2026-10-21). `Tests/Audit.lean` guards `SumTree.eval_error_le`,
`gamma_add_le`, `toReal_add_error_le` and `toReal_ofScientific_error_le`.

Name map, prototype (`LeanRounding`) → NumLean, for porting Phases 3–5. Toolkit names are in
`NumLean.Rounding` (`NumLean/Mathlib/Rounding/`) and take `hR : IsRoundingModel toReal IsFinite u η`
explicitly; `u R`/`η R` become `u`/`η`; `isFinite_add`, `add_err`, `mul_err`, … become
`hR.isFinite_add`, `hR.add_error_le`, `hR.mul_error_le`, …

| Prototype | NumLean |
|---|---|
| `RoundingModel R` (class) | `IsRoundingModel toReal IsFinite u η` (Prop structure) |
| `add_err`, `sub_err`, `mul_err`, `div_err` | `IsRoundingModel.add_error_le`, `sub_error_le`, `mul_error_le`, `div_error_le` |
| `add_delta`, `sub_delta`, `exists_delta` | `IsRoundingModel.toReal_add_eq_mul_one_add`, `toReal_sub_eq_mul_one_add`, `exists_eq_mul_one_add_of_abs_sub_le` |
| `mul_lt_one_of_le` | `natCast_mul_lt_one_of_le` (superseded by review round 1) |
| `SumTree.sumBy`, `size` | `SumTree.sumLeaves`, `numLeaves` (`sumBy_*` → `sumLeaves_*`) |
| `eval_err` | `SumTree.eval_error_le` |
| `leftComb`, `halving` | `SumTree.sequential`, `SumTree.pairwise` (`depth_halving` → `depth_pairwise_le`) |
| `foldl_err`, `halving_err` | `SumTree.foldl_add_error_le`, `SumTree.pairwise_error_le` |
| `add_approx(')`, `mul_approx(')` | `add_error_le_of_approx(_right)`, `mul_error_le_of_approx(_right)` |
| `affine_approx` (BLAS) | `affine_error_le_of_approx` |
| `SumTree.approx_err` | `SumTree.eval_error_le_of_approx` |
| `gamma_add_two` (stated with `u R`) | `gamma_add_two` (explicit `u`) |
| `backward_of_forward` | `exists_backward_of_forward` |
| `euclid_norm_le_of_abs_le`, `cnorm_le`, `abs_add_abs_le_cnorm` | same names (`Norm.lean`) (superseded by review round 1) |
| `sqrt_perturb` | `abs_sqrt_sub_sqrt_le_of_perturb` (`abs_sqrt_sub_sqrt_le_sqrt/_div` unchanged) |
| `exp_perturb`, `exp_perturb_rel` | `exp_sub_exp_le_of_perturb`, `exp_sub_exp_le_mul_of_perturb` |
| `abs_log_sub_log_le`, `log_sum_exp_shift` | same names (`ExpLog.lean`); `exp_sub_one_le_mul_exp`, `mul_exp_neg_half_le` take the real explicitly |
| `RoundingModelZero` | not ported; its laws are separate hypotheses |

IEEE (`NumLean/Data/Scalars/IEEE/`, namespace `Float.Model.UnpackedFloat`):

| Prototype | NumLean |
|---|---|
| `signVal`, `val`, `Canonical`, `IsNum x` | `Sign.toReal`, `toReal`, `IsCanonical`, `x.isFinite = true` |
| `EMValid`, `EMValid.exact/ofFraction/ofSqrt` | `ExtendedMantissa.Approximates`, `approximates_exact/ofFraction/approximates_sqrt` |
| `EMValid.mantissa_eq_of_int`, `roundedMantissa_of_exact` | `Approximates.mantissa_eq_of_natCast`, `roundedMantissa_mk_false_false` |
| `roundWithAccuracy_spec` (conjunction) | private; public projections `roundWithAccuracy_isCanonical`, `abs_toReal_roundWithAccuracy_sub_le`, `isFinite_roundWithAccuracy` |
| `roundWithAccuracy_exact`, `half_ulp_le'` | `toReal_roundWithAccuracy_exact`, `half_ulp_le_of_le_targetExponent` |
| `unpack_canonical` | `unpack_isCanonical` |
| `NoOverflow`, `noOverflow_of_unpack` | `FitsExponentRange`, `fitsExponentRange_of_unpack_eq_finite` |
| `unpack_pack_finite_eq`, `unpack_pack_of_lt` | `unpack_pack_finite_of_fitsExponentRange`, `unpack_pack_finite_of_lt` |
| `round_spec`, `normalize_spec`, `add_spec`, `sub_spec`, `mul_spec`, `div_spec`, `neg_spec`, `sqrt_spec` | private conjunctions; public `*_isCanonical`, `isFinite_of_isFinite_*`, `toReal_{add,sub,mul,div,sqrt}_error_le`, `abs_toReal_{round,normalize}_sub_le`, `toReal_neg`, `isFinite_neg` |
| `divCore_spec`, `sqrtCore_spec` | `exists_approximates_divCore`, `exists_approximates_sqrtCore` |
| `compare` correctness | `compare_eq_some_compare_toReal`, `le_iff_toReal_le`, `lt_iff_toReal_lt` (finite hypotheses explicit) |
| `round_exact`, `ofNat_exact` | `round_exact` (value equation; canonicity by `round_isCanonical`), `ofNat_exact` (+ `ofNat_isCanonical`) |
| `mul_finite_err`, `div_finite_err` | `toReal_mul_finite_error_le`, `toReal_div_finite_error_le` (+ `*_finite_isCanonical`) |
| `ofScientific` correctness | `toReal_ofScientific_error_le` (+ `ofScientific_isCanonical`) |
| `unpack_pack_resign` | `unpack_pack_resign` |

Exit criterion: everything builds inside the `NumLean` library without `sorry` or axioms; no
existing API changed.

## Phase 2: `ToReal` replaces the `LawfulData*` layer of the real/complex scalars (closes N21) [done]

Workflow-step-build: changed

Today the exact hierarchy stores noncomputable data in `LawfulData*` classes: `requiv : R ≃ ℝ`
in `LawfulDataRNorm E` (one copy per normed type `E`), `reHom`, `imHom`, `decEq` in
`LawfulDataRCOps K`, and `LawfulRCOpsOver R K` only exists to say two copies of `requiv` agree.
All of it is determined by one map on the real scalar.

- Add `ToReal R` (`NumLean/Interfaces/ToReal.lean` or next to `ROps`): `toReal : R → ℝ`.
- Exact laws take `[ToReal R]` as a parameter: "exact model" = `toReal` is a bijective
  field/order homomorphism (law `toReal_bijective` plus the existing laws with `toReal` in
  place of `requiv`). `requiv` becomes a definition (`Equiv.ofBijective`), `ROps.toReal` becomes
  the class field `toReal` (call sites keep reading `toReal`).
- Complex scalars: `reHom z = toReal (re z)`, `imHom z = toReal (im z)` become definitions
  (`toComplex z : ℂ`); `decEq` becomes `Classical.decEq` inside proofs; `LawfulRCOpsOver` is
  deleted. Normed types `E` use the `ToReal R` of their scalar instead of their own `requiv`.
- Where a `LawfulData*` class becomes empty, delete it; keep the `Lawful*` (Prop) classes. Update
  `NumLean/Interfaces/Algebra/README.md` (three layers → operations, `ToReal`, laws).
- About 17 files mention `LawfulDataROps`/`LawfulDataRCOps`/`LawfulDataRNorm`; tensor instances
  (`ℝ^[I]`, `ℂ^[I]` `InnerProductSpace`, …) and the transfer lemmas (`euclideanEquiv`,
  `matrixEquiv`) must keep working.

Exit criterion: library, tests and benchmarks build; no `LawfulData*` class carries `requiv`,
`reHom`, `imHom` or `decEq`; `LawfulRCOpsOver` is gone; the Mathlib instances on `ℝ^[I]`/`ℂ^[I]`
are unchanged in statement; downstream breakage listed for Phase 6.

Phase 2 conventions (planner, 2026-10-21): `ToReal` lives in `NumLean/Interfaces/ToReal.lean`,
because the normed tier below `ROps` needs it. `ToReal.ofReal` is `Function.invFun toReal`.
`LawfulROps.requiv R : R ≃ ℝ` has `toFun := toReal` and `invFun := ToReal.ofReal` (the plan's
`Equiv.ofBijective`, with `ofReal` as the inverse). `LawfulROps` gets the law `toReal_bijective`;
`requiv_zero/one/add/mul` become `toReal_zero/one/add/mul`, and `requiv_le` becomes
`le_iff_toReal_le`. `reHom z` becomes `toReal (RCOps.re z)` and `imHom z` becomes
`toReal (RCOps.im z)`. Theorems named `requiv_*` and `*_reHom_*` are renamed `toReal_*` and
`*_toReal_re_*`. `LawfulRNormOver` is deleted along with `LawfulRCOpsOver` (both vacuous with one
`toReal`). `decEq` becomes `Classical.decEq`. `inferRCLike ℝ` is Mathlib's `RCLike ℝ` only
propositionally, because `ofReal` on ℝ is `Function.invFun id`.

Status: Phase 2 done (2026-10-21). Deleted: `LawfulDataRNorm`, `LawfulDataNormed*Ops`,
`LawfulDataROps`, `LawfulDataRCOps`, `LawfulDataRealModelOps`, `LawfulRCOpsOver`, `LawfulRNormOver`,
`ROps.toReal`/`ROps.ofReal`, and all their instances (Mathlib, `Prod`, tensor, `ℂ`). Renamed:
`requiv_*` → `toReal_*`, `requiv_le` → `le_iff_toReal_le`, `reHom z`/`imHom z` →
`toReal (RCOps.re z)`/`toReal (RCOps.im z)`, `norm_eq_requiv_rnorm` → `norm_eq_toReal_rnorm`,
`requiv_rnorm_prod*` → `toReal_rnorm_prod*`, `Tensor.requiv_*` → `Tensor.toReal_*`.
`LawfulROps.requiv` is a definition (`toReal` with inverse `ToReal.ofReal`). Defeq tests changed:
`ofReal` on `ℝ` is `Function.invFun`, so `inferRCLike ℝ` equals Mathlib's `RCLike ℝ` only
propositionally; the `InnerProductSpace` diamond test now compares `toInner`, the `*_eq_ofComplex`
examples at `ℂ` close by `simp only [RCOps.ofComplex, ToReal.ofReal_real]; rfl` instead of `rfl`,
and the `NormedSpace`/norm round trips still close by `with_reducible_and_instances rfl`.
`Tests/ToReal.lean` covers the new class.

Signatures Phase 2 settled (later phases follow them):
- `LawfulNormedAddMonoidOps`/`LawfulNormedMonoidOps` take no `ToReal`; `LawfulNormedAddGroupOps`,
  `LawfulNormedGroupOps`, `LawfulNormedRingOps`, `LawfulNormedFieldOps`, `LawfulRCOps`, `LawfulROps`,
  `LawfulRealModelOps`, `LawfulRealModel` take `[ToReal R]`; `LawfulNormedAlgebraOps` takes
  `[ToReal RR] [ToReal RA]`. Norm laws read `toReal (rnorm x)`. `LawfulRCLikeOps` was an empty class and is deleted.
  `LawfulRealModel` extends `LawfulRealModelOps`. Bridges take `[RNorm E R] [ToReal R]`.
- In instance and theorem signatures `[ToReal R]` comes before the lawful classes that need it
  (the component classes mention it), e.g. `[ROps R] [ToReal R] [LawfulROps R]` on `Prod`/tensor
  instances.
- `LawfulROps R [ROps R] [ToReal R]` extends `LawfulRCOps (R := R) R`. Phase 2 added the law
  `toReal_bijective`; its other laws are stated on `toReal`: `toReal_zero/one/add/mul`,
  `le_iff_toReal_le`, `lt_iff_toReal_lt`, `re_eq`, `im_eq_zero`, `rnorm_ofReal`, and the
  `*_eq_ofReal` laws with `ToReal.ofReal`. `algebraMap_eq_self`, `I_eq_zero`, `make_eq_re`,
  `floor/ceil/round_eq_toReal`, `toReal_abs/max/min`, `isNaN_eq_false`, `isFinite_eq_true` and
  `isInf_eq_false` are kept as they were. Derived: `toReal_injective/surjective`, `toReal_ofReal`,
  `ofReal_toReal`, `toReal_sqrt`, `floor_toReal_le`, `toReal_lt_floor_add_one`.
  `ToReal.ofReal_real` is the `ℝ` case of `ofReal`.
- `RCOps.toComplex z` is built from `toReal (re z)`, `toReal (im z)`; `RCOps.ofComplex` from
  `ToReal.ofReal`; `rclikeOfRCOps` uses `Classical.decEq` and `inferRCLike` uses `ToReal.ofReal` for
  the action and `algebraMap`. At `K := ℝ` only `Bridge.instNormedFieldOfOps` (norm, `NormedSpace`)
  is Mathlib's instance at instance transparency; the `InnerProductSpace` found is
  `instInnerProductSpaceRCLike`.
- Tests use `Tensor.norm_sq_eq_toReal_re_inner`, `toReal_rnorm_prod_sq`, `Tensor.toReal_rnorm_eq_norm₂`
  and `toReal_rnorm_prod_eq_norm₂`.

## Phase 3: Rounding interfaces, `floor` refactor, scalar instances [done]

Workflow-step-build: changed

- Classes of rule 3 (scalar part) in `NumLean/Interfaces/Rounding/` (`ROps.lean`, `Elem.lean`,
  `RCOps.lean`).
- `ROps.floor`/`ceil`/`round : R → R` (rule 4) in `Interfaces/Algebra/RCLike/Basic.lean`; update
  `LawfulROps.floor_eq_toReal` (→ `toReal (floor x) = ⌊toReal x⌋`) and the lemmas using it
  (`floor_toReal_le`, …), `Tests/ScalarRoundingEval.lean`, and every caller. Add the clamped
  index operation and its law, and `floorInt` if wanted.
  Implementation for `Float`/`Float32`: the logical body is the exact model function (prototype
  `LeanRounding/Round.lean` `floorU`/`ceilU`/`roundU`, adapted to return a float); the compiled
  path is a branch-free bit manipulation on `toBits` (prototype `LeanRounding/FloorImpl.lean`,
  `floorBitsBF`: same speed as today's `(Float.floor x).toInt64.toInt` within 0.4 ns, see
  `Bench/Floor2.lean`), proved equal to the body — or C `floor` via `implemented_by` if the proof
  is out of reach, documented as trusted (IEEE floor is exact). Rule 7 benchmark.
- Instances: `ℝ` (everything exact, `toReal = id`), `Float`, `Float32` (from Phase 1;
  prototype `LeanRounding/Float.lean`, `FloatBasic.lean`, `Decide.lean`, `Round.lean`),
  `Complex64`, `Complex32` (componentwise; prototype `Complex.lean` `Cx` = NumLean's formulas).
  Finiteness is the `Prop` `ROps.IsFinite x` (no class; `decide` proves it for literals). Exact fractional part: `toReal (x - floor x) =
  toReal x - ⌊toReal x⌋` for finite `x` (new, small; needed by interpolation).

Exit criterion: library, tests and benchmarks build; laws proved for all five scalar types;
`floor` benchmark recorded; no `sorry`/axioms.

**Status: done.** New modules: `NumLean/Interfaces/Rounding/{ROps,Elem,RCOps}.lean` (aggregate
`Interfaces/Rounding.lean`); `Data/Scalars/IEEE/Floor.lean` (exactness of the model `floor`/`ceil`/
`round`, and of `x - floor x`); `Data/Scalars/{Float64,Float32}/Floor.lean` (`exactFloor` & co.,
`floorInt`, `cellIndex`); `Data/Scalars/{Real,Float64,Float32,Complex64,Complex32}/Rounding.lean`
(the instances: `LawfulRoundingROps` for `ℝ`, `Float`, `Float32`, `ElementaryFnAccuracy ℝ`,
`LawfulRoundingRCOps` for `ℂ`, `Complex64`, `Complex32`; `ToReal Float`/`Float32`, `unitRoundoff`
and `underflowBound` values); `Benchmarks/FloorBenchmark.lean`; tests `Tests/{ExactFloor,Rounding,
ScalarRoundingEval}.lean`. The benchmark is recorded below.

**Decisions settled in this phase.**
- Names: `Float.Model.UnpackedFloat.floorInt`/`ceilInt`/`roundInt` and `floorToIntegral`/
  `ceilToIntegral`/`roundToIntegral` (model level); `NumLean.Float.exactFloor`/`exactCeil`/
  `exactRound` (and `Float32`); `ROps.floorInt`, `ROps.cellIndex`, `ROps.minSubnormal`;
  `NumLean.realRound` (halves away from zero) for the `ℝ` instance and the law `toReal_round`.
- `cellIndex : R → (n : ℕ) → Fin (n + 1)`, law `cellIndex_eq`
  (`↑↑(cellIndex x n) = max 0 (min ⌊toReal x⌋ n)`; NaN and `-∞` give `0`, `+∞` gives `n`).
- `LawfulRoundingROps` laws (`Interfaces/Rounding/ROps.lean`): `isFinite_add/sub/mul`,
  `add/sub/mul/div_error_le` (the `IsRoundingModel` fields), `isFinite_sqrt`, `sqrt_error_le`,
  exact `toReal_zero`, `zero_add_exact`, `neg`, `abs`, `max`, `min`, `≤`, `<`; the rounding family
  `floor_exact`/`ceil_exact`/`round_exact` with `isFinite_*`, `floorInt_exact`, `cellIndex_exact`,
  `cellIndex_of_isNaN`; `ofScientific_error_le`, `isFinite_pi`, `pi_error_le`; and
  `sub_floor_exact : isFinite x → 0 ≤ toReal x → toReal (x - floor x) = toReal x - ⌊toReal x⌋`. The
  hypothesis `0 ≤ toReal x` is needed: for `x = -2⁻⁶⁰`, `floor x = -1` and `x - floor x = 1 - 2⁻⁶⁰`
  rounds to `1`.
- `LawfulRoundingRCOps` (`Interfaces/Rounding/RCOps.lean`): exact component laws for `0`, `make`,
  `+`, `-`, negation and `star` (`re_add`, …, `im_star`), and multiplication **as bounds only**
  (`re_mul_error_le`, `im_mul_error_le` with `γ₂ (|ac| + |bd|) + 2 (1 + u) η`, plus the finiteness
  laws), because by rule 1 an exact formula would fix the evaluation order without FMA; the bounds
  hold with or without FMA.
- `ElementaryFnAccuracy R` (`Interfaces/Rounding/Elem.lean`): `ulpBudget : ElementaryFn → ℝ` and
  `ulpBudget₂ : ElementaryFn₂ → ℝ` (nonnegative), laws `error_le`/`error_le₂` (finite argument and
  finite result; `ulpBudget · u |f x| + η`), and the named forms `exp_error_le`, `log_error_le`,
  `sin_error_le`, `cos_error_le`, `pow_error_le` derived from them. No instance for `Float`/`Float32`
  (libm is opaque); `ℝ` has budget `0`.
- Standard model at the scalars: `LawfulRoundingROps.isRoundingModel` (built from the arithmetic
  laws) feeds the Phase 1 toolkit; `toReal_add_eq_mul_one_add`, `toReal_sub_eq_mul_one_add`,
  `toReal_sub_floor_nonneg`/`_lt_one` are derived. `unitRoundoff` is `2⁻⁵³` at `Float`, `2⁻²⁴` at
  `Float32`; `underflowBound` is `2⁻¹⁰⁷⁵`, `2⁻¹⁵⁰` (`unitRoundoff_eq_two_zpow`,
  `underflowBound_eq_two_zpow`). Run-time use: test `ROps.isFinite` of the result, then the bound
  applies (`Tests/Rounding.lean`, `safeAdd`).
- `ToReal Float`/`Float32` (`Data/Scalars/{Float64,Float32}/Rounding.lean`) is noncomputable,
  `x.toModel.unpack.toReal`; those two modules and the `Complex*/Rounding.lean` ones import Mathlib
  and are not in the `Float64.lean`/`Float32.lean` aggregates. The `unpack_add/sub/mul/div/sqrt/neg/
  abs/exactFloor/exactCeil/exactRound` lemmas hold by `rfl`; the `Float` laws are proved from the
  generic `IEEE/` lemmas through them. Literals: the fast path of core's `ofScientific` reuses
  `mul_error_le`/`div_error_le`, the slow path `toReal_ofScientific_error_le`; `pi` is checked
  against `Real.pi_gt_d20`/`pi_lt_d20`.
- Generic `IEEE/Floor.lean`: `floorInt_eq_floor`, `ceilInt_eq_ceil`, `roundInt_eq` hold for every
  `UnpackedFloat`; for canonical `x`: `*_isCanonical`, `isFinite_*`, `toReal_*` (`⌊·⌋`, `⌈·⌉`, the
  half-away-from-zero form) and `unpack_pack_*` for `floorToIntegral`/`ceilToIntegral`/
  `roundToIntegral`. `unpack_pack_*` needs two extra hypotheses, `FitsExponentRange spec 0` (proved
  for binary32/64) and `unpack spec (pack spec x) = x`: without them a canonical `x` with a large
  exponent overflows on `pack`, and a small exponent range lets a rounding result overflow. Also
  `toReal_sub_floorToIntegral` (`x - ⌊x⌋` is exact for `0 ≤ toReal x`, `isFinite_sub_floorToIntegral`,
  `unpack_pack_sub_floorToIntegral`), `roundToInt_positive` and `toNat_toUInt64_eq_floor` (core's
  `toUInt64` truncation is `⌊x⌋` for `1 ≤ x < 2⁶³`, the fast path of `cellIndex`).
- Exactness-of-rounding lemmas in `IEEE/Ops.lean` (public): `toReal_normalize_of_natAbs_lt`,
  `toReal_add_finite_of_abs_lt`, `toReal_sub_finite_of_abs_lt` (`add`/`sub` of canonical finite
  floats is exact when `|x ∓ y| < 2^(p + min e₁ e₂)`); `round_exact` moved there from
  `OfScientific.lean`, unchanged. `Rounding.IsRoundingModel.mul_sub_mul_error_le` and
  `mul_add_mul_error_le` (`Mathlib/Rounding/Approx.lean`, hypothesis `2u < 1`, bound
  `γ₂ (|pq| + |rs|) + 2 (1 + u) η`) serve the complex multiplication laws.
- The `ROps` rounding changes: `ℝ`'s `round` rounds halves away from zero; `Float32` `floor` no longer
  saturates at `±2³¹`; integer use `(ROps.floor x).toInt64` is 6–9 % slower at `Float32` (see the
  benchmark), 14 % faster at `Float`.
- Compiled path of `floor`/`ceil`/`round`: for both `Float` and `Float32` the logical body is the
  exact model function and the compiled code is C `floor`/`ceil`/`round` (`floorf`/…) through a
  trusted `implemented_by`. A proved `@[csimp]` bit-manipulation path was measured for both formats
  and rejected by rule 7 (1.05–1.9× slower, see the benchmark); no `csimp` proof exists.
  `Tests/ExactFloor.lean` pins the logical bodies to the C bits and compares the compiled path with
  the model. `floorInt` and `cellIndex` have no trusted code besides the fast path of `cellIndex`
  (proved, `toNat_toUInt64_eq_floor`).

### Phase 3 benchmark: `floor`/`ceil`/`round` (rule 7)

`Benchmarks/FloorBenchmark.lean` (`lake exe floorBenchmark [n] [runs] [order]`; runner
`Benchmarks/floorBenchmark.sh`). Inputs: `n = 10⁷` xorshift values in a `FloatArray`, two
distributions (random signs with `|x| < 1e6`; positive `1 ≤ x < 1e6`). Today's bodies are rebuilt in
the benchmark (`(Float.floor x).toInt64.toInt`, `Float32`: `.toInt32.toInt`, `@[inline]`) and
accumulated as `Int64`; the new `ROps.floor`/`ceil`/`round` are called from generic `[ROps R]` loops
(`@[specialize]`, `R := Float`/`Float32`) and accumulated in a `Float`/`Float32`. Both sides of a
pair run alternately run by run (`timePair`).

**Machine and protocol.** i7-1280P, pinned `taskset -c 11` (odd thread of the P-core 10/11), 8 rounds
of 10 runs per row, the side that starts the first run alternating with the round (even
rounds `base` first). Before every round the script waited until CPUs 10 and 11 were idle (0–3 % over
3 s) and the 1-minute load was below 6: load 1.8–2.6 at the start of each round (4.85 after the
last), wall time ≈ user time (83–96 s per round, so no contention), no suspend in the journal.
Min = minimum over rounds of the per-run minimum, med = median over rounds of the per-run median;
the ratio columns are `new/old`: ratio of the minima, and median over rounds of the ratio of the
medians (paired, so it is robust to the clock moving 1.6–3.6 GHz); range = smallest and largest
round ratio. ns per element.

| row (old = today's body, new = `ROps` projection) | old min / med | new min / med | new/old (mins; median of ratios; range) |
|---|---|---|---|
| `floor` Float, random signs | 9.99 / 10.73 | 4.87 / 5.19 | 0.487; 0.492; 0.478–0.500 |
| `ceil` Float | 10.01 / 10.74 | 4.85 / 5.23 | 0.485; 0.490; 0.475–0.497 |
| `round` Float | 14.12 / 15.40 | 6.72 / 7.31 | 0.476; 0.476; 0.462–0.481 |
| `floor` Float32 | 8.17 / 8.71 | 4.80 / 5.12 | 0.587; 0.589; 0.571–0.599 |
| `ceil` Float32 | 8.16 / 8.76 | 4.78 / 5.27 | 0.586; 0.587; 0.584–0.625 |
| `round` Float32 | 12.86 / 13.51 | 7.57 / 8.07 | 0.589; 0.588; 0.571–0.609 |
| integer use `(ROps.floor x).toInt64`, Float | 9.97 / 10.42 | 8.63 / 9.05 | 0.866; 0.873; 0.862–0.892 |
| integer use `(ROps.floor x).toInt64`, Float32 | 8.34 / 9.28 | 8.85 / 9.93 | 1.062; 1.068; 1.043–1.073 |
| reference: `Float.floor` direct vs generic `ROps.floor` | 4.90 / 5.48 | 4.93 / 5.46 | 1.005; 1.007; 0.992–1.023 |
| info: `ROps.floorInt` (n/100 elements) vs old `floor` | 9.63 / 11.13 | 2441 / 2753 | 253; 247; 239–248 |
| info: `ROps.cellIndex x 1000000` vs old `floor` | 9.95 / 10.98 | 17.89 / 19.57 | 1.80; 1.79; 1.76–1.85 |
| candidate bit-manipulation `floorBitsF` vs `ROps.floor` (Float) | 4.91 / 5.43 | 8.93 / 10.06 | 1.82; 1.85; 1.81–1.87 |
| `floor` Float, positive `1 ≤ x < 1e6` | 10.00 / 10.87 | 4.87 / 5.33 | 0.487; 0.486; 0.483–0.491 |
| `ceil` Float | 10.00 / 10.97 | 4.89 / 5.33 | 0.489; 0.489; 0.478–0.494 |
| `round` Float | 14.24 / 15.38 | 6.75 / 7.33 | 0.474; 0.476; 0.466–0.488 |
| `floor` Float32 | 8.34 / 8.81 | 4.89 / 5.09 | 0.586; 0.583; 0.567–0.590 |
| `ceil` Float32 | 8.37 / 8.92 | 4.89 / 5.19 | 0.585; 0.589; 0.567–0.596 |
| `round` Float32 | 12.90 / 14.33 | 7.56 / 8.27 | 0.586; 0.587; 0.572–0.589 |
| integer use, Float | 10.00 / 11.12 | 8.62 / 9.56 | 0.862; 0.863; 0.850–0.867 |
| integer use, Float32 | 8.17 / 9.07 | 8.90 / 9.73 | 1.089; 1.067; 1.050–1.121 |
| reference `Float.floor` direct vs generic | 4.85 / 5.49 | 4.89 / 5.49 | 1.008; 0.996; 0.991–1.004 |
| info: `floorInt` (n/100) | 9.66 / 11.12 | 1985 / 2245 | 206; 202; 197–208 |
| info: `cellIndex x 1000000` | 9.79 / 10.74 | 9.94 / 10.78 | 1.016; 1.017; 0.972–1.043 |
| candidate `floorBitsF` vs `ROps.floor` | 4.72 / 5.09 | 8.68 / 9.37 | 1.84; 1.84; 1.83–1.89 |

(The first twelve rows are the random-sign distribution, the last eleven the positive one.)
A supplementary run at `n = 10⁶` (the data fits the cache; two gated rounds, the third round was
interrupted by other builds at load 35 and discarded) gave the same ratios: floor/ceil/round Float
0.47–0.50, Float32 0.57–0.60, integer use 0.86 and 1.07, generic vs direct 1.00, `cellIndex` 1.79
(random signs) and 1.02 (positive), candidate 1.84.

**Verdict.** The new `ROps.floor`/`ceil`/`round` at `Float` and `Float32` are about **2× (Float)
and 1.7× (Float32) faster** than today's bodies when the float result is used (`new/old` 0.47–0.49
and 0.57–0.60), because the old body converts every element to an `Int` and back
(`lean_int64_to_int`, `lean_int64_of_int`), the new one is one libm call. Called from generic
code the projection is the reference: the compiler even emits one shared loop for generic
`ROps.floor` and for `Float.floor` called directly (ratio 1.00). As an integer, `(ROps.floor x).toInt64`
is 14 % faster at `Float` (0.86) and **6–7 % slower at `Float32`** (1.06–1.09, about 0.5 ns per
element): `Float32.toInt64` is `lean_float32_to_int64`, which promotes to `double` and clamps to
the `Int64` range, while today's body clamps in `Int32` and widens the small `Int`; this is the
price of dropping the `±2³¹` saturation of `Float32.floor`, and the absolute cost is below the
cost of the `floorf` call itself. No other regression. Informational: `ROps.floorInt` is model
code at about 2 µs per element (200–250× today's floor), so it must stay off hot paths (it is
documented as such); `cellIndex` costs the same as today's floor when the branch `1 ≤ x` is
predictable (1.02, positive data) and 1.8× when half of the values are below `1` in random order
(branch mispredictions; today's body is branch free), which is the interpolation case
(clamped coordinates are mostly in range). The candidate bit-manipulation floor returning a `Float`
(prototype `floorBitsBF`, adapted) is **1.8× slower** than the C `floor` call (8.7–8.9 vs
4.7–4.9 ns), so a bit-level compiled path is not worth proving: `ROps.floor` stays the trusted C call
via `implemented_by` (Phase 3, s1).

**C check** (`.lake/build/ir/Benchmarks/FloorBenchmark.c`). Every specialised loop is
`lean_float_array_get`, one call, one add and `lean_nat_add` on the counter: the `Float` loops call
`floor`/`ceil`/`round` on an unboxed `double` and add into an unboxed `double`; the `Float32` loops
call `floorf`/`ceilf`/`roundf` on a `float` obtained by `lean_float_to_float32` and use
`lean_float32_add`; the integer-use loops add `lean_float_to_int64`/`lean_float32_to_int64` into a
`uint64_t`. There is no `lean_alloc*`, `lean_box*` or boxed closure call inside a loop. Today's
bodies, in contrast, call `lean_int64_to_int` and `lean_int64_of_int` per element (no allocation for
`|x| < 1e6`, since small `Int`s are scalars, but a conversion and a branch each). `ROps.floorInt`
is a call of `NumLean.Float.floorInt` per element (model code, then `lean_int64_of_int`), and the
`cellIndex` loop calls `NumLean.Float.cellIndex` and converts its index with `lean_uint64_of_nat`
(the index is a small `Nat`, a scalar: no allocation).

**Proved bit-level compiled path: measured, not adopted (s15).** Three benchmark-only candidates sit in
`Benchmarks/FloorBenchmark.lean`: `floorBitsF` (the prototype's branch-free `floorBitsBF`, returning
`Int64.toFloat q`), `ceilBitsF` (the same scheme with the carry for positive `x`) and `roundBitsF`
(`(M + 2^(k-1)) >>> k`, the prototype's `roundBits`). Each covers `1 ≤ |x| < 2⁵²` (`round`: `1/2 ≤ |x|`)
and falls back to C outside that range. In `lake exe floorBenchmark n runs order cand` each candidate is
timed against the `ROps` projection, which is the C call, and checked bitwise against C on all `2·10⁷`
inputs and 25 tricky values (ties, `0.49999999999999994`, `±(2⁵² - 1/2)`, `2⁵²`, signed zeros,
subnormals, `±1e300`, `±∞`, NaN). There were 0 mismatches in every round. The run used
`Benchmarks/floorBenchmark.sh /tmp/s15bench 8 10000000 10 11 cand`: 8 rounds, `n = 10⁷`, 10 runs per row,
pinned to CPU 11. The gate never opened within its 10 minutes (other workflows: load 1.6–17), so every
round ran ungated. Rounds 1 and 4 had CPUs 10/11 busy (97–100 %, wall 135–158 s against 52–60 s) and are
left out below. Including them changes no ratio by more than 0.01. Columns as in the table above
(`base` = C call through `ROps`, `new` = candidate):

| row | C min / med | candidate min / med | cand/C (mins; median of ratios; range) |
|---|---|---|---|
| `floorBitsF`, random signs | 4.32 / 5.47 | 7.93 / 9.99 | 1.835; 1.828; 1.821–1.845 |
| `ceilBitsF`, random signs | 4.37 / 5.50 | 8.25 / 10.23 | 1.887; 1.862; 1.857–1.917 |
| `roundBitsF`, random signs | 7.17 / 7.50 | 8.32 / 8.68 | 1.161; 1.158; 1.148–1.174 |
| `floorBitsF`, positive | 4.23 / 5.50 | 7.85 / 10.04 | 1.855; 1.828; 1.812–1.956 |
| `ceilBitsF`, positive | 4.29 / 5.17 | 8.09 / 10.08 | 1.885; 1.867; 1.797–2.044 |
| `roundBitsF`, positive | 6.05 / 7.44 | 6.88 / 8.60 | 1.136; 1.158; 1.129–1.185 |

All three bit paths are slower than today's body: floor and ceil about 1.85×, round 1.16×. That is
before the outer ranges, which a proved version would also need in bit code instead of the C
fallback. Rule 7 therefore rejects them. `NumLean.Float.exactFloor`, `exactCeil` and `exactRound`
keep their documented trusted `implemented_by` C calls (listed in `NumLean/Interfaces/README.md`).
No `@[csimp]` proof was written, and no `Float64/FloorBits.lean` exists. The reason is speed, not
the proof: glibc's `floor`/`ceil` dispatch to SSE4.1 `roundsd`, a single instruction (this machine's
`libm.so.6` exports them as IFUNCs with `roundsd $0x9`/`$0xa` bodies; `round` is a plain 150-byte function), which no
integer sequence of 15–20 operations plus `cvtsi2sd` can beat. `round` has no `roundsd` mode for
ties away from zero, so libm's `round` is itself integer code, and the candidate comes closer.

**The same for `Float32` (s16).** `Benchmarks/FloorBenchmark.lean` also has the `Float32` mirrors
`floorBitsF32`, `ceilBitsF32` and `roundBitsF32` on `Float32.toBits : UInt32` (exponent field
`(b >>> 23) &&& 0xFF`, bias 127; `floor`/`ceil` for `1 ≤ |x| < 2²³`, `round` for `1/2 ≤ |x| < 2²³`;
integer `q` converted by `Int32.toFloat32`; C `floorf`/`ceilf`/`roundf` outside), run in the same
`cand` mode against the `ROps` projection (the C call) on the data converted to `Float32`. They agree
with C bitwise on all `10⁷` converted inputs and 25 tricky values (ties, `0.49999997`, `±(2²³ - 1/2)`,
`2²³`, signed zeros, subnormals, `±1e30`, `±∞`, NaN): 0 mismatches in every round.
`Benchmarks/floorBenchmark.sh /tmp/s16bench 8 10000000 10 11 cand` with `GATE_TRIES=4` (new
environment variable of the script): 8 rounds, `n = 10⁷`, 10 runs per row, pinned to CPU 11. The
sibling thread CPU 10 was never idle (4–23 % busy, so every round is marked UNGATED), but the load was
1.3–2.8 before and 1.8–3.6 after each round and wall time equals user time (68–76 s), and every
ratio is paired. All eight rounds are kept. Columns as in the `Float` table (`C` = `floorf`
through `ROps`, candidate in the last columns):

| row | C min / med | candidate min / med | cand/C (mins; median of ratios; range) |
|---|---|---|---|
| `floorBitsF32`, random signs | 4.32 / 5.50 | 7.66 / 9.51 | 1.774; 1.736; 1.728–1.791 |
| `ceilBitsF32`, random signs | 4.36 / 5.50 | 8.43 / 10.51 | 1.932; 1.909; 1.863–1.934 |
| `roundBitsF32`, random signs | 6.74 / 8.59 | 7.18 / 9.13 | 1.065; 1.072; 1.059–1.088 |
| `floorBitsF32`, positive | 4.22 / 5.08 | 7.50 / 8.74 | 1.778; 1.738; 1.706–1.805 |
| `ceilBitsF32`, positive | 4.29 / 5.42 | 8.30 / 10.40 | 1.934; 1.909; 1.857–1.941 |
| `roundBitsF32`, positive | 6.73 / 7.91 | 7.13 / 8.61 | 1.060; 1.077; 1.056–1.109 |

(The `Float` rows of the same runs, for comparison: `floorBitsF` 1.83, `ceilBitsF` 1.86–1.87,
`roundBitsF` 1.15.) The outcome is the `Float` one: floor and ceil 1.7–1.9× slower, round 1.06–1.08×
slower, and that before the outer ranges, which a proved version would also need in bit code. Rule 7
rejects them, so `NumLean.Float32.exactFloor`, `exactCeil` and `exactRound` keep their documented
trusted `implemented_by` C calls (`floorf`/`ceilf`/`roundf`), exactly as the `Float` functions do;
there is no `Float32/FloorBits.lean` and no `@[csimp]` theorem. Run-time agreement of the
compiled C path with the model for `Float32` stays in `Tests/ExactFloor.lean` (s1), and the agreement
of the candidates with C is checked inside the benchmark.

## Phase 4: Kernel bounds (`LawfulRoundingTensorRingOps`) [done]

**Status (done).** New modules: `Interfaces/Rounding/{TensorRingOps,ComplexTensorRingOps,RCOpsNorm,RCOpsLoop}`,
`Mathlib/Rounding/{Loop,Kernels}` (pure ℝ toolkit), `Data/Vector/TensorAlgebra/Foldl` (loop-shape lemmas),
`Data/ArrayType/{TensorRounding,ComplexTensorRounding}` (generic proofs), the `TensorRounding` modules of
`Float64`, `Float32`, `Complex64`, `Complex32`, `Real` (instances), and `Data/Tensor/Algebra/Rounding`
(`rnorm` bounds). Two classes: `LawfulRoundingTensorRingOps` (componentwise) and
`LawfulRoundingComplexTensorRingOps` (norm form). Instances: `Buffer Float`, `Buffer Float32`, `Array ℝ`
(exact), `Buffer Complex64`, `Buffer Complex32`, `Array ℂ`. Tests: `Tests/TensorRounding.lean`
(`Float.tensorGemv_err`, `Float.tensorDot_err`, `Float.rnorm_err`, `Complex64.tensorDot_err`, exactness at ℝ/ℂ).
Scatter-add has no law field (order-dependent; nothing is stated for it). Decisions: bounds hold for every
summation order; the complex bounds are in norm form with `√2 γ` constants; `rnorm_error_le_complex` takes
the extra hypothesis `hfin_im`; rule 5 (`-ffp-contract=off`) is documented in the C files, the lakefile and
the Interfaces README.

- Law class: componentwise bounds for the `TensorRingOps` kernels, as in the prototype
  `LeanRounding/BLAS.lean` (with `RoundingModelZero`): `tensorSum` `γₙ₋₁ Σ|xᵢ|`; `tensorDot`
  `γₙ Σ|xᵢyᵢ| + (1+γₙ₋₁) n η` (complex: `√2 γₙ₊₁ Σ|xᵢ||yᵢ| + …`, prototype `Cx.cdot_err`);
  `tensorScal`/`tensorMul` `u|·| + η`; `tensorAxpy` `γ₂(|ax| + |y|) + (1+u)η`;
  `tensorGemv`/`tensorGemm` `γₙ₊₂(|α| Σ|A x| + |β y|) + …`; `tensorGer` `γ₃(…)`; `rnorm`
  `(2γₙ + u(1+2γₙ))‖x‖ + …`. `ℝ` instance: exact (`u = η = 0`).
- Proofs for the `Float`, `Float32`, `Complex64`, `Complex32` instances from the Lean reference
  bodies (`for_all i in 0...shape do acc := acc + …`): one lemma per loop shape that the
  `for_all` loop equals a left fold over the row-major index list, then the prototype's
  `loopSum_err` applies. Reuse `NumLean/Interfaces/Fold` lemmas where they fit.
  Kernels whose Lean body is not a plain accumulation (e.g. scatter-add, order-dependent): state
  only what holds for every order, or leave out with a note.
- Rule 5: `-ffp-contract=off` comment in the C files; README sentence.

Exit criterion: law instances for every scalar storage, no `sorry`/axioms; a test file instantiates
the `Float` bounds with concrete constants (prototype `Float.gemv_err`).

**Phase 4 conventions (planner, 2026-10-22).**

- Two law classes: `LawfulRoundingTensorRingOps` (`NumLean/Interfaces/Rounding/TensorRingOps.lean`)
  for `ROps` scalars, and `LawfulRoundingComplexTensorRingOps` (step s9) for `RCOps` scalars in norm
  form, because a complex product is not one rounding and the shapes of the bounds differ.
- The statements use tuple-indexed entries (`out[(ymap i : Nat)]` for `i : FinHTuple shape`, and
  `amap`/`cmap` of `i.prod j` for ger/gemv/gemm, with `FinHTuple.prod`) and exact sums over
  `Fin numel` (`∑ j : Fin s.numel, let j := fromFin j; …`), as in `tensorSum_eq_sum'` /
  `get_tensorGemv'`; no flat `idx` with `rangeNatInv`.
- Each field assumes the computed value is finite; `u := unitRoundoff R`, `η := underflowBound R`,
  `γ k := Rounding.gamma u k`. The laws hold for every IEEE evaluation (a binary tree with `N` leaves
  has depth ≤ `N - 1`, so the `γ (N-1)` bounds hold for every summation order, rule 5), with C
  kernels compiled with `-ffp-contract=off`.
- The generic proofs take no `hstar` or `hre` hypothesis: `ROps.star_eq` and `ROps.re_eq` are laws of
  `ROps`. (The first version took `hstar : ∀ a : R, star a = a`, and `rnorm` took `hre`, discharged per
  instance; superseded by review round 1.)
- The `rnorm` bound is a derived theorem (`Tensor.rnorm_error_le`), not a field.
- Untouched destination entries are not stated.
- `TensorScatterAddOps` is not covered: it is not a `TensorRingOps` kernel, and its accumulation
  into colliding indices is order-dependent.
- The complex `√2 γ₂` multiply (a Phase 5 item, prototype `Cx.mul_err`) is proved in Phase 4,
  because the complex kernels need it.

**Settled in Phase 4 (names and signatures).**

- Proof architecture: pure-ℝ toolkit (`Mathlib/Rounding/Loop`: `foldl_zero_add_error_le`,
  `foldl_zero_add_mul_error_le`, `foldl_zero_add_error_le_of_gamma_two`; `Kernels`: `add_mul_error_le`,
  `add_mul_mul_error_le`, `affine_foldl_mul_error_le`) over list loops `l.foldl (fun acc a => acc + h a) 0`;
  loop-shape lemmas `Vector.tensorSum_eq_foldl`, `tensorDot_eq_foldl`, `getElem_tensorGemv_eq_foldl`,
  `getElem_tensorGemm_eq_foldl` over `entries (0...shape)` (only `Add`/`Mul`/`Zero`/`Star`, no `CommRing`);
  generic theorems `ArrayType.tensor*_error_le` and `tensor*_norm_error_le`, which are the class fields
  verbatim, so every instance is a one-line application. New helpers `FinHTuple.prod`, `FinHTuple.ofEntry`,
  `FinHTuple.sum_map_entries_zeroRange`.
- Index validity in statements and proofs is `FinHTupleMap.eval_toScalar_lt_fin _ _` (`get_elem_tactic` times
  out on gemv/gemm/ger entries).
- The complex dot has the exact value `Σ conj x̃ᵢ ỹᵢ` and needs neither `hstar` nor `hre`; the real dot
  uses `ROps.star_eq`. Complex finiteness is `RCOps.IsFinite`, the conjunction of `re` and `im` finite.
- Instances live in `Data/Scalars/{Float64,Float32,Complex64,Complex32,Real}/TensorRounding.lean`, are
  imported from `NumLean.lean` only (not from the scalar aggregates). `Buffer Complex64` uses the native
  `TensorRingOps`; its kernels unfold definitionally to the `ArrayType` bodies, so the generic proofs apply
  without change. The `Array ℂ` exactness test is stated for `ArrayType.tensorDot` (the body of the kernel),
  because `TensorRingOps.tensorDot` at `Array ℂ` leaves `RingOps ℂ`/`Star ℂ` arguments unresolved in a header.
- The `TensorScatter.lean` docstring "no lawful instance" stays correct: scatter-add has no rounding law.

**Complex kernel bounds** (`LawfulRoundingComplexTensorRingOps`, norm form, fields `tensor*_error_le`).
Notation: `z̃ = RCOps.toComplex z`; `u`, `η`, `γ k` as above; `μ := √2 γ₂` (relative error of a complex
product), `κ := √2 (2 (1+u) η)` (its absolute error); `N` the inner length (`numel` of the summed
shape); `P := √2 (1 + γ(N-1)) N (2 (1+u) η)`. Every field assumes the computed value is finite (real and
imaginary part). Bounds on `‖computed~ - exact‖`:

| kernel | side condition | exact value | bound |
|---|---|---|---|
| `tensorSum` | `(N-1) u < 1` | `Σ x̃ᵢ` | `γ(N-1) Σ ‖x̃ᵢ‖` |
| `tensorDot` | `(N+2) u < 1` | `Σ conj(x̃ᵢ) ỹᵢ` | `√2 γ(N+1) Σ ‖x̃ᵢ‖‖ỹᵢ‖ + P` (prototype `Cx.cdot_err`) |
| `tensorScal` | `2u < 1` | `ã x̃` | `μ ‖ã‖‖x̃‖ + κ` |
| `tensorMul` | `2u < 1` | `ỹ x̃` | `μ ‖ỹ‖‖x̃‖ + κ` |
| `tensorAxpy`, `tensorAxpySelf` | `2u < 1` | `ỹ + ã x̃` | `((1+u)(1+μ) - 1) ‖ã‖‖x̃‖ + u ‖ỹ‖ + (1+u) κ` |
| `tensorGer` | `2u < 1` | `Ã + α̃ x̃ ỹ` | `((1+u)(1+μ)² - 1) ‖α̃‖‖x̃‖‖ỹ‖ + u ‖Ã‖ + (1+u)((1+μ)‖ỹ‖ + 1) κ` |
| `tensorGemv`, `tensorGemm` | `(N+2) u < 1` | `α̃ Σⱼ Ãᵢⱼ x̃ⱼ + β̃ ỹᵢ` | `((1+u)(1+μ)(1+√2 γ(N+1)) - 1) ‖α̃‖ Σⱼ ‖Ãᵢⱼ‖‖x̃ⱼ‖ + ((1+u)(1+μ) - 1) ‖β̃‖‖ỹᵢ‖ + (1+u)((1+μ) ‖α̃‖ P + 2κ)` |

These are what the norm-level compositions give: a complex product errs by `μ ‖·‖‖·‖ + κ`
(`LawfulRoundingRCOps.re_mul_error_le`/`im_mul_error_le` combined in norm), a complex addition with
approximate operands by `(1+u) E + u ‖exact‖`. A step that proves a field may tighten a constant only
if it records the change here.

**`rnorm` bound** (derived theorems in `NumLean/Data/Tensor/Algebra/Rounding.lean`, not fields).
`Tensor.instRNorm` is `rnorm x = ROps.sqrt (RCOps.re (x.dot x))`; with `N = nI * nX` the number of
scalar components, `Tensor.rnorm_error_le` (real storage scalar, `LawfulRoundingTensorRingOps`,
`re a = a`, `N u < 1`, `rnorm x` finite) gives, for `s = Σₖ toReal (x.flat[k])²`,
`|toReal (rnorm x) - √s| ≤ (2 γ N + u (1 + 2 γ N)) √s + (1 + u) √(2 (1 + γ(N-1)) N η) + η`
(prototype `BLAS.nrm2_err`). `Tensor.rnorm_error_le_complex`
(`LawfulRoundingComplexTensorRingOps`, `(N+2) u < 1`, `s = Σₖ ‖x̃ₖ‖²`) has the same shape with
`γ' = √2 γ(N+1)` in place of `γ N` and `D = √2 (1 + γ(N-1)) N (2 (1+u) η)` in place of
`(1 + γ(N-1)) N η`: `(2 γ' + u (1 + 2 γ')) √s + (1 + u) √(2 D) + η`. It assumes the finiteness of
`im (x.dot x)` as well, since `rnorm x` finite only gives the real part.

## Phase 5: Derived results [done]

**Status (done).** New modules: `Data/Tensor/Algebra/MatrixRounding` (matrix–vector, matrix–matrix and
dot bounds against Mathlib's `*ᵥ`, `*`, `dotProduct`), `Data/Tensor/MaxEntry` (`Tensor.maxEntry`),
`Mathlib/Rounding/LinearInterp` (pure ℝ interpolant), `NumLean/Rounding/LogSumExp`,
`NumLean/Rounding/LinearInterp` (example algorithms); `Mathlib/Rounding/Norm` gained
`frobenius_norm_le_of_abs_le` (since moved to `Mathlib/Analysis/Normed/AbsBounds.lean`; superseded by review round 1). New tests: `Tests/MatrixRounding`, `Tests/LogSumExp`,
`Tests/LinearInterp`, each theorem with a `Float.<theorem>_err` example with `2⁻⁵³`, `2⁻¹⁰⁷⁵`.
Theorems: `matVecMul_error_le`, `matVecMul_sup_error_le`, `matVecMul_euclidean_error_le`,
`matMul_error_le`, `matMul_sup_error_le`, `matMul_frobenius_error_le`, `dot_error_le`, `dot_backward`,
`matVecMul_backward`; `sumExp_error_le`, `logSumExpNaive_error_le`, `softmaxNaive_error_le`,
`sumExpSub_error_le(_of_huge_spread)`, and the max-shifted `logSumExp`/`softmax` bounds (spread `A` and
huge spread); `abs_realLinearInterp_sub_le`, `linearInterp_error_le`, `linearInterp_error_le_of_perturb`.
Decisions settled:
- the matrix forms carry `γ(N+2)` and `matVecMul.underflowError`, because `*ᵥ` is gemv/gemm with
  `α = 1`, `β = 0` on `y = replicate 0` (now `Rounding.gemvUnderflow`; superseded by review round 1);
- the sup/Euclidean/Frobenius forms take `hfin` for all entries and a size hypothesis `hn`
  (so that `γ` is defined and the underflow term is nonnegative); `toRealVec_eq_finvecEquiv` and
  `toRealMatrix_eq_matrixEquiv` link `toRealVec`/`toRealMatrix` to the existing transfer;
- the hypothesis `h1 : toReal (1 : R) = 1`; `Float.toReal_one` and `Float32.toReal_one` are public;
- `getElem_ofFlat_scalar` and `getElem_eq_getElem_flat_scalar` of `Equiv.lean` are public;
- the matrix `EuclideanSpace`-style form is the Frobenius norm (`matMul_frobenius_error_le`, last term
  `√(nI nK)` times the underflow term); the vector form uses `EuclideanSpace`;
- logsumexp/softmax are example algorithms in `NumLean/Rounding/` (NumLean has no such operations;
  promoting them to operations is left to the owner), with `Tensor.maxEntry` as the new max reduction;
- interpolation: unit grid `0, …, n`, clamped `cellIndex`, `nextNode = min (k+1) n`, exact `s - floor s`
  on `[0, n]`; the interpolation bounds (and `abs_realLinearInterp_le_of_le`) take the extra hypothesis
  `0 ≤ L` (false for `n = 0` without it; for `n ≥ 1` it follows from the Lipschitz hypothesis) (`nextNode` is now `Fin.clamp`; superseded by review round 1);
- the backward forms are `Rounding.exists_backward_of_forward` applied per entry/row, with
  `Δx i = θ i * x i`, `ΔA i j = θ i j * A i j`; the Float examples call the generic theorems by their
  full names (`NumLean.Tensor.dot_backward`, …);
- tests importing `Tensor.maxEntry` evals need `meta NumLean`; the `exp`/`log` budgets stay symbolic
  (`ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp`/`.log`) in the Float examples.
Left for Phase 6: the README mention of the derived results (matrix, logsumexp/softmax, interpolation).

- [done] Against the Mathlib specs via the existing transfer (`euclideanEquiv`, `matrixEquiv`):
  entrywise, sup-norm and `EuclideanSpace` forms of matrix–vector and matrix–matrix products,
  backward forms `fl(x·y) = (x+Δx)·y + e`, `fl(Ax) = (A+ΔA)x + e` (prototype `Matrix.lean`).
- Complex multiply `√2 γ₂` (prototype `Cx.mul_err`): **done in Phase 4** (s10),
  `LawfulRoundingRCOps.norm_mul_error_le` in `NumLean/Interfaces/Rounding/RCOpsNorm.lean`, together with
  the norm lemmas for addition and multiplication with approximate operands; nothing is left for Phase 5.
- [done] `logsumexp`/`softmax`: naive and max-shifted, both bound versions (uniform `ε` and spread `A`;
  the naive ones have one bound each, as in the prototype), from `ElementaryFnAccuracy` (prototype
  `Softmax.lean`, `SoftmaxShift.lean`). If NumLean has (or
  should have) `logsumexp`/`softmax` operations, prove the bounds for them; otherwise keep them as
  documented example algorithms under `NumLean/Rounding/`.
- [done] Interpolation: the clamped cell index and the exact fractional part give the 1-D linear
  interpolation bound (continuity across nodes: a cell flip near a node costs only `L·|ŝ - s|`).

### Phase 5 conventions (planner, 2026-10-22)

1. **Matrix forms.** `toRealVec`/`toRealMatrix` (the entrywise `toReal` images, equal to
   `finvecEquiv`/`matrixEquiv` of the `toReal` tensor at `Array ℝ`) live in
   `Data/Tensor/Algebra/MatrixRounding.lean`. The constants `γ(N+2)` and `matVecMul.underflowError`
   come from gemv/gemm with `α = 1`, `β = 0`. The theorems take the hypothesis `h1 : toReal (1 : R) = 1`
   (`Float.toReal_one`, `Float32.toReal_one` are public). Names: `matVecMul_error_le`,
   `matVecMul_sup_error_le`, `matVecMul_euclidean_error_le`, `matMul_error_le`,
   `matMul_sup_error_le` (Mathlib elementwise norm), `matMul_frobenius_error_le`, `dot_error_le`,
   `dot_backward`, `matVecMul_backward`. (Superseded by review round 1: `h1` is gone, the constant is
   `Rounding.gemvUnderflow`, and `toRealVec`/`toRealMatrix` live in `Data/Tensor/Algebra/ToRn.lean`.)
2. **logsumexp/softmax.** NumLean has no such operations, so they are documented example algorithms
   in `NumLean/Rounding/LogSumExp.lean` (namespace `NumLean.Rounding`) on `R^[n+1]`, summed by a
   `Fin.foldl` loop from `0`. The new max reduction is `Tensor.maxEntry` in
   `NumLean/Data/Tensor/MaxEntry.lean`. Names: `sumExp`, `logSumExpNaive`, `softmaxNaive`,
   `sumExpSub`, `logSumExp`, `softmax`. Constants: `LogSumExpNaive.sumRelError`,
   `LogSumExpNaive.sumAbsError`, `LogSumExp.termErrorOfHugeSpread`, `sumRelErrorOfHugeSpread`,
   `shiftPerturbation`, `termError`, `sumRelError` (`sumAbsError` is now `Rounding.loopUnderflow`; superseded by review round 1). Bounds: `*_error_le` (spread `A`) and
   `*_error_le_of_huge_spread` (uniform `ε`). Prototype map: `lse`→`logSumExpNaive`,
   `softmax`→`softmaxNaive`, `thetaExp`/`dExp`→`LogSumExpNaive.sumRelError`/`sumAbsError`,
   `lseShift`→`logSumExp`, `softmaxShift`→`softmax`, `vmax`→`Tensor.maxEntry`,
   `epsShift`→`termErrorOfHugeSpread`, `thetaShift`→`sumRelErrorOfHugeSpread`,
   `rhoShift`→`shiftPerturbation`, `epsRelShift`→`termError`, `thetaShiftRel`→`sumRelError`,
   `*_err_rel`→`*_error_le`, `*_err`→`*_error_le_of_huge_spread`, `matvec_err`→`matVecMul_error_le`
   and so on.
3. **Interpolation.** Toolkit `Rounding.realCellIndex`, `Rounding.nextNode` and
   `Rounding.realLinearInterp` in `Mathlib/Rounding/LinearInterp.lean`; example algorithm
   `Rounding.linearInterp` in `NumLean/Rounding/LinearInterp.lean`. Nodes are `f : R^[n+1]` at unit
   spacing and the coordinate is `s ∈ [0, n]` (the clamped index keeps every `s` memory-safe). The
   algorithm computes `k = cellIndex s n` and `t = s - floor s` (exact), then returns `f[k] + t * (f[nextNode k] - f[k])`. Bounds:
   `γ 3 (M + L) + (1 + u) η` (hypothesis `0 ≤ L` added), plus `L |s - σ|` for a perturbed coordinate
   (`linearInterp_error_le`, `linearInterp_error_le_of_perturb`). (Superseded by review round 1:
   `nextNode`/`realCellIndex` are `Fin.clamp`, and the interpolant is `Real.linearInterp` in
   `Mathlib/Analysis/LinearInterp.lean`.)
4. **Float examples** go in `Tests/MatrixRounding.lean`, `Tests/LogSumExp.lean` and
   `Tests/LinearInterp.lean`, named `Float.<theorem>_err`, with `u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵`
   (`Float.unitRoundoff_eq_two_zpow`, `Float.underflowBound_eq_two_zpow`).
   `[ElementaryFnAccuracy Float]` is an instance argument.

Exit criterion: builds, no `sorry`/axioms; each result has a `Float` example with constants.

## Phase 6: Documentation, audit, downstream notes [done]

**Status (done).** Deliverables and where they are:
- `NumLean/Interfaces/README.md`, section `## Finite-precision guarantees` (after `## Storage`): what is
  stated, rule 1, the three tiers, `### What is covered` (the catalogue of what is proved and what
  is not), trust (rule 6), order independence and `-ffp-contract=off` (rule 5), how to use a bound
  (`isFinite` at run time), and what the bounds mean.
- Audit: `Tests/Audit.lean` guards the Phase 3–5 results; the sweep for unproved-goal markers, the
  native-code decision tactic, postulates and unlimited heartbeats found only commented-out code.
  Recorded in the paragraph "Audit result (Phase 6, s3)" below.
- `### Downstream migration`: the Phase 2 and Phase 3 tables (old → new, names checked, with the
  corrections to this phase text), usage notes for `floorInt`/`cellIndex` and for `round` at `ℝ`;
  under it `#### Downstream findings` (read-only grep of the sibling projects) and
  `#### NumLeanManual chapter outline`.
- `### Upstream candidates`: the `IEEE/` correctness proofs and a provable `Float.floor`.
- `### Prototype module map`: every module of the prototype `LeanRounding` and the NumLean module
  that replaced it, or 'not ported' with the reason.
- Dropped: 'Retire the prototype: LeanRounding README points to NumLean' (owner decision C,
  2026-10-22): the prototype directory is deleted by the owner, with no replacement README.
The bullet list that follows is the original phase text, kept for reference; the sections above
supersede it where they differ (the corrections are stated in `### Downstream migration`).

- `NumLean/Interfaces/README.md`: "Finite-precision guarantees" section — rule 1, the three tiers,
  the trust statement (rule 6), `-ffp-contract=off` (rule 5), how to use a bound (check
  `isFinite` at run time to discharge the finiteness hypothesis), what the bounds mean
  (consistency in precision; worst-case, typically `~√n` pessimistic for sums).
- Audit: no axioms beyond the standard three, no `sorry`, no `native_decide`.
- Phase 2 migration table, old → new (downstream, do not edit them):
  - `[LawfulDataROps R]`, `[LawfulDataRCOps K]`, `[LawfulDataRNorm E]`, `[LawfulDataNormed*Ops E]`,
    `[LawfulDataRealModelOps R]` → `[ToReal R]` on the scalar;
  - `[LawfulRCOpsOver R K]`, `[LawfulRNormOver R E]` → nothing;
  - `LawfulDataRNorm.requiv (E := E) x` → `toReal x`;
  - `reHom z`/`imHom z` → `toReal (RCOps.re z)` / `toReal (RCOps.im z)`;
  - `ROps.toReal` → `toReal`, `ROps.ofReal` → `ToReal.ofReal`;
  - `LawfulROps.requiv_*` → `toReal_*`, `requiv_le` → `le_iff_toReal_le`;
  - theorem renames: `norm_eq_requiv_rnorm` → `norm_eq_toReal_rnorm`, `requiv_rnorm_prod*` →
    `toReal_rnorm_prod*`, `requiv_rnorm_prod_eq_norm₂` → `toReal_rnorm_prod_eq_norm₂`,
    `Tensor.requiv_inner` → `Tensor.toReal_inner`, `Tensor.requiv_rnorm` → `Tensor.toReal_rnorm`,
    `Tensor.requiv_rnorm_eq_norm₂` → `Tensor.toReal_rnorm_eq_norm₂`,
    `Tensor.norm_sq_eq_requiv_re_inner` → `Tensor.norm_sq_eq_toReal_re_inner`;
  - `LawfulRealModel` users add `[ToReal R]`;
  - `inferRCLike ℝ` is no longer instance-defeq to Mathlib's `RCLike ℝ`.
  Affected files (read-only grep of `LawfulData|requiv|ROps.toReal|LawfulRCOpsOver|LawfulRNormOver|
  reHom|imHom` over `~/Documents`, excluding `.lake`, vendored `packages`/`deps` copies of NumLean):
  SciLeanReborn: none in its own sources; only the agent worktree
  `.agentcall/scilean-reborn-generalization-plan-phase-1/SciLeanRebornTests/Generalization/Probe.lean`
  (a comment mentioning `requiv`). LeanFEM: none in its main sources; the agent scratch worktree
  `.agentcall/scratch-valuespace/` has `LeanFE/Element.lean` (`NumLean.LawfulDataRNorm.toNorm`),
  `LeanFE/Element/Theory/Classical/Specialization.lean`, `LeanFETests/Regression/BoundaryExtension.lean`,
  `LeanFETests/Regression/RelativeExactness.lean`. NumLeanAD: none. LeanFMM
  (`FastMultipoleMethod`): none.
- Phase 3 migration table, old → new (downstream, do not edit them):
  - `ROps.floor/ceil/round : R → Int` became `R → R`; use `ROps.floorInt x` for `⌊x⌋ : ℤ`
    (`ROps.floorInt (ROps.ceil x)` for `⌈x⌉`) and `ROps.cellIndex x n` for clamped indices;
  - `LawfulROps.floor_eq_toReal`/`ceil_eq_toReal`/`round_eq_toReal` → `toReal_floor`/`toReal_ceil`/
    `toReal_round`; `floor_toReal_le` → `toReal_floor_le`; `toReal_lt_floor_add_one` →
    `toReal_lt_toReal_floor_add_one`;
  - `ROps.round` at `ℝ` now rounds halves away from zero (`realRound`), not up as Mathlib's `round`;
  - downstream `ROps` instances must add `floorInt`, `cellIndex` and `minSubnormal`.
- Further downstream findings (do not edit them): LeanFMM (`FMMImplTests/Laplace3DAccuracy.lean` uses
  `Float.floor … toInt64`), SciLeanReborn, LeanFEM, LeanAMR uses of `floor`/`ceil`/`round`;
  NumLeanManual chapter outline.
- Upstream candidates: core lemmas that `Float.Model` ops round correctly (the `IEEE/` proofs),
  a provable `Float.floor`.
- Retire the prototype (dropped): owner decision of 2026-10-22, option (C). `~/Documents/LeanRounding`
  will be deleted; it is not touched and there is no replacement README. The module map below
  records where each prototype module went.

Audit result (Phase 6, s3). `Tests/Audit.lean` (`#audit_numlean_...`) checks every safe constant
defined in a `NumLean`/`NumLean.*` module for dependencies outside `propext`, `Classical.choice`,
`Quot.sound`: no unproved-goal marker, no native-code decision postulate, no declared postulate. It has
a lower bound on the number of constants and a guard list that now includes the Phase 3–5 results
(`isRoundingModel`, the `Float`/`Complex64` rounding instances, `toReal_floorToIntegral`,
`tensorGemv_error_le`, `rnorm_error_le`, `matVecMul_error_le`, `dot_backward`,
`logSumExp_error_le_of_huge_spread`, `linearInterp_error_le`). It passed in `lake build Tests`. A
text grep over `NumLean/`, `Tests/`, `Benchmarks/` and the root `.lean` files for the unproved-goal
markers, the native-code decision tactic, postulate declarations and the unlimited-heartbeats option
found only commented-out code (9 lines in `NumLean/`, all `--` comments), nothing live. `Tests/` and
`Benchmarks/` are covered by the grep only: the audit sees library modules only.

### Downstream migration

These tables are for downstream maintainers (SciLeanReborn, LeanFEM, LeanFMM, LeanAMR, NumLeanAD and
others). NumLean keeps **no compatibility aliases**: the old names are gone and the new ones are
the only API. Every new name below was checked with `#check` in a scratch file (not committed).
Corrections to the phase-text list: the lemma `toReal_floor_le`/`toReal_lt_toReal_floor_add_one`
exist twice, as `NumLean.LawfulROps.*` (exact real model, no finiteness hypothesis) and as
`NumLean.LawfulRoundingROps.*` (finite `x`, e.g. `Float`); `toReal_rnorm_prod` and
`toReal_rnorm_prod_eq_norm₂` live directly in `NumLean`, `norm_eq_toReal_rnorm` is
`NumLean.norm_eq_toReal_rnorm`; `LawfulROps.requiv` still exists, now as the equivalence
`R ≃ ℝ` (`NumLean.LawfulROps.requiv`), only the `requiv_*` lemmas were renamed.

**Phase 2 (scalar bridge `toReal`)**

| old | new | note |
|---|---|---|
| `[LawfulDataROps R]`, `[LawfulDataRCOps K]`, `[LawfulDataRNorm E]`, `[LawfulDataNormed*Ops E]`, `[LawfulDataRealModelOps R]` | `[ToReal R]` on the scalar (`NumLean.ToReal`) | the data-level lawful classes are gone |
| `[LawfulRCOpsOver R K]`, `[LawfulRNormOver R E]` | nothing | drop the hypothesis |
| `LawfulDataRNorm.requiv (E := E) x` | `NumLean.ToReal.toReal x` (`toReal x`) | |
| `reHom z`, `imHom z` | `toReal (NumLean.RCOps.re z)`, `toReal (NumLean.RCOps.im z)` | |
| `ROps.toReal` | `NumLean.ToReal.toReal` | |
| `ROps.ofReal` | `NumLean.ToReal.ofReal` | needs `[Zero R]` |
| `LawfulROps.requiv_*` | `NumLean.LawfulROps.toReal_*` (e.g. `toReal_add`, `toReal_mul`, `toReal_zero`) | |
| `LawfulROps.requiv_le` | `NumLean.LawfulROps.le_iff_toReal_le` | |
| `norm_eq_requiv_rnorm` | `NumLean.norm_eq_toReal_rnorm` | |
| `requiv_rnorm_prod*` | `NumLean.toReal_rnorm_prod`, `NumLean.toReal_rnorm_prod_sq` | |
| `requiv_rnorm_prod_eq_norm₂` | `NumLean.toReal_rnorm_prod_eq_norm₂` | |
| `Tensor.requiv_inner` | `NumLean.Tensor.toReal_inner` | |
| `Tensor.requiv_rnorm` | `NumLean.Tensor.toReal_rnorm` | |
| `Tensor.requiv_rnorm_eq_norm₂` | `NumLean.Tensor.toReal_rnorm_eq_norm₂` | |
| `Tensor.norm_sq_eq_requiv_re_inner` | `NumLean.Tensor.norm_sq_eq_toReal_re_inner` | |
| `LawfulRealModel` users | add `[ToReal R]` | `NumLean.LawfulRealModel` takes `[ToReal R]` |
| `inferRCLike ℝ` as Mathlib's `RCLike ℝ` | `NumLean.inferRCLike ℝ` is only propositionally equal | no longer instance-defeq; rewrite with `ToReal.ofReal_real`/`LawfulROps.requiv` |

**Phase 3 (floor, ceil, round)**

| old | new | note |
|---|---|---|
| `ROps.floor/ceil/round : R → Int` | `NumLean.ROps.floor/ceil/round : R → R` | integral-valued scalars |
| `⌊x⌋ : ℤ` via `ROps.floor x` | `NumLean.ROps.floorInt x` | |
| `⌈x⌉ : ℤ` via `ROps.ceil x` | `NumLean.ROps.floorInt (NumLean.ROps.ceil x)` | |
| clamped cell index by hand | `NumLean.ROps.cellIndex x n : Fin (n + 1)` | clamps to `0..n`, NaN gives `0` |
| `LawfulROps.floor_eq_toReal` | `NumLean.LawfulROps.toReal_floor` | |
| `LawfulROps.ceil_eq_toReal` | `NumLean.LawfulROps.toReal_ceil` | |
| `LawfulROps.round_eq_toReal` | `NumLean.LawfulROps.toReal_round` | |
| `floor_toReal_le` | `NumLean.LawfulROps.toReal_floor_le` | finite-`x` form: `NumLean.LawfulRoundingROps.toReal_floor_le` |
| `toReal_lt_floor_add_one` | `NumLean.LawfulROps.toReal_lt_toReal_floor_add_one` | finite-`x` form in `NumLean.LawfulRoundingROps` |
| `ROps.round` at `ℝ` (Mathlib `round`, halves up) | halves away from zero, `NumLean.realRound` | `round (-5/2 : ℝ) = -2` before, `-3` now |
| `ROps` instances | add `floorInt`, `cellIndex`, `minSubnormal` | new fields of `NumLean.ROps`; their laws are `LawfulROps.floorInt_eq`, `cellIndex_eq`, `toReal_minSubnormal` |

Usage notes. `ROps.floorInt` at `Float` is model code (about 2 µs per element, Phase 3 benchmark), so
hot integer uses should use `ROps.cellIndex` (clamped, fast) or, at concrete `Float`, core's
`Float.floor` followed by `Float.toInt64`. The `ℝ` instance of `round` changed at the halves (see
the table): code that relied on Mathlib's `round` at `ℝ` through `ROps.round` must not.

#### Downstream findings

Read-only grep of the sibling projects on 2026-10-22; nothing outside this repository was changed.
Projects: `~/Documents/{FastMultipoleMethod,SciLeanReborn,LeanFEM,LeanAMR,NumLeanAD,NumLeanManual}`.
Command, run in each project directory (`--include='*.md'` added to find plan notes; `.agentcall`
holds agent worktrees and vendored NumLean copies, listed separately below):

```
grep -rnE --include='*.lean' --include='*.md' --exclude-dir={.lake,packages,deps,.git,.agentcall} \
  'LawfulData|requiv|ROps\.toReal|LawfulRCOpsOver|LawfulRNormOver|reHom|imHom|ROps\.(floor|ceil|round)|floor_eq_toReal|ceil_eq_toReal|round_eq_toReal|floor_toReal_le|toReal_lt_floor_add_one|Float\.(floor|ceil|round)' .
```

Per project (main sources, then notes, then worktrees). "Breaks" means: does not compile against
the Phase 2/3 NumLean. Hot-path cost: `ROps.floorInt` at `Float` is model code, about 2 µs per
element (Phase 3 benchmark); `ROps.floor/ceil/round : R → R` are as fast as `Float.floor` & co.

**FastMultipoleMethod (main sources)**

| file:line | what | breaks? | replacement |
|---|---|---|---|
| `FastMultipoleMethod/Impl/Laplace3D/Ops.lean:681` | `m2lKeyCoord … : Int := ROps.round ((b - a) / ht / fine)` | yes: `ROps.round` is now `R → R`, no coercion to `Int` | `ROps.floorInt (ROps.round ((b - a) / ht / fine))`. The argument is integer-valued up to rounding (octree centres), so `round` then `floorInt` keeps the old meaning; at the exact halves `ℝ` now rounds away from zero (`realRound`), which the key does not hit |
| `…/Ops.lean:687` | `scale := if 1 ≤ ρ then ROps.round ρ else -ROps.round (1 / ρ)` (an `Int` field) | yes, same reason | `ROps.floorInt (ROps.round ρ)` and `-ROps.floorInt (ROps.round (1 / ρ))` |
| `…/Ops.lean:661–664` | docstring of `M2LKey` naming `ROps.round` | no | keep, optionally say `ROps.floorInt (ROps.round …)` |

Cost: `m2lKey` is called once per planned M2L pair (`Impl/Flat/Laplace3D.lean:173`), with four
`ROps.round` per call. With `floorInt` that is about 4 × 2 µs = 8 µs per pair, which matters for
10⁶ pairs (about 8 s). The `Int` is only the hash key, so a concrete-`Float` path avoids it:
`(Float.round x).toInt64.toInt` (core `Float.round` is the same C `round`, ties away from zero,
as `ROps.round`) or a `Float`-only specialization of `m2lKeyCoord`. If the generic `R` is kept,
`floorInt` is the only correct generic form (decision for the FMM owner; NumLean has no faster
generic integer conversion by design, Phase 3).

| file:line | what | breaks? | replacement |
|---|---|---|---|
| `FMMImplTests/Laplace3DAccuracy.lean:83` | `(Float.floor (Float.log10 x)).toInt64.toInt` | no: core `Float` API | unchanged. The NumLean equivalent, if wanted, is `ROps.floorInt (Float.log10 x)` (slow) or `ROps.floor (Float.log10 x)` followed by core's `toInt64` (fast, `Float` only) |
| `FMMImplTests/Main.lean:404` | `Float.round (Float.log2 …)` then `toUInt64.toNat` | no: core API | unchanged |

Notes (not code): `ai/notes/fmm_laplace3d_refinement_plan.md:272, 402, 1028` and
`ai/notes/fmm_laplace3d_plan.md:584–586` mention `ROps.round`. The claim `ROps.round = round` "by
`rfl`" (refinement plan 402, 1028) is no longer true at `ℝ`: it is `NumLean.realRound`
(`LawfulROps.toReal_round`); the integer-valued arguments of the keys are unaffected.
Worktrees: `.agentcall/fmm-laplace3d-plan-{core,phase-1…phase-5}` are copies of the same
files (the `Ops.lean` hits above in core and phases 2–5; `Main.lean` in all six;
`Laplace3DAccuracy.lean` in core and phases 3–5); `.agentcall/NumLean` is a vendored copy.

**LeanAMR (main sources)**

| file:line | what | breaks? | replacement |
|---|---|---|---|
| `LeanAMR/Interpolate/Internal/Impl/Basic.lean:48` | `splineWeights`, degree 0: `(ROps.floor (s + 0.5), #[1])`, first element as `Int` | yes (`R` instead of `Int`) | `(ROps.floorInt (s + 0.5), #[1])` |
| `…/Basic.lean:50, 54, 58` | `let i := ROps.floor s` (or `s + 0.5`); then `s - (i : R)` and the result `Int` | yes: `(i : R)` is an `Int` cast and `i` is returned as `Int` | keep `i : R := ROps.floor s` (exact, fast) for `f := s - i`, and the `Int` for the pair is `ROps.floorInt i` (cost below); or compute `i` once as `Int` with `ROps.floorInt s` and keep `(i : R)` |
| `…/Basic.lean:189` | `Pos.ofFn fun a => ROps.floor ((x.getN … - g.origin[a]) / g.h₀ * scale)` (an `Int` coordinate) in `binPoints` | yes | `ROps.floorInt (…)` |

`ROps.cellIndex` does not fit either place. It clamps to `0..n` and returns `Fin (n + 1)`, but
`splineWeights` needs the unclamped `Int` (the stencil start `i - 1` can be negative, and the
caller at line 109–113 drops out-of-range entries `0 ≤ i < ext`), and `binPoints` passes the
coordinate to `BlockTopology.locate`, which returns `none` for points outside the domain; clamping
would silently put them in the edge block. So `floorInt` is needed, or `Float`-only
`Float.floor` + `toInt64`. Cost: both are hot (once per point per axis per spline evaluation, and
once per point per axis in `binPoints`), so at 2 µs each `floorInt` is too slow for the particle
loops; the recommended form is a concrete-`Float` specialization with core's `Float.floor` and
`toInt64`, keeping the generic `R` only for the proofs. Same decision as in FMM.
No Phase 2 names. No worktrees.

**SciLeanReborn**

  - Main sources: no hit for the Phase 2/3 names. `SciLeanRebornTests/ODE.lean:697, 698, 735` use
    `Float.floor`/`Float.round` (core API, not `toInt64`): unaffected.
  - Notes: `ai/notes/scilean_reborn_plan.md:269` and `ai/notes/design.md:842` plan
    "uniform grids by `ROps.floor` with clamping": this is exactly `ROps.cellIndex x n` (clamped
    `Fin (n + 1)`, fast), the intended use. `ai/notes/design.md:1443, 1544` mention `requiv`
    (historical; `requiv` is now `toReal` for the scalar bridge, `LawfulROps.requiv` the equivalence).
  - Worktrees: `.agentcall/scilean-reborn-generalization-plan-{core,phase-1…phase-5}` have
    `SciLeanRebornTests/Generalization/Probe.lean` (lines 487, 488, 692, 693, 706, 707, 717, 834, 968,
    969: `requiv`, `requiv_rnorm_prod_eq_norm₂`, `LawfulDataNormedAddGroupOps`, `LawfulRNormOver`,
    `LawfulRNormOver.requiv_eq`; replacement: `toReal`, `toReal_rnorm_prod_eq_norm₂`, `[ToReal ℝ]`
    dropped for `ℝ`, nothing for `LawfulRNormOver`) and, in core and phases 3–5,
    `SciLeanRebornTests/ValuesGeneral.lean:273, 345` (`LawfulRNormOver.requiv_eq (R := ℝ) (E := ℂ^[I])`:
    use `NumLean.norm_eq_toReal_rnorm`). The `.agentcall/scilean-reborn-{findiff,ode,stiff}-plan-*`
    worktrees and `.agentcall/pin` have only the `ODE.lean` `Float.floor`/`Float.round` lines (core
    API). `.agentcall/NumLean` is a vendored copy.

**LeanFEM**

  - Main sources: no hit for the Phase 2/3 names. `LeanFETests/Bench/Poisson.lean:182, 187, 194` use
    `Float.floor`/`Float.round` with `toInt64`/`toUInt64` (core API): unaffected.
  - Worktrees: `.agentcall/scratch-valuespace/` has `LeanFE/Element.lean:150`,
    `LeanFE/Element/Theory/Classical/Specialization.lean:32`,
    `LeanFETests/Regression/BoundaryExtension.lean:19` and
    `LeanFETests/Regression/RelativeExactness.lean:17`, each opening
    `NumLean.LawfulDataRNorm.toNorm NumLean.LawfulDataRNorm.toMetricSpace` (the class is gone;
    the norm/metric on a `ToReal` scalar comes from `NumLean.norm_eq_toReal_rnorm`; the
    maintainer decides how to replace the `toNorm`/`toMetricSpace` bridges). The
    `.agentcall/leanfem-scileanreborn-alignment-plan-*`, `.agentcall/leanfe-vertical-slice-plan-*`
    and `.agentcall/SciLeanReborn` worktrees have only the core-API `Float.floor`/`Float.round`
    lines. `.agentcall/NumLean` is a vendored copy.

**NumLeanAD**: no hit in main sources or in its worktrees (only the vendored `.agentcall/NumLean`).

**NumLeanManual**

| file:line | what | breaks? | replacement |
|---|---|---|---|
| `NumLeanManual/NumLeanDesign.lean:268` | prose `{name}`LawfulDataRealModelOps`` ("extends the scalar data-model interface") | yes: the Verso `{name}` role fails on a missing constant | rewrite the sentence: `LawfulRealModelOps` adds the laws on top of `[ToReal R]` (`NumLean.ToReal`), the exact real a scalar represents; `LawfulRealModel` bundles them |

Also, not matched by the grep patterns: `NumLeanManual/Reasoning.lean:111, 118, 133, 149` and
`NumLeanDesign.lean:269–275` use `LawfulRealModel`/`LawfulRealModelOps`, which now take
`[ToReal R]` (Phase 2 table): add `[ToReal R]` to the `variable`/binder lists there.

**Not matched by the grep, but to re-check when each project is next built**: downstream `ROps`
instances must add `floorInt`, `cellIndex`, `minSubnormal` (no downstream project defines its own
`ROps` instance: grep `instance … ROps` found none in the main sources).

#### NumLeanManual chapter outline

Proposed chapter **"Finite-precision guarantees"** (file `NumLeanManual/FinitePrecision.lean`,
`tag := "finite-precision"`). It follows `NumLean/Interfaces/README.md` §"Finite-precision
guarantees" (s1/s2). Place: after `Reasoning` and before `LoopsAndFolds` in
`NumLeanManual.lean` (the `{include 0 …}` list: …, `FittingALine`, `Reasoning`,
**`FinitePrecision`**, `LoopsAndFolds`, `NumLeanDesign`, …). `Reasoning` is where it belongs: its
intro says its exact-model theorem "does not establish a floating-point error bound", and the new
chapter is the answer. Also add one pointer from `Reasoning` ("What has been proved?") and one from
`ScalarTypes` ("See precision without relying on the printer"), and a line in the top-level
"Choose a path" list ("Need an error bound for a `Float` computation? Read …").

  1. **What a bound says.** `|toReal computed - exact| ≤ C u + C' η`; `toReal`; `u` and `η` at `Float`
     (`2⁻⁵³`, `2⁻¹⁰⁷⁵`) and `Float32`; `γ k`. Evaluate `unitRoundoff Float` in a `leanOutput` block.
  2. **Which statements are allowed.** Rule 1: true for every IEEE evaluation, any order, with or
     without FMA; why there are no exact `Float` algebra instances and exact algebra stays at `ℝ`.
  3. **The three tiers.** Standard model for `+ - * /`; `sqrt`, exact operations, literals, `pi`;
     elementary functions as the assumption `ElementaryFnAccuracy` (and why there is no `Float`
     instance).
  4. **Using a bound at run time.** The `isFinite` check and the `safeAdd` example from
     `Tests/Rounding.lean` (`#eval` on a finite and an overflowing sum), discharging side
     conditions `(n + 2) u < 1` with `norm_num` and the `_eq_two_zpow` lemmas.
  5. **Worked example: a matrix–vector product.** `Float.matVecMul_err` from `Tests/MatrixRounding.lean`:
     state it, apply it to a concrete `Float^[3, 3]` and `Float^[3]` with a finite result, read the
     bound as a number. A shorter variant with `tensorDot`/`dot_error_le` from `Tests/TensorRounding.lean`.
  6. **Reading the constants.** Worst case; `γ(n - 1) ≈ n u` against typical `√n u`; growth in `n`;
     pairwise versus sequential summation (`SumTree.pairwise`/`sequential`); consistency in
     precision (limit `u, η → 0` is the `ℝ` result); nothing is claimed when the result is not finite.
  7. **Order independence and FMA.** Any summation tree; why the C kernels are covered; the
     `-ffp-contract=off` requirement and where it is set.
  8. **Derived results at a glance.** `rnorm`, matrix norms, `logSumExp`/`softmax` (and that the
     elementary-function ones take `[ElementaryFnAccuracy R]`), 1-D linear interpolation: a table
     with the theorem name and the shape of each bound.
  9. **What is trusted.** `Float.Model`, the C operators, tier-3 assumptions, the `implemented_by`
     `floor`/`ceil`/`round`; `#print axioms` on a rounding theorem (the manual's `Reasoning` chapter
     already shows the audit idiom).
  10. **What is not covered.** `TensorScatterAddOps`, complex division, FMA, compensated summation,
      libm accuracy.

### Upstream candidates

For Lean core (or Mathlib/Batteries); nothing is upstreamed in this plan. Names are taken from the
files and were grepped. All live in `Float.Model.UnpackedFloat` (or `Float.Model`/`Float`, as noted),
so they already sit in core's namespaces.

**1. The `IEEE/` correctness proofs: `Float.Model` operations round correctly.**

- `IEEE/Mantissa.lean` (`…UnpackedFloat.ExtendedMantissa`): `approximates_exact`,
  `Approximates.shiftRight`, `Approximates.abs_roundedMantissa_sub_le`, `approximates_ofFraction`:
  the guard/sticky-bit calculus under everything else.
- `IEEE/Round.lean`: `roundWithAccuracy_isCanonical`, `abs_toReal_roundWithAccuracy_sub_le`: rounding
  to the format is canonical and within the accuracy bound.
- `IEEE/Pack.lean`: `unpack_isCanonical`, `unpack_pack_finite`, `unpack_pack_finite_of_fitsExponentRange`,
  `unpack_pack_resign`, `unpack_pack_unpack`: bit patterns and the unpacked form agree.
- `IEEE/Ops.lean`: `toReal_add_error_le`, `toReal_sub_error_le`, `toReal_mul_error_le`,
  `toReal_div_error_le`, `unpack_pack_of_isFinite`: the four operations, relative error `u` plus the
  underflow term.
- `IEEE/Sqrt.lean`: `toReal_sqrt_error_le`.
- `IEEE/Compare.lean`: `compare_eq_some_compare_toReal`, `le_iff_toReal_le`, `lt_iff_toReal_lt`.
- `IEEE/OfScientific.lean`: `toReal_ofScientific_error_le`, `unpack_pack_finite_of_lt`.
- `Float64/Bits.lean`: `Float.Model.ofBits_toBits`, `Float.ofBits_toBits` (and `toBits_injective`).

What a core PR needs:
- The statements use `ℝ` (`toReal`), and core does not depend on Mathlib. Either restate over `ℚ`
  or integer mantissa and exponent (`m * 2^e`) and re-prove, or home the theorems in Mathlib or
  Batteries. The `ℝ`-free restatement is the real work; the proofs are about the same.
- Private helpers (lines with `private` per file: 23 in `Floor`, 8 in `Ops`, 7 in `Round`, 3 each in
  `OfScientific` and `Pack`, 1 each in `Sqrt` and `Compare`, none in `Mantissa`) would be made public,
  or stay private inside the PR.
- `IsCanonical`, `Accuracy` and `Format` appear in the hypotheses of most theorems; the PR must carry
  those definitions too if core lacks them.

**2. A provable `Float.floor`/`ceil`/`round`.**

- Core's `Float.floor`/`ceil`/`round` are opaque externs with no `Float.Model` body, so nothing about
  them can be proved. NumLean's `NumLean.Float.exactFloor`, `exactCeil`, `exactRound`
  (`Float64/Floor.lean`) give them the model bodies `floorToIntegral`/`ceilToIntegral`/
  `roundToIntegral` with a trusted `implemented_by` onto the C call; the exactness theorems are in
  `IEEE/Floor.lean` (`toReal_floorToIntegral`, `toReal_ceilToIntegral`, `toReal_roundToIntegral`,
  `isFinite_ceilToIntegral`, `isFinite_roundToIntegral`, `unpack_pack_floorToIntegral`).
- Upstreaming them as `Float.Model` operations (so that `Float.floor` itself has a body) would
  remove NumLean's one trusted `implemented_by` for these.
- A bit-level `@[csimp]` compiled path was measured and rejected in Phase 3 (1.05–1.9× slower than
  the C call, see the Phase 3 benchmark); upstream would keep the C call as the compiled code.

### Prototype module map

Every module of the prototype `LeanRounding` (HEAD `52eb66b`, Lean sources identical to `1d7c43f`),
read-only, and what replaced it. Paths are relative to `NumLean/` unless marked `Tests/` or
`Benchmarks/`; the prototype's `RoundingModel` became `Rounding.IsRoundingModel`/`ROps`.

| prototype | NumLean | note |
|---|---|---|
| `LeanRounding.lean` (aggregate) | `Mathlib/Rounding.lean`, `Data/Scalars/IEEE.lean`, `Interfaces/Rounding.lean` | split by layer |
| `LeanRounding/Model.lean` | `Mathlib/Rounding/Model.lean`, `Interfaces/Rounding/ROps.lean` | the pure-ℝ `IsRoundingModel` structure and the `LawfulRoundingROps` class; the bridge is `LawfulRoundingROps.isRoundingModel` |
| `LeanRounding/Gamma.lean` | `Mathlib/Rounding/Gamma.lean` | same name |
| `LeanRounding/SumTree.lean` | `Mathlib/Rounding/SumTree.lean` | same name |
| `LeanRounding/SumOrders.lean` | `Mathlib/Rounding/SumOrders.lean` | same name |
| `LeanRounding/Approx.lean` | `Mathlib/Rounding/Approx.lean` | same name |
| `LeanRounding/Dot.lean` | `Mathlib/Rounding/Loop.lean`, `Mathlib/Rounding/Kernels.lean` | loop sums and dot; the dot over a summation tree is covered through the loop bound |
| `LeanRounding/BLAS.lean` | `Mathlib/Rounding/{Loop,Kernels}.lean`, `Mathlib/Analysis/SpecialFunctions/Sqrt.lean`, `Interfaces/Rounding/TensorRingOps.lean`, `Data/ArrayType/TensorRounding.lean`, `Data/Tensor/Algebra/Rounding.lean` | the standalone `Fin n → R` model is gone; bounds are now fields of `LawfulRoundingTensorRingOps` proved once for the generic kernel bodies (`ArrayType.lawfulRoundingTensorRingOps`); `nrm2` is `rnorm` in `Data/Tensor/Algebra/Rounding.lean` (`‖toRn x‖`); `RoundingModelZero` (`0 + a` exact) is no longer a separate class: `toReal 0 = 0` and `zero_add_exact` are fields of `IsRoundingModel`, supplied by `LawfulRoundingROps.isRoundingModel`, and no kernel takes a `hzero_add` hypothesis (the first version of this port did; superseded by review round 1) |
| `LeanRounding/Matrix.lean` | `Mathlib/Analysis/{Backward.lean,Normed/AbsBounds.lean}`, `Data/Tensor/Algebra/{MatrixRounding,ToRn,Equiv}.lean` | matrix, backward and norm forms against `*ᵥ`/`*` on `toRealVec`/`toRealMatrix` (defined in `ToRn.lean`) |
| `LeanRounding/Complex.lean` | `Interfaces/Rounding/{RCOps,RCOpsNorm,RCOpsLoop,ComplexTensorRingOps}.lean`, `Data/ArrayType/ComplexTensorRounding.lean`, `Data/Scalars/Complex64/Rounding.lean`, `Data/Scalars/Complex32/Rounding.lean` | the pair model `Cx` is replaced by the real `Complex64`/`Complex32` instances |
| `LeanRounding/Ops.lean` (`ElemOps`) | `Interfaces/Rounding/ROps.lean`, `Interfaces/Rounding/Elem.lean` | `ElemOps` is `ROps` itself; tier-3 is `ElementaryFnAccuracy` in `Elem.lean` |
| `LeanRounding/Float.lean` | `Data/Scalars/Float64/Rounding.lean`, `Data/Scalars/Float32/Rounding.lean` | `LawfulRoundingROps Float`/`Float32` |
| `LeanRounding/FloatBasic.lean` | `Data/Scalars/Float64/Rounding.lean`, `Data/Scalars/Float32/Rounding.lean` | `sqrt`, `abs`, comparisons, `max`/`min`, literals, `pi` laws |
| `LeanRounding/Decide.lean` | `Interfaces/Algebra/RCLike/Basic.lean`, `Data/Scalars/IEEE/Basic.lean` | the finiteness predicate is the `Prop` `ROps.IsFinite x` (`RCOps.IsFinite z` for complex scalars, `UnpackedFloat.IsFinite` on the model side), decidable by the `Bool` test `isFinite`; statements use it instead of `isFinite x = true` (review round 1) |
| `LeanRounding/Round.lean` | `Data/Scalars/IEEE/Floor.lean`, `Data/Scalars/Float64/Floor.lean`, `Data/Scalars/Float32/Floor.lean`, `Tests/ExactFloor.lean` | exactness of floor/ceil/round on the model |
| `LeanRounding/FloorImpl.lean` | not ported | the bit-level `floorBits` path was rejected by rule 7 (1.05–1.9× slower than the C call); the candidates are kept in `Benchmarks/FloorBenchmark.lean`; the `floorToIntegral` model bodies live in `IEEE/Floor.lean` |
| `LeanRounding/Softmax.lean` | `Mathlib/Analysis/SpecialFunctions/ExpLog.lean`, `Rounding/LogSumExp.lean` | naive versions |
| `LeanRounding/SoftmaxShift.lean` | `Mathlib/Analysis/SpecialFunctions/ExpLog.lean`, `Rounding/LogSumExp.lean`, `Data/Tensor/MaxEntry.lean` | max-shifted algorithms; the max comes from `MaxEntry` |
| `LeanRounding/Examples.lean` | `Tests/Rounding.lean`, `Tests/TensorRounding.lean`, `Tests/MatrixRounding.lean`, `Tests/LogSumExp.lean`, `Tests/LinearInterp.lean` | `Float` examples, now one per result |
| `LeanRounding/IEEE.lean` (aggregate) | `Data/Scalars/IEEE.lean` | |
| `LeanRounding/IEEE/Compare.lean` | `Data/Scalars/IEEE/Compare.lean` | same name |
| `LeanRounding/IEEE/Mantissa.lean` | `Data/Scalars/IEEE/Mantissa.lean` | same name |
| `LeanRounding/IEEE/OfScientific.lean` | `Data/Scalars/IEEE/OfScientific.lean` | same name |
| `LeanRounding/IEEE/Ops.lean` | `Data/Scalars/IEEE/Ops.lean` | same name |
| `LeanRounding/IEEE/Pack.lean` | `Data/Scalars/IEEE/Pack.lean` | same name |
| `LeanRounding/IEEE/Round.lean` | `Data/Scalars/IEEE/Round.lean` | same name |
| `LeanRounding/IEEE/Sqrt.lean` | `Data/Scalars/IEEE/Sqrt.lean` | same name |
| `Bench/Floor.lean`, `Bench/Floor2.lean` | `Benchmarks/FloorBenchmark.lean`, `Benchmarks/floorBenchmark.sh` | merged into one benchmark and its script |

NumLean modules with no prototype counterpart: `Mathlib/Analysis/LinearInterp.lean`,
`Rounding/LinearInterp.lean` (interpolation), `Interfaces/Rounding/RCOpsLoop.lean` and
`Data/ArrayType/TensorRounding.lean` as generic kernels, `Data/Scalars/IEEE/Basic.lean`
(`UnpackedFloat.IsFinite`, `Sign`/`Format` lemmas, `Format.unitRoundoff`/`underflowBound`),
`Mathlib/Analysis/SpecialFunctions/Reference.lean` (`realAtan2`, `realCbrt`, `realRound`,
`complexSqrt`), `Mathlib/Data/Real/Scientific.lean` (`scientificValue`),
`Mathlib/Data/{Nat/Log2,Int/Floor,Int/Abs}.lean` (generic number facts), `Data/Tensor/Algebra/ToRn.lean`, `Data/Scalars/IEEE/Floor.lean` beyond the
prototype's `Round`, the instances `Data/Scalars/{Float64,Float32}/TensorRounding.lean` and
`Data/Scalars/Complex*/TensorRounding.lean`, and `Tests/Audit.lean`.


## Review round 1 (Tomáš, 2026-10-22)

Review comments on PR #5 (comment-373). Commit 8e2eef4 already renames `flatReal` to `toRn` and moves it to
`Data/Tensor/Algebra/ToRn.lean` (only `[ToReal K]`); the steps below build on it.

### Principles

1. `XOps` classes carry the data plus every law that holds for all instances, floats included, stated
   literally (no `toReal`, no order, no exactness) with default proofs `by intros; rfl`, like `ArrayType`
   without `LawfulArrayType`. `Lawful*` classes carry only the laws floats violate. A law is never a
   hypothesis of a theorem.
2. Statements are readable: `let`-named constants, Mathlib images (`‖toRn x‖`, `toRealMatrix A *ᵥ …`)
   instead of index sums, `IsFinite x` instead of `isFinite x = true`, no `(R := R) (K := R)` noise.
3. No duplicates, neither inside the PR nor of Mathlib.
4. Everything lives in the file it belongs to.
5. Missing vocabulary gets added (names for constants, maps, index expressions).

### Out of scope (separate plans after the merge)

- The generic IEEE-binary layer that removes the Float64/Float32 and Complex64/32 copies, including generic
  `max/min_exact`, `toReal_of_unpack_pack`, and moving `UnpackedFloat.floorInt…` out of Float64.
- The NumLean-wide redesign of the Tensor ↔ Mathlib equivalences. In this round only `toCn` and the move of
  `toRealVec`/`toRealMatrix` touch the equivalences.

### Design decisions of this round

- `RCOps (R : outParam _) (K) [FieldOps R]` takes R's arithmetic as an instance parameter, and
  `ROps R extends FieldOps R, RCOps R R`. Lean merges the two `FieldOps R` paths (checked on a mock).
- The laws that are false on real scalars (`im (make a b) = b`, `im (-z) = -im z`, `im (star z) = -im z`;
  `im` is the constant `+0` and `-(+0) = -0`) live in the Prop mixin `ComplexPairOps R K`.
- `RCOps` gets the literal laws `rnorm z = cabs z`, `smul r z = make (r * re z) (r * im z)`,
  `re (make a b) = a`, `make (re z) (im z) = z`, `algebraMap r = make r 0`, `star z = make (re z) (-im z)`,
  `re_zero/re_add/re_sub/re_neg/re_star`, `im_zero/im_add/im_sub`. `ROps` gets `im x = 0`, `make x y = x`,
  `I = 0`, `algebraMap x = x`, `smul x y = x * y`, `star x = x`, `cabs x = abs x`, and `cexp/csin/…` equal the
  real ones. The redundant `LawfulROps`/`LawfulRCOps` fields become theorems.
- `hre`, `hstar`, `h1 : toReal 1 = 1` (a `toReal_one` field of `LawfulRoundingROps`), `hzero`/`hzero_add`
  (fields of `IsRoundingModel`) and `hη` (one format lemma) disappear from the statements.
- `LawfulRoundingROps` has one field `isRoundingModel`; a generic instance `LawfulROps → LawfulRoundingROps`
  with `u = η = 0` replaces the copied fields. `LawfulRCLikeOps` is deleted.
- `ElementaryFn`: one theorem `LawfulROps.eval_eq_ofReal` proved by `cases f` replaces the 18 `*_eq_ofReal`
  fields.
- New names: `ROps.IsFinite`, `RCOps.IsFinite`, `UnpackedFloat.IsFinite` (Prop, `Decidable`, simp lemma
  `isFinite_eq_true_iff`), `Rounding.GammaValid u n`, `Tensor.atLayout xs m i` (`at` is a Lean keyword, so
  `Tensor.at` is not possible), `cmulRelErr`, `cmulAbsErr`, `cdotAbsErr`, `Rounding.loopUnderflow`,
  `Rounding.gemvUnderflow`, `Rounding.dotLoop`, `Format.unitRoundoff`, `Format.underflowBound`, `toCn`,
  `toComplexVec`, `toComplexMatrix`, `ROps.machinePrec R`.
- The non-rounding real-analysis files (`Norm`, `Sqrt`, `ExpLog`, `Backward`, `LinearInterp`) move to
  `NumLean/Mathlib/Analysis/…` (namespaces `Real`/`Complex`), and `Data/Scalars/IEEE/Basic.lean` is created
  for the scattered `Sign.*`/`Format.*` lemmas.
- `foldl_max_spec` moves to `Mathlib/Rounding/Loop.lean` in toolkit form.

### Step list [done]

All steps are done. The program that ran the round numbered them differently (it split some lines and
merged others), so the numbers below are the plan's, not the commits'. Deviations from the plan:
`layout_id_fromFin` and `fromFin_leaf` are in `Interfaces/TensorIndexType.lean` (an import cycle keeps
them out of `Tensor/Layout.lean` and `FinHTuple/Basic.lean`); `FinHTuple.ofEntry` and the
`entries` sums are in `FinHTuple/Fold.lean`; `Tensor.atLayout` is in `Tensor/Basic.lean`;
`ROps.machinePrec` is the existing class projection (used as `ROps.machinePrec (R := R)`); `hη` is
replaced by the format hypothesis `spec.mantissaBits ≤ 2 ^ spec.exponentBits` because the cut-off
lemma is false for formats with very few exponent bits; the `ℂ` exact `tensorDot` test is dropped.


- r2: `RCOps`/`ROps` get the literal laws and the `FieldOps` instance parameter; `ComplexPairOps` mixin; ℝ/ℂ and Float instances.
- r3: `LawfulROps`/`LawfulRCOps` fields that are now redundant become theorems; update the naming rule in `Interfaces/README.md`.
- r4: `ElementaryFn`: `LawfulROps.eval_eq_ofReal` by `cases f`; delete the 18 fields.
- r5: `LawfulRoundingROps`: field `isRoundingModel`, `toReal_one`, generic instance `LawfulROps → LawfulRoundingROps`; delete `LawfulRCLikeOps`.
- r6: `IsRoundingModel` gets the `hzero`/`hzero_add` fields; remove them from `Loop.lean` and `Kernels.lean`.
- r7: `ROps.IsFinite`, `RCOps.IsFinite`, `UnpackedFloat.IsFinite`; restate laws and theorems with them.
- r8: Remove `hre`, `hstar`, `h1`, `hη` hypotheses from the statements.
- r9: `ROps.machinePrec R`; drop `(R := R) (K := R)` noise.
- r10: `Format.unitRoundoff`, `Format.underflowBound`, and `IEEE/Basic.lean` with the scattered `Sign.*`/`Format.*` lemmas.
- r11: `Rounding.GammaValid`, factored gamma lemmas (`gamma_succ`, `one_add_pow_sub_one_le_gamma`, `le_gamma`, `gamma_zero_left`), `affine_error_le_of_approx`.
- r12: Named error constants `loopUnderflow`, `gemvUnderflow`, `dotLoop`, `cmulRelErr`, `cmulAbsErr`, `cdotAbsErr`.
- r13: `toCn`, `toRn_apply'`, `norm_toRn_sq`, `toRealVec_eq_toRn`, `toComplexVec`, `toComplexMatrix` in `ToRn.lean`; move `toRealVec`/`toRealMatrix` there.
- r14: `Tensor.atLayout` and the generic Tensor index/layout lemmas moved to their files (`Basic`, `Layout`, `FinHTuple`, `Equiv`).
- r15: `tensorDot_id_error_le` (real and complex) and `tensorDot_id_eq_sum` next to the general law.
- r16: Restate `rnorm_error_le` and `rnorm_error_le_complex` in the target style; shared `toReal_sqrt_sub_sqrt_le`.
- r17: Restate the complex tensor kernel bounds (`ComplexTensorRingOps`, `RCOpsLoop`, `RCOps.re_mul_error_le`).
- r18: Restate the real `TensorRingOps` bounds, `Kernels.lean` and `Loop.lean` bounds with named constants.
- r19: Restate the matrix theorems with `toRealVec`/`toRealMatrix`; entry-form twins become private or inline.
- r20: Dedupe `ArrayType/(Complex)TensorRounding.lean`: prove instance fields directly; `getElem_tensorX_eval`, `sum_entries_toVector_eq`.
- r21: Replace duplicates of Mathlib lemmas by Mathlib's (list the names checked).
- r22: Remove duplicates within the PR (`Approx.lean`, `Norm.lean`, private copies, `sqrt_sq_add_sq_le` clash).
- r23: Move the non-rounding analysis files to `NumLean/Mathlib/Analysis/…`; Mathlib forms (`LipschitzOnWith`, `‖(⟨a, b⟩ : ℂ)‖`, `[Nonempty ι]`).
- r24: Move scattered helpers to their files (`scientificValue`, reference functions, `foldl_max_spec`, `re_foldl_add*`, `SumTree.eval_error_le_of_approx`, `FinHTuple.ofEntry`, generic ℕ/ℤ/ℝ facts).
- r25: Small cleanups in `Real/Rounding.lean` and `Real/ComplexModel.lean`.
- r26: Tests: one constants-filled test per kernel, the rest via named constants; final audit and build.
