# Special functions step 3: faithful `exp` and `log` (2026-10-23)

Workflow-archived: 2026-11-16, obsolete: never run (PR #13 closed); special functions live in LeanSpecialFunctions.

Step 3 of the special-functions experiment (Tomáš, 2026-10-22). Step 1 was NumLean's C2 (exactness
toolkit, merged as PR #9); step 2 was the proved polynomial checker in `~/Documents/LeanSpecialFunctions`
(PR #1 there, verdict **go**). Decided on 2026-10-22: LeanSpecialFunctions merges into NumLean, so this
step is written in NumLean and starts by moving the checker in.

This note is the brief for every step; read it fully, then:
- `~/Documents/LeanSpecialFunctions/ai/notes/special_functions_plan.md` (design rules of the checker,
  `## Results`, and "What step 3 needs from NumLean's IEEE-binary layer"); read, do not edit;
- `ai/notes/exactness_toolkit_plan.md` § "For LeanSpecialFunctions step 3" (what C2 provides and its
  verified list of what is still missing) and the README section "Exactness toolkit";
- `NumLean/Interfaces/Rounding/Elem.lean` (`ElementaryFn`, `ElementaryFnAccuracy`).

Never `lake update`, never `lake clean`, never build Mathlib (it is cached).

## Goal

Lean implementations `NumLean.Float.exp`/`NumLean.Float.log` (names: the planner proposes, avoiding
clashes with core's `Float.exp`) and the `Float32` versions, built from table + polynomial with C2's
error-free transformations and double-double arithmetic, with:
- a proof that each result is **faithful**: for finite `x` with finite result, `toReal result` is one of
  the two floats adjacent to the exact real value (or equal to it), stated also in the
  `ElementaryFnAccuracy` shape `|toReal (f x) − f_ℝ (toReal x)| ≤ k · unitRoundoff · |f_ℝ (toReal x)|
  + underflowBound` with the smallest proved `k`;
- the **law list** below;
- **benchmarks** against glibc (`Float.exp`/`Float.log`, which call libm): time per call and measured
  accuracy.

## Design rules (fixed)

1. **Decisions of 2026-10-22 stand.** Per-function ulp budgets (target faithful, `k ≤ 1` in the
   `ElementaryFnAccuracy` shape), not correct rounding, plus the law list. **If a law on the list cannot
   be proved for the faithful implementation** (monotonicity is the likely one), **stop for an owner
   decision** (correct rounding instead, or a weaker law) with the evidence; do not drop the law.
2. **IEEE semantics.** NaN in, NaN out; Annex F special values exactly; no Mathlib-style junk values.
3. **Float facts:** order-independent only (rounding plan rule 1): exactness statements, error bounds,
   NaN/finiteness facts. The evaluation order of the implementation is fixed by its code; proofs are about
   that code.
4. **No `native_decide`, no axioms beyond core's float model and the stated C assumptions** (the C
   library's `fma` is correctly rounded, as in C2). Checker certificates use `decide +kernel` (step 2's
   rule). No external float libraries (LeanCert, FloatLib, FloatSpec: ideas and baselines only).
5. **The committed coefficients are the evaluated coefficients.** Polynomials and table entries are given
   by their bit patterns; C2's `toReal_float_ofBits` links each `Float` literal to the rational the
   checker uses. No decimal literals in the kernels.
6. **Run time.** Generic helpers over `[ROps F] [IEEEBinary F]` that return pairs or structures are
   `@[inline]` (C2's rule: otherwise 7× slower). The hot paths of `exp`/`log` at `Float` compile to
   straight-line code with FMA instructions (NumLean compiles with `-mfma -ffp-contract=off` since C2's
   review); check the C and the assembly of one call.
7. **Readable statements**, named binders before the colon, `let`-named constants; the layout rules of
   NumLean (definitions and statements in public files, long proofs under the existing internal
   conventions of the area).

## Phase 1: Move the polynomial checker into NumLean, with the sin cost fixes

- Move LeanSpecialFunctions' checker (`RatPoly`, `Dyadic`, `Subdivision`, `Catalog`, `Checker`, their
  specs, internal proofs and tests) into NumLean as pure ℚ/ℝ mathematics (proposed home
  `NumLean/Mathlib/PolyApprox/`, namespace `NumLean.PolyApprox`; the planner may improve it), and the
  three kernels (exp core, log1p, sin) with their certificates. Keep the step 2 statements and the
  `decide +kernel` proofs; fix the docstring nit in `CheckerSpec.lean` noted in step 2.
- **Sin cost fixes:** commit the fixed-degree `checkRelZeroDeg` with the Taylor degree found (no failed
  lower degrees tried during kernel reduction), and use oddness: check `[0, c]` and extend by symmetry
  (a soundness lemma for odd `P` and odd catalog functions). Record the new kernel time and memory of the
  sin certificate against step 2's 56.6 s / +4.6 GB.
- **Build cost.** The certificates take seconds to a minute of kernel time each. Put them in their own
  modules, record their build times, and keep the total added to `lake build NumLeanAll` under 3 minutes;
  if it is above, stop for an owner decision (separate library target or not).
- Record in this note the LeanSpecialFunctions commit the code came from; that repository is then frozen
  (its archival is the owner's step).

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`; the three
kernel certificates check in NumLean; sin timings recorded.

## Phase 2: The missing toolkit pieces

The verified list of C2 (§ "For LeanSpecialFunctions step 3", "Still missing"), plus what step 2 asked
for and C2 did not build:
- **Run-time `2^k`.** A fast `scale2 (x : Float) (k : Int)` for the reconstruction: `Float.ofBits` of
  `(k + 1023) <<< 52` for normal results, with its `toReal` (from `toReal_float_ofBits`), and the
  two-step scaling for results in the subnormal range (one rounding only), with exactness/one-rounding
  statements. Generic over `IEEEBinary F` if it costs nothing at `Float`; otherwise at `Float` and
  `Float32`.
- **The integer of `roundToIntMagic`.** `floorInt` (or the bit extraction from `x + c`) applied to the
  result of `roundToIntMagic x` gives the integer `n` of its spec, as an `Int`, with the table index
  `n mod N` and quotient `n / N` used by exp.
- **Polynomial evaluation error.** Rounding-error bounds for evaluating a polynomial in `Float` in the
  form `x + x²·Q(x)` (so that rounding errors fall on the small part), for Horner with FMA and for
  Estrin with FMA, stated against the exact rational polynomial; generic over `IEEEBinary F` where the
  statement allows.
- **Certified tables.** A method to prove `|toReal hi + toReal lo − c| ≤ ε` for table constants
  `c = 2^(j/N)`, `log c_j` and the reciprocals `1/c_j`, given by bit patterns, by `decide +kernel` from
  rational enclosures (using the checker's catalog functions at rational points, or Mathlib's
  `Real.exp_bound`/`Real.log_two_near_10`-style bounds); and a generator script (Python, in
  `scripts/`, run once; the Lean side never trusts it) that emits the tables.
- **`Float32 ↔ Float`.** Exactness of the widening `Float32 → Float` and the one-rounding statement of
  the narrowing `Float → Float32` (both through `IEEEBinary`), for the `Float32` route of Phase 5.

**Exit criterion:** `lake build NumLeanAll Tests` passes; no `sorry`; each piece has its spec theorem
and a test; `#guard_axioms` entries for the main theorems (C2's `Tests/ExactnessAxioms.lean` pattern).

## Phase 3: `exp` for `Float`

- **Algorithm** (the planner fixes the parameters and records them; the standard design, e.g. as in
  Tang 1989 / glibc's `exp`): `N = 2^7` or `2^8`; `n := roundToIntMagic (x · N/ln 2)`; Cody–Waite
  reduction `r := (x − n·L_hi) − n·L_lo` with TwoProduct where needed (C2's `Tests/CodyWaite.lean`
  pattern, proved exact); `exp x = 2^(n div N) · T[n mod N] · (1 + p(r))` with `T` a double-double table
  and `p` the step 2 exp core (absolute `2^-65.3` on `[−ln 2/256, ln 2/256]`, or a refitted core for the
  chosen `N`); reconstruction with `DoubleDouble.mul`/`add` or the cheaper FMA sequence the error
  budget allows; one final rounding; `scale2` from Phase 2.
- **Special values and thresholds:** NaN, `±∞` (`exp(−∞) = +0`), `±0 ↦ 1`, overflow to `+∞` above the
  overflow threshold, underflow through the subnormal range to `+0`, with the thresholds as proved
  bit-pattern constants.
- **Proof:** the error budget assembled from the reduction (exact), the polynomial bound (checker), the
  evaluation error (Phase 2), the table error (Phase 2) and the reconstruction (C2 bounds), giving
  faithfulness for every finite `x` and the `ElementaryFnAccuracy`-shape bound with its `k`.
- **Laws for exp:** `exp 0 = 1` exactly; `0 ≤ exp x`, with `exp x = 0` only in the underflow range;
  `exp x ≤ exp y` for `x ≤ y` (monotonicity, rule 1 applies); the Annex F values above.

**Exit criterion:** `lake build NumLeanAll Tests` passes; no `sorry`; faithfulness, the budget theorem and
the laws proved (or a decision stop under rule 1); tests against exact rational evaluation of `exp` at
random and adversarial points (near table boundaries, near the thresholds, subnormal results), and
against glibc (report disagreements; they are allowed only where both are faithful).

## Phase 4: `log` for `Float`

- **Algorithm:** `x = 2^e · m` with `m ∈ [1, 2)` (subnormal inputs normalized exactly), the table
  index `j` from the leading mantissa bits, `r := m · inv_j − 1` computed exactly with FMA (tabulated
  reciprocals `inv_j`, no division), `log x = e·ln 2 + log c_j + log1p r` with the step 2 log1p kernel
  (relative `2^-64.2`, refitted if the interval changes), `ln 2` and `log c_j` as double-double table
  entries, double-double reconstruction, one final rounding.
- **Special values:** `log (±0) = −∞`, `log x = NaN` for `x < 0` and NaN, `log (+∞) = +∞`, `log 1 = +0`.
- **Proof** as for exp; note that `log` near 1 needs the relative bound of log1p and an exact `r`.
- **Laws for log:** `log 1 = 0` exactly; sign: `log x < 0 ↔ x < 1` and `log x > 0 ↔ x > 1` for positive
  finite `x`; monotonicity (rule 1 applies); the Annex F values above.

**Exit criterion:** as Phase 3, for `log`.

## Phase 5: `Float32`, the accuracy statements, and the law API

- **`Float32` route (proposed; the planner confirms with the error budget and records it):** evaluate
  in binary64 with the Phase 3/4 algorithms on the widened input (exact, Phase 2) and round once to
  binary32. The binary64 error is far below half a binary32 ulp except near binary32 midpoints, so the
  result is faithful in binary32 (correctly rounded except in a proved tiny set of cases, which the
  phase states but does not need). Special values and thresholds of binary32.
- **Accuracy statements.** For each of the four functions, the theorem in exactly the shape of
  `ElementaryFnAccuracy.error_le` for its `ElementaryFn` constructor, with the proved budget, so that a
  later instance (once the other elementary functions exist) is assembly only. Do **not** change
  `ElementaryFnAccuracy` in this plan.
- **Laws as an API.** A small structure or class per function (`ExpLaws`, `LogLaws`: the proposal is the
  planner's, following NumLean's ops/laws convention) instantiated by the verified functions, so that
  downstream code can ask for the laws without the implementation.

**Exit criterion:** `lake build NumLeanAll Tests` passes; no `sorry`; all four functions have
faithfulness, the budget theorem and the laws; `#guard_axioms` entries for the main theorems.

## Phase 6: Benchmarks, documentation, and the replacement decision

- **Benchmarks** (C2's harness style: pinned, gated on idle, alternating order, minimum over rounds):
  ns per call of the verified `exp`/`log` against `Float.exp`/`Float.log` (glibc) and against
  `Float32.exp`/`Float32.log`, on uniform random arguments over the full finite range and on the
  reduced interval; measured accuracy (max ulp error over 10⁷ random arguments, against exact rational
  evaluation or a high-precision reference computed in Lean by the checker's catalog). Record machine,
  method and numbers here.
- **Docs:** README section (what is proved, the laws, how to use the accuracy theorems), docstrings.
- **The replacement decision (planned stop).** The 2026-10-22 decision: the opaque `Float.*` functions in
  NumLean's `ROps` instance are replaced only after proofs and benchmarks. End the run with an owner
  decision: replace `ROps.exp`/`ROps.log` at `Float`/`Float32` by the verified functions, or not, with
  the benchmark table and the consequences listed (which downstream theorems gain the accuracy
  statements, the speed difference).

**Exit criterion:** benchmarks and docs recorded; the replacement question asked as a decision.

## Not in this plan

Other elementary functions (sin, cos, … : the sin kernel is moved and kept certified, but no `Float.sin`
is built here), correct rounding (unless rule 1 triggers it), the `ElementaryFnAccuracy` instance itself.
