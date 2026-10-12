# NumLean hierarchy cleanup and gap plan (2026-10-12)

Owner decisions of 2026-10-12 (Tomáš). This note is the brief for every step; read it fully before
touching code. Branch `hierarchy/cleanup`, worktree `.agentcall/hierarchy` (packages symlinked to
the main checkout; **never** `lake update`, never `lake clean`, never build Mathlib: it is cached).

## Why

Downstream projects (LeanFE, SciLeanReborn, FMM) hit the same NumLean problems and work around them
locally. Verified 2026-10-12 in a LeanFE scratch worktree with `trace.Meta.synthInstance`:

- Any *failing* instance search for a Mathlib class on a Mathlib type (e.g. `Field X`,
  `Neg X`, `One X` on a `Submodule`) explores the **priority-30 Ops→Mathlib bridges**
  (`instFieldOfOps`, `instCommRingOfOps`, `instAddCommGroupOfOps`, …, `instNormedFieldOfOps`,
  `instNormedAlgebraOfOps`, `instModuleOfOps`, `instStarRingOfRCOps`, `instCompleteSpaceOfRCOps`,
  `instDecidableEqOfRCOps`, `instDenselyNormedFieldOfRCOps`) and the global parent projections
  `LawfulDataRNorm.toNorm`/`.toMetricSpace`. Together with the Mathlib→Ops bridges they form
  cycles (`Field X → FieldOps X → NormedFieldOps → RCOps → RCLike X → … → Field X`); one failing
  search produced 8 000 trace lines, 100+ `RCOps` attempts and a heartbeat timeout. Erasing exactly
  these instances made the file build in 9 s at default heartbeats. Lowering the priority of
  `AddGroupOps.toNeg` & co. does **not** help (tested). `attribute [-instance]` is per file, so
  downstream cannot fix it.
- `Tensor ℝ I` has two non-defeq norms (`RNorm` = `sqrt (tensorDot x x)` in
  `Data/Tensor/Algebra/Ops.lean`; Mathlib `NormedAddCommGroup` = `√(∑ ‖xᵢ‖²)` in `Lawful.lean`;
  gap N16) **and two non-defeq `Inner ℝ (ℝ^[I])`** (`VMul.lean`: `dot`; `Lawful.lean`:
  `InnerProductSpace.inner := ∑ i, inner x[i] y[i]`). `+ - • 0` are defeq (checked by `rfl`).
- No downstream project states theorems under generic `Lawful*Ops` hypotheses (specs are at
  `R := ℝ`). Inside NumLean only `Interfaces/RealModel.lean`, `Interfaces/TensorAlgebra.lean`,
  `Data/Prod/Algebra/{Group,Ring}.lean` use the Ops→Mathlib direction, the last two as explicit
  terms. So scoping the bridges is nearly free.

## Design rules (fixed)

1. **Ops→Mathlib bridges are not global instances.** They exist to show that the
   `*Ops`/`LawfulData*Ops`/`Lawful*Ops` split is faithful to Mathlib's classes. Make them
   `scoped instance` in namespace `NumLean.Bridge` (keep them as defs usable by name). Files that
   need them write `open scoped NumLean.Bridge`. Mathlib→Ops bridges (priority 50,
   `instRCOpsOfRCLike`, `instNormedGroupOpsOfNormedCommGroup`, …) stay global.
2. **No Mathlib data class as a parent of a `LawfulData*` class.** `LawfulDataRNorm` holds
   `requiv : R ≃ ℝ` (and nothing from Mathlib); the norm axioms are stated on
   `requiv (rnorm x)`. The scoped bridge builds `Norm`/`MetricSpace`/`NormedAddCommGroup` from it.
3. **One source per class on `Tensor`, everything else derived by definition.** The Mathlib
   instances on `Tensor X I` (`AddCommMonoid`, `AddCommGroup`, `Module`, `NormedAddCommGroup`,
   `NormedSpace`, `InnerProductSpace`, `CompleteSpace`) are built **from the ops instances** (the
   bridge applied as a term, as `instAddCommGroup := instAddCommGroupOfOps` already does), never
   independently. `Inner K (Tensor X I)` is the computable `dot` (`VMul.lean`);
   `rnorm x := sqrt (inner x x)`; the Mathlib norm is `requiv (rnorm x)`;
   `‖x‖ = √(∑ ‖xᵢ‖²)` and `⟪x, y⟫ = ∑ ⟪xᵢ, yᵢ⟫` are **lemmas** (from `LawfulTensorRingOps`,
   `HasFlatRepr.LawfulInner`). Hypotheses become ops-based (`[ROps K] [LawfulDataROps K]
   [LawfulROps K]`, `X` with flat repr and `LawfulInner`); `Tensor X I` for an `X` without NumLean
   ops loses its Mathlib norm, which is fine (`Tensor` already requires `HasFlatRepr X`).
4. **No bundled normed-module tier.** Every `extends` adds a global parent projection tried on every
   `SMul`/`RNorm` goal. Users write `[NormedAddGroupOps R X] [SMul R X] [Inner R X] [Axpy R X]`.
5. **`Axpy`:** `class Axpy (R : Type u) (X : Type v) where axpy : R → X → X → X` (no instance
   parameters on the data class), `class LawfulAxpy (R X) [SMul R X] [Add X] [Axpy R X] : Prop
   where axpy_eq : ∀ a x y, Axpy.axpy a x y = a • x + y`. **No global default instance**
   (it would be a non-defeq data diamond with the tensor instance and a silent slow fallback).
   Provide `def Axpy.ofSMulAdd` for opt-in, and instances for the scalars (`ℝ`, `Float`,
   `Float32`, `Complex64`, `Complex32`), `Tensor` (via `tensorAxpy`), `Prod`. `Axpy ℕ X`/`Axpy ℤ X`
   likewise (no `naxpy`/`zaxpy` fields).
6. **Defeq discipline.** Every step adds `example … := rfl` tests (and
   `with_reducible_and_instances rfl` where instance-transparency matters) for `ℝ` and `ℝ^[I]`:
   ops equal through every path; `rnorm` = Mathlib norm; `inner` = `dot`. If `requiv (rnorm x)` on
   `ℝ` is not instance-reducibly `‖x‖`, inline `requiv := ⟨fun x => x, fun x => x, …⟩`.
7. Style: full types, no `abbrev` for callback/class bundles; follow the surrounding file's
   comment density; `module`/`public import` conventions as in the existing files; keep the
   `@[hierarchy_graph …]` attributes on classes and bridges.

## Phase A: hierarchy (one PR; steps in order, each builds `NumLeanAll` + `lake build tests`)

- **A1 Scope the bridges.** All priority-30 Ops→Mathlib instances listed above (grep
  `priority := 30` under `Interfaces/`) become `scoped instance` in `NumLean.Bridge` (keep names,
  keep `@[hierarchy_graph]`). Fix the internal users: `Interfaces/RealModel.lean` examples,
  `Interfaces/TensorAlgebra.lean`, `Data/Prod/Algebra/*` (explicit terms keep working),
  `Data/Tensor/Algebra/Lawful.lean` (explicit terms). Add a doc paragraph to
  `Interfaces/Algebra/README.md` ("Mathlib Bridges": why scoped). Test: a file importing `NumLean`
  where `example : Field X := inferInstance` *fails fast* for an opaque `X` with only
  `[CommRing X]` (e.g. `set_option synthInstance.maxHeartbeats 2000`), plus the trace must not
  mention `FieldOps`.
  *A1 done 2026-10-12:* 18 bridges scoped (incl. `instAlgebraOfOps`, `instNormedCommRingOfOps`,
  `instModuleOfOps`). `LawfulRealModelOps` itself needs `open scoped Bridge in` (its parent
  `LawfulTensorRingOps Rs R` takes `[CommRing R]`), so generic `[LawfulRealModel R]` code needs
  the scope for Mathlib classes on `R`/`R^[I]` until A5. Note: `fail_if_success` swallows synth
  timeouts; the test uses its own `#assert_no_instance` (`Tests/InstanceSearchBoundary.lean`).
- **A2 `LawfulDataRNorm` without Mathlib parents** (rule 2). Rework `NormedGroup/Basic.lean`,
  `Lawful.lean`, and the `NormedRing`/`NormedField`/`RCLike` data classes that extend it. The
  scoped bridge builds `NormedAddCommGroup E` with `norm x := requiv (rnorm x)`. Check that
  `ℝ`'s instances still type-check (`requiv := Equiv.refl ℝ`, `rnorm x := ‖x‖`) and add the
  reducibility test of rule 6.
  *A2 done 2026-10-12:* `LawfulDataRNorm` = `requiv` only (`LawfulDataRCOps.completeSpace` gone
  too). Laws on `requiv (rnorm x)`: `LawfulNormedAddGroupOps`/`LawfulNormedRingOps`/
  `LawfulNormedFieldOps` get `rnorm_zero`, `rnorm_neg`, `rnorm_add_le`, `eq_zero_of_rnorm_eq_zero`
  (+ `rnorm_mul_le` ring, `rnorm_mul` field); `LawfulNormedGroupOps` `rnorm_one'`, `rnorm_inv'`,
  `rnorm_mul_le'`, `eq_one_of_rnorm_eq_zero'`; `LawfulNormedAlgebraOps.rnorm_smul_le`;
  `LawfulRCOps.lt_rnorm_lt`, `rnorm_sq_eq_def`, `complete` (Cauchy sequences, was the
  `CompleteSpace` data field); `LawfulROps.rnorm_ofReal`. Monoid variants: no norm laws (none
  bridged). Bridges: `norm x := requiv (rnorm x)`, `toMetricSpace := Bridge.metricSpaceOfRNorm …`
  with `dist x y := requiv (rnorm (x - y))` (`x / y` multiplicatively) — `ℝ`'s convention, not
  Mathlib's `-x + y` constructors, so on `ℝ` the bridged `NormedAddCommGroup`/`NormedCommRing`/
  `NormedField`/`DenselyNormedField`/`rclikeOfRCOps ℝ` equal Mathlib's **at
  `with_reducible_and_instances`** (needs the literal `requiv := ⟨fun x => x, fun x => x, …⟩`; with
  `Equiv.refl` only default-transparency `rfl` held). `Tests/RNormBridge.lean`. For an arbitrary
  Mathlib type the metric is no longer defeq (only `.toNorm` and the algebra round-trip by `rfl`):
  generic `= inst` tests were weakened accordingly (incl. `Prod`, `NormedAlgebra`, `rclikeOfRCOps K`).
  *For A3:* the `Tensor` `NormedAddCommGroup` (`Data/Tensor/Algebra/Lawful.lean`, `-- A3:` comment)
  is untouched independent data; its rebuilt metric will be `‖x - y‖`, so `PiLp`-style `dist`
  lemmas become propositional. `norm_eq_requiv_rnorm` (Mathlib groups) and
  `norm_eq_requiv_rnorm_of_rclike` are the `rfl` theorems replacing `rnorm_eq_norm`.
- **A3 `Tensor` Mathlib instances from the ops** (rule 3), in `Data/Tensor/Algebra/Lawful.lean`
  and `Ops.lean`/`VMul.lean`: single `Inner`, `rnorm` from it, `LawfulNormedAddGroupOps (Tensor X I)`
  (triangle inequality via the sum formula and `PiLp`, as the current proof does), then
  `NormedAddCommGroup`/`NormedSpace`/`InnerProductSpace` through the bridge terms;
  `CompleteSpace (Tensor ℝ I)` (gap N15, from `euclideanEquiv`). Keep `norm_eq_sqrt_sum`,
  `euclideanEquiv` and everything downstream of them working (they become lemmas about the new
  definitions). `rfl` tests of rule 6.
  *A3 done 2026-10-12:* Chain: `Inner K (Tensor X I)` = `instInnerTensor` (`dot`, `VMul.lean`) →
  `rnorm x := ROps.sqrt (inner K x x)` (`Ops.lean`) → `LawfulDataNormedAddGroupOps` (`requiv` of
  `K`) + `LawfulNormedAddGroupOps` → `instNormedAddCommGroup := Bridge.instNormedAddCommGroupOfOps`
  → `instNormedSpace : @NormedSpace K _ Bridge.instNormedFieldOfOps _` (module =
  `Bridge.instModuleOfOps`) → `instInnerProductSpace : @InnerProductSpace K _ (inferRCLike K) _`
  (`toInner := instInnerTensor`); `instCompleteSpace` generic (N15) via
  `flatRealIsometryEquiv : Tensor X I ≃ᵢ EuclideanSpace ℝ (Fin (nI*nX))`. Formulas are lemmas
  through `flatReal x k = requiv x.data[k]`: `requiv_inner`, `requiv_rnorm`, `norm_flatReal`,
  `norm_eq_sqrt_sum`; `euclideanEquiv`/`dist_getElem_le_dist`/`continuous_getElem` kept (X with
  `@InnerProductSpace K X (inferRCLike K) _` + `LawfulInner`; `euclideanEquiv`'s type is
  `letI := inferRCLike K; … ≃ₗᵢ[K] …`). Hypothesis style: `[ROps K] [LawfulDataROps K]
  [LawfulROps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]`, **nothing on `X`**; the
  algebra laws (`instLawful{AddMonoid,AddGroup,Module}Ops`, `instAddMonoid`, `instAddCommGroup`)
  are X-free too and need only `[RingOps K] [LawfulRingOps K]`; `instModule` keeps `[CommRing K]`.
  Wrinkle (a) removed at the root: `LawfulTensorRingOps` now takes `[RingOps K]` (its laws only
  use ops), the `Vector` instance needs only `[RingOps K]`, `LawfulRealModelOps` no longer needs
  `open scoped Bridge`. Wrinkle (b): Mathlib's view of `K` is a bridge *term* in the instance
  type (`Bridge.instNormedFieldOfOps`, `inferRCLike K`), not an `[RCLike K]` hypothesis (that
  would give two `RingOps K`); TC unifies these terms with `ℝ`'s instances, which needed
  `inferRCLike`'s ℝ-action written via `requiv.invFun` (`Equiv.symm` is not reducible). `RCLike`
  has a `semiOutParam`, so `inferRCLike` cannot be a local instance. Tests
  (`Tests/TensorNormedInstances.lean`, no `open scoped Bridge`): generic `K` `inner = dot`,
  `‖x‖ = requiv (rnorm x)`, `dist x y = ‖x - y‖`, `toAddCommGroup = instAddCommGroup` by `rfl`;
  at `ℝ` (global instances alone, and again with a scoped `RealModelOps ℝ (Vector ℝ)` +
  `LawfulRealModel ℝ := {}`, which elaborate) `inner ℝ x y = x.dot y`, `‖x‖ = √(x.dot x)`,
  `toAddCommGroup`, `toModule`, `toInner`, `InnerProductSpace.toNormedSpace` all at
  `with_reducible_and_instances rfl`; `NormedSpace`/`InnerProductSpace`/`CompleteSpace ℝ^[I]`,
  `LawfulTensorRingOps (Vector ℝ) ℝ` and generic-`RealModel` `NormedAddCommGroup R^[I]` by
  `inferInstance`. Lost: Mathlib normed structure on `Tensor X I` for non-real `K` (e.g. `ℂ^[I]`;
  `dot` is bilinear, not sesquilinear, so it cannot be a complex inner product); the
  `euclideanEquiv_mat/vecMatMul` lemmas became `toEuclidean_*` over `[CommRing R]`.
  `TypeclassPerformance` normed section now uses the ops hypotheses. *Update 2026-10-12:*
  euclideanEquiv & co. are in `[RCLike K]` style, owner request 2026-10-12 (`section NormedX`:
  `[RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X] [TensorRingOps Ks K]
  [LawfulTensorRingOps Ks K] [LawfulAddGroupOps X Ks] [LawfulInner X Ks]`, `Tensor X I` side via
  `instInnerProductSpaceRCLike`; `euclideanEquiv` is a computable `def` again, `LawfulSMul` found
  by search through `LawfulAddGroupOps`, no diamond; `norm_eq_sqrt_sum` via `inner_eq_sum_inner`).
  *For A5:* the test file's
  two instances are exactly what `Data/Scalars/Real/RealModel.lean` needs; generic
  `[LawfulRealModel R]` code no longer needs the Bridge scope for `NormedAddCommGroup`/
  `CompleteSpace` of `R^[I]` (Module/`NormedSpace R` still go through `CommRing R`/bridge terms).
- **A4 `Axpy`** (rule 5): new file `Interfaces/Algebra/Axpy.lean` (+ `Lawful`), instances in
  `Data/Scalars/*/Algebra.lean`, `Data/Tensor/Algebra/Ops.lean` (tensorAxpy with `Layout.id`, same
  pattern as `instAdd`), `Data/Prod/Algebra/Group.lean`; `LawfulAxpy` proofs; export from `NumLean`.
  *A4 done 2026-10-12 (branch `hierarchy/axpy`, via `gaps/float-literals`):* `Axpy`/`LawfulAxpy`
  in `Interfaces/Algebra/Axpy.lean` (no default instance; opt-in `Axpy.ofSMulAdd`); scalar, `Prod`
  and `Tensor` instances (`instAxpy` via `tensorAxpy`, `instAxpyNat/Int`); `Tests/Axpy.lean`. At
  integration `get_data_axpy`/`instLawfulAxpy`/`getElem_axpy` were restated in A3's `DataOps`
  style (`[RingOps K] [LawfulRingOps K]`, proof on the flat data, nothing required of `X`).
- **A5 ℝ model** (gap N1): `Data/Scalars/Real/RealModel.lean` with
  `noncomputable instance : RealModelOps ℝ (Vector ℝ)` and `LawfulRealModel ℝ` (all fields
  inferred, as SciLeanReborn's `Basic.lean` does), diamond `rfl` tests (`RingOps ℝ` via `ROps`
  vs via `instRingOpsOfCommRing`; `SMul ℝ (ℝ^[I])` via `Module` vs direct),
  `example : InnerProductSpace ℝ (ℝ^[I]) := inferInstance` **without** `open scoped Bridge`.
  *A5 done 2026-10-12:* `Data/Scalars/Real/RealModel.lean`: global `noncomputable instance instRealModelOpsReal : RealModelOps ℝ (Vector ℝ)` and `instLawfulRealModelReal : LawfulRealModel ℝ := {}` (imported from `NumLean.lean`); local copies removed from `Tests/TensorNormedInstances`. `Tests/RealModel.lean` (no Bridge scope): `RingOps`/`AddGroupOps`/`FieldOps ℝ` via the model vs `instRingOpsOfCommRing`/`instAddGroupOpsOfAddCommGroup`/`instFieldOpsOfField`, `SMul ℝ ℝ` vs `Algebra.toSMul`, `SMul ℝ (ℝ^[I])` via `Module` vs `Tensor.instSMul`, and `HasDefaultFlatRepr ℝ (Vector ℝ)` (Real.lean's standalone `instHasDefaultFlatReprRealVector` vs `instHasDefaultFlatReprOfRealModelOps`) all hold by plain `rfl` and by `with_reducible_and_instances rfl`. Inner product/normed/complete space for `ℝ^[I]`, `(ℝ^[J])^[I]`, `ℝ^[I × J]` infer. Note: the standalone `HasDefaultFlatRepr ℝ` instance in `Data/Scalars/Real.lean` is kept (needed without the model); it is defeq to the generic one.
- **A6 `machinePrec`** (gap N18, decided 2026-10-08): field `machinePrec : R` of `RCOps R K` with
  law `0 ≤ machinePrec` in the lawful class; `Float` `2.22e-16`, `Float32` `1.19e-7`, `ℝ` `0`,
  complex scalars inherit from their real part; delete the `MachinePrecision` class and its
  imports (nothing uses it); README/manual note: "compare with `machinePrec · scale`, never with
  `0` or bare `machinePrec`".
  *A6 done 2026-10-12 (branch `hierarchy/axpy`):* field `RCOps.machinePrec`, law
  `LawfulRCOps.machinePrec_nonneg : 0 ≤ requiv machinePrec` (A2's `requiv` style), values as above;
  `Interfaces/MachinePrecision.lean` deleted; `Tests/MachinePrec.lean`.
- **A7 sesquilinear `dot`** (owner decision 2026-10-12): `dot` is conjugate-linear in the first
  argument (Mathlib's `Inner` convention), so `ℂ^[I]` is a Mathlib `InnerProductSpace ℂ` again.
  *A7 done 2026-10-12:* Class change: `TensorRingOps Ks K [RingOps K] [Star K] [VectorType Ks K]`
  and `LawfulTensorRingOps … [RingOps K] [Star K] …` (Mathlib's `Star`; `RCOps` already extends it,
  so `[ROps K]`/`[RCOps R K]` contexts are unaffected; generic `[RingOps K]`/`[CommRing K]` contexts
  using tensor ops now also need `[Star K]`). Conjugation: reference `Vector.tensorDot`
  (`acc + star xs[i] * ys[i]`, `tensorDot_eq_sum[']` carry the `star`), `Complex64Vector.tensorDot`
  spec, the Lean baseline (`tensorCDotImplRec`, `x` imaginary part negated before the product, as
  the reference), and the C kernel (`dot_rec(…, conj, …)`, loop specialised per flag; GEMV/GEMM call
  it with `conj = 0` and stay bilinear, as do `tensorGemv/Ger/Gemm`). Float64: `star = id`; the IR of
  a `Float` `Vector.tensorDot` specialisation is identical with and without `star` (the compiler
  even shares the lambda), so no `macro_inline` was needed. Tensor norm: `rnorm x := ROps.sqrt
  (RCOps.re ⟪x, x⟫)` over `[RCOps R K] [ROps R]` (`RCOps` first: `R` is its outParam). New Prop class
  `LawfulRCOpsOver R K` (`requiv (E := K) = requiv (E := R)`: `rnorm` applies `R`'s `sqrt` to `K`'s
  `re`), instances for `K := R` and `RCLike K` over `ℝ`. `Data/Tensor/Algebra/Lawful.lean`: generic
  section over lawful `RCOps R K` with `LawfulDataNormedAddGroupOps`/`LawfulNormedAddGroupOps`/
  `NormedAddCommGroup`/`CompleteSpace` (via `flatKIsometryEquiv : Tensor X I ≃ᵢ PiLp 2 (Fin n → K)`
  with the bridged complete `K`), `dot_eq_sum_data`, `star_inner`, `inner_add_left'`,
  `inner_smul_left'`, `norm_sq_eq_reHom_inner`, `norm_smul'`. `NormedSpace`/`InnerProductSpace`
  come in two flavours: NumLean real scalar (`inferRCLike K`, as A3; `flatReal`, `requiv_inner`,
  `norm_eq_sqrt_sum`, `euclideanEquiv` kept real-only) and Mathlib `[RCLike K]`
  (`instNormedSpaceRCLike`, `instInnerProductSpaceRCLike`, `inner_eq_sum_inner`,
  `inner_eq_sum_star`). An ops-built `RCLike ℂ` cannot serve `ℂ`: the bridged metric `‖z - w‖` is not
  defeq to Mathlib's `dist` on `ℂ` even at default transparency. At `ℝ` TC picks the `RCLike` one;
  both agree at `with_reducible_and_instances` (tested). ℂ model: instance search always takes
  `instRCOpsRealComplex` for `RCOps ?R ℂ` (answers of the same type are not revisited) and it had no
  laws, so `Data/Scalars/Real/ComplexModel.lean` adds `HasDefaultFlatRepr ℂ (Vector ℂ)` and
  `LawfulDataRCOps`/`LawfulRCOps`/`LawfulRCOpsOver` for it (FMM defines its own
  `HasDefaultFlatRepr ℂ (Vector ℂ)` in `FMMImpl`; duplicate, harmless, can be dropped there).
  Transparency: all existing ℝ tests (`Tests/TensorNormedInstances.lean`, `Tests/RealModel.lean`)
  hold unchanged at `with_reducible_and_instances` (ℝ's `star`/`RCOps.re` reduce at instance
  transparency; no literal `star` override needed); the generic-`K` test `rnorm x = sqrt ⟪x, x⟫`
  became `sqrt (RCOps.re ⟪x, x⟫)` (`RCOps.re` is opaque for an abstract real scalar). At `ℂ`,
  `inner ℂ x y = x.dot y`, `‖x‖ = √(re (x.dot x))`, `toInner`/`toModule`/`toNormedSpace`/
  `toAddCommGroup` hold at `with_reducible_and_instances`. Tests: `Tests/TensorNormedInstances.lean`
  (ℝ diamond, generic complex `K`, `ℂ`), `Tests/Complex64TensorAlgebraEval.lean` (expected dot
  `70 - 8i`; runtime: `⟪x, x⟫` imaginary part exactly 0 and real part ≥ 0, `⟪x, y⟫ = conj ⟪y, x⟫`
  bitwise, sizes 1–257); breaking the C kernel or the Lean baseline (no conjugation) fails
  `Tests/Complex64NativeKernels.lean`. Downstream: SciLeanReborn's `rnorm_eq_norm_tensor` proof
  (unfolds `instRNorm`, uses `tensorDot_eq_sum'`) will need the `star`/`RCOps.re` at `ℝ`; the
  statement itself is now `rfl` (`Tensor.norm_def`).

Gate A: `lake build NumLeanAll && lake build tests && .lake/build/bin/tests` green; the `rfl`
tests of rule 6 pass; grep shows no global Ops→Mathlib instance left. Then report to the manager
(the LeanFE scratch check and the FMM/SciLeanReborn rebuild are done from outside this repo).

## Phase B: semantics

- **B1 N14 retest.** Minimal example from `SciLeanReborn/ai/notes/design.md` §12 (statement at
  `ℝ` with `xs : ℝ^[n]`, `ys : (ℝ^[J])^[n]`, `p.eval x = ys[i] + ((x - xs[i]) / (xs[j] - xs[i])) •
  (ys[j] - ys[i])`): does it still hit the whnf timeout after Phase A? If yes, profile
  (`set_option trace.profiler true`, `trace.Meta.isDefEq`) and fix the cause (candidates:
  `IndexType`/`UntypedIndex` instances needing `@[reducible]`, two `SMul ℝ (ℝ^[J])` paths). Add it
  as a test either way.
  - B1 done (2026-10-12, branch `gaps/n14`): **fixed by a `True` fast path in `tbounds`**
    (`NumLean/Tactic/TBounds.lean`). After Phase A the statements already elaborated at default
    heartbeats, but expensively. The cause was none of the suspects: every `GetElem` leaf runs
    `get_elem_tactic`, and its most recently registered extension, `tbounds`, ran first even on the
    trivial domain `fun _ _ => True` (`xs[i]`, `i : Fin n`; `ys[i][k]`, `k : J`). There its
    `omega` alternatives fail, then it builds bound facts and runs `ring_nf at *; nlinarith`, which
    also fails, before core's `trivial` closes the goal. That costs ~0.45 s per leaf, growing with
    the hypotheses in context. ℝ and `Float` cost the same, so the ℝ model and the `SMul` paths
    are not involved. `#count_heartbeats` for the componentwise statement: 29 065 after Phase A, ~900
    with the fix. For the `Interp1D.eval_linear` shape (componentwise, `StrictMono`/`≤`
    hypotheses): 49 463 → ~1 150, and 127 807 against the pre-cleanup NumLean `435337e` (run from
    the existing SciLeanReborn/main-checkout oleans, nothing rebuilt). So the real theorem
    (heavier LHS + proof) crossed 200 000. Phase A's share (2.6–2.8×) came from A1: `nlinarith`'s
    preprocessing fires failing `CommRing ℕ`/`CommSemiring Prop/Type`/`Semifield ℕ` searches,
    which used to explore the global Ops→Mathlib bridges. Re-opening the bridge scope now adds only
    ~10%. Side finding: each `X^[J]` is a choice node with Mathlib's `f^[n]` (`Nat.iterate`), and
    the dead branch fires failing coercion searches (`CoeT Type J ℕ`). This is measurable in
    traces, but its heartbeat cost is negligible. `Tests/NestedTensorElaboration.lean` (ℝ and
    `Float`: both N14 statements, neighbours, theorem shapes) runs under `maxHeartbeats 10000`.
    SciLeanReborn's `GAP(N14)` workarounds (`Nodes`/`Vals`, `Tensor.get`) can be dropped after the
    bump.
- **B2 N17** `acos`, `atan`, `atan2` on `ROps` with laws (`acos_eq`, `atan_eq` through `requiv`
  and `Real.arccos`/`Real.arctan`), instances `Float` (`Float.acos`, `Float.atan`, `Float.atan2`),
  `Float32`, `ℝ`; `pi : R` derived (`2 * acos 0`) or as a field with law `pi = requiv⁻¹ Real.pi`.
  - B2 done: fields `acos atan atan2 pi` on `ROps` (`atan2 y x`, y first); laws `acos_eq_ofReal`, `atan_eq_ofReal`, `pi_eq_ofReal`, and the total `atan2_eq_ofReal` via `realAtan2` (case analysis, `(-π, π]`, `atan2 0 0 = 0`); instances `Float`, `Float32` (literal π, core has no `Float.pi`), `ℝ`; derived `ROps.asin`; `Tests/InverseTrig.lean`.
  - `asin` is a field, owner request 2026-10-12 (`ROps.asin`, law `asin_eq_ofReal`; Float `Float.asin`, Float32 `Float32.asin`; derived def removed).
- **B3 N4** correctly rounded decimal literals: `RatCast Float` today is
  `num.toInt64.toFloat / den.toFloat` (1 ulp off for 17-digit constants, wraps for numerators
  ≥ 2⁶³). Provide a correctly rounded `Float.ofRat` (big-integer scaling + one division, or
  `Float.ofScientific` through the runtime's correctly rounded parser) and `OfScientific R` for
  NumLean scalars via `ROps`/`RCOps` (low priority instance so `Float`/`ℝ` keep theirs), with the
  law at `ℝ`. Tests with the 35-digit Gauss–Kronrod node that currently gives `0.0`.
  - B3 done: correctly rounded `NumLean.Float.ofRat`/`NumLean.Float32.ofRat` behind
    `RatCast`/`NNRatCast`, correctly rounded `IntCast`; rational casts/literals at `ℝ` through
    `FieldOps` are Mathlib's (`rfl`); `Tests/FloatLiterals.lean` (bit-exact).
- **B4 N10/N5** real-scalar interface covers core `Float`'s math API (owner request 2026-10-12).
  - B4 done (2026-10-12): `ROps` fields appended after `pi`: `tan sinh cosh tanh asinh acosh
    atanh exp2 log2 log10 cbrt abs max min isNaN isFinite isInf` (`frExp`/`scaleB` skipped:
    representation-level). Laws in `LawfulROps` in `ofReal (… (toReal x))` style against Mathlib:
    `Real.tan/sinh/cosh/tanh/arsinh`, `Real.arcosh`, `Real.artanh` (both exist in this Mathlib,
    `Analysis/SpecialFunctions/Arcosh|Artanh`, so no NumLean defs needed), `exp2 x = 2 ^ x`
    (`Real.rpow`), `Real.logb 2`/`Real.logb 10`; `toReal_abs`, `toReal_max`, `toReal_min` in
    `toReal` form; `isNaN_eq_false`, `isFinite_eq_true`, `isInf_eq_false`. Only `cbrt` uses a
    NumLean real function: `realCbrt x = if x < 0 then -((-x) ^ (1/3)) else x ^ (1/3)` (odd,
    total), proved `realCbrt.pow_three : realCbrt x ^ 3 = x`, `realCbrt.pow_three_cbrt :
    realCbrt (x ^ 3) = x`, `of_nonneg`, `of_neg`. Instances: ℝ (all `rfl`), `Float`/`Float32`
    (core externs; `abs` = `Float.abs` = `fabs`). `max`/`min` on floats are NaN-propagating
    (IEEE 754-2019 `maximum`/`minimum`, NumPy `maximum`, Julia `max`):
    `max x y := if y.isNaN then y else if x < y then y else x`, not core's `Max Float`
    (`maxOfLe`, asymmetric: `max NaN 1 = NaN`, `max 1 NaN = 1`); signed zeros are not ordered.
    IR check: generic `[ROps R]` code with `isFinite`/`abs`/`max` specialised at `Float` compiles
    to unboxed `Float.isFinite x_1`, `Float.abs x_1`, `Float.isNaN x_2`, `Float.decLt x_5 x_2`
    (all `float`/`u8`); no `@[macro_inline]` needed (plain field projections, no instance
    wrapper). `Tests/RealFunctions.lean` (ℝ `rfl` per field; runtime at `Float`/`Float32`;
    glibc `cbrt 27` is not exactly `3`, so that one is checked with a tolerance).
- **B5** complex-scalar interface completed (owner request 2026-10-12).
  - B5 done (2026-10-12): `RCOps` fields appended after `machinePrec`: `clog csqrt ctan csinh
    ccosh ctanh : K → K`, `cabs carg : K → R`. Inverse trig skipped: Mathlib has `Complex.arctan`
    but no complex `arcsin`/`arccos`, so `casin cacos catan` are left out (`catan` could be added
    against `Complex.arctan` later). Laws in `LawfulRCOps` in `ofComplex (Complex.F (toComplex z))`
    style: `clog/ctan/csinh/ccosh/ctanh_eq_ofComplex` (`Complex.log/tan/sinh/cosh/tanh`),
    `csqrt_eq_ofComplex` against `NumLean.complexSqrt z := z ^ (1/2 : ℂ)` (Mathlib has no
    `Complex.sqrt`), `cabs_eq : requiv (cabs z) = ‖toComplex z‖` (`Complex.abs` is gone in this
    Mathlib), `carg_eq : requiv (carg z) = Complex.arg (toComplex z)`. No law is
    domain-restricted: like `LawfulROps.log_eq_ofReal` they are total with Mathlib's values, and on
    the `ℝ` instance (generic `instRCOpsOfRCLike`, fields `complexToRCLike (F (rclikeToComplex z))`,
    laws `rfl`) the real part of the principal branch is the real function everywhere; proved
    `RCOps.clog_real/csqrt_real/ctan_real/csinh_real/ccosh_real/ctanh_real/cabs_real/carg_real`
    (`clog x = Real.log x`, `csqrt x = Real.sqrt x` incl. `x < 0`, `cabs x = |x|`,
    `carg x = if x < 0 then π else 0`) in `RCLike/Lawful.lean`. Proved `complexSqrt.zero`,
    `complexSqrt.mul_self : complexSqrt z * complexSqrt z = z` (`cpow_add`), and
    `complexSqrt.ofReal_nonneg : 0 ≤ x → complexSqrt x = Real.sqrt x`. `cpow` law unchanged
    (`Complex.cpow`, so `0 ^ w = if w = 0 then 1 else 0`). Instances: `ℂ` (Mathlib functions,
    laws `rfl` in `ComplexModel.lean`); `Float`/`Float32` real functions (`Float.log/sqrt/tan/…`,
    `cabs = abs`, `carg x = if x < 0 then π else if x.isNaN then x else 0`; NaN where the real
    function is, as for `log`); `Complex64`/`Complex32` (`Algebra.lean`, old `Complex32` functions
    moved there from `Basic.lean`): `abs` = scaled hypot `m * sqrt (1 + (s/m)²)` with C-`hypot`
    inf/NaN rules (also the `rnorm` now; `abs ⟨3,4⟩ = 5` exactly), `arg = atan2 im re` (sign of a
    zero `im` picks the side of the cut), `log = ⟨log abs, arg⟩`, Kahan `sqrt`
    (`t = sqrt (|re|/2 + abs/2)`, `⟨t, im/2t⟩` or `⟨|im|/2t, copysign t im⟩`; `re = 0` exactly on
    negative reals), `tan = (sin x cos x + i sinh y cosh y) / (cos² x + sinh² y)` (no cancellation
    at the poles) with an asymptotic branch for `|y| > 20` (`> 10` for `Complex32`), `tanh` its
    mirror (`tanh ⟨1e3, 0⟩ = 1` exactly), `sinh/cosh` by components, `pow z w = if z = 0 then
    (if w = 0 then 1 else 0) else exp (w * log z)` (Mathlib's convention, so `0 ^ w = 0` also for
    `re w < 0`, where C gives `∞`; `-0` counts as `0`). Note `-(⟨-1, 0⟩)`-style negation produces
    `im = -0`, which lands on the `-π` side of the cut. `Tests/ComplexFunctions.lean` (`rfl` laws at
    `ℂ`, `ℝ` lemmas; runtime at `Complex64`/`Complex32`/`Float`/`Float32`).

## Phase C: performance (independent of B; measured in `Benchmarks/`, compiled, as FMM did)

- **C1 N3/P1** `ROps.instDecidableLE/LT` box floats (209 ns vs 10 ns): make the instances
  `@[inline]`/`@[reducible]` so specialization reaches `Float.decLe`; benchmark before/after.
  - C1 done: the fix was `@[macro_inline]` on `ROps.instDecidableLE/LT` (the LCNF base phase never inlines instances during specialization, so `@[inline]`/`@[reducible]` do nothing there).
- **C2 N11/P2** product-index `IndexType (I × J)` goes through `finProdFinEquiv` at run time
  (~60 ns/access): `@[inline]` `i * n + j` / `divMod` implementation with the lawfulness proof;
  benchmark.
  - C2 done: `IndexType (I × J)` by inline row-major arithmetic; `UntypedIndex` via
    `equiv.invFun`; direct `IndexType` for `Sum`, `Bool`, `FinHTuple.toFin` (no `Equiv` at run
    time); `prodIndexBenchmark`.
- **C3 P3** native `Complex64` `tensorGemv`/`tensorGemm` kernels in `c/` (same pattern as the
  Float64 kernels), `@[extern]` bindings, equality-with-reference tests.
  - C3 done (branch `gaps/float-literals`, 2026-10-12):
    - Actual state before C3: Float64 has **no** native GEMV/GEMM. `Float64Vector.tensor*` use
      `@[implemented_by]` + `unsafe` Lean loops over `FloatArray` (`Float64/Impl/TensorAlgebra.lean`);
      `c/` only had slice fill/copy/extract and scalar-array helpers. `Complex64Vector` had the same
      kind of `unsafe` Lean `tensor*Impl` (not generic code).
    - New: `c/complex64_tensor_ops.c` (`numlean_complex64_tensor_dot/gemv/gemm`) over the
      interleaved re/im `FloatArray`; any rank per index group, offsets, any strides (incl. 0).
      Shapes/offsets/strides go in one `Array Nat` descriptor per call. `Complex64Vector.tensorDot/
      Gemv/Gemm` now `@[implemented_by tensor*Native]`; the Lean `tensor*Impl` stay as baselines.
    - Bindings in `Complex64/NativeKernels.lean` (own `lean_lib`, `precompileModules`, so `#eval`
      finds the symbols). It imports only `Init`: importing any `NumLean` module creates a Lake
      build cycle through `NumLean:shared` (a precompiled module needs the shared lib of its
      imports' library, which contains the importers). Hence `dot` returns `RawComplex64` (same
      runtime layout: ctor 0, two scalar Floats) and the wrapper `unsafeCast`s it to `Complex64`.
      Owner decision: keep this, or move `Complex64` into a small separately-precompiled lib.
    - `libNumLeanNative` is now compiled with `-O2 -ffp-contract=off` — applies to **all** C files.
    - The kernels keep the reference evaluation order exactly (bit-exact vs the `Vector` model,
      tested in `Tests/Complex64NativeKernels.lean`). This caps speed: each dot is one sequential
      add chain; GEMV/GEMM gain only from 4 independent rows/columns per block. Reordered or
      FMA summation would be faster but no longer equal to the reference. Measured
      (`lake exe complex64GemvBenchmark`, loaded machine): 10×10 GEMV 1.9 µs → 0.55 µs, 32×32
      GEMM 257 → 61 µs, 256×256 GEMM 76 → 33 ms (2.3–4.2×). Small sizes are dominated by Lean-side
      per-call overhead (descriptor, layout tuples).
    - Found and fixed: the recursive `unsafe` kernels did nothing for rank-0 index groups (spec runs
      once): Float64 sum/axpy/axpySelf/scal/dot/mul/gemv/ger/gemm and copySlice/copySliceSelf/
      swapSliceSelf, Complex64 sum/axpy/axpySelf/scal/mul/ger and the dot/gemv/gemm `Impl`
      baselines. Fixed with `Tensor.loopShape/loopStrides` (`Data/Tensor/LoopShape.lean`: rank 0 →
      one axis of extent 1, stride 0); regression tests in `Tests/RankZeroKernels.lean`.

Phase D (ports of local workarounds: N2, N5, N8, N10, N13, N19, A1–A6, D7, LeanAMR ints) is not
part of this plan; do it when a consumer asks.

## Integration (2026-10-12)

`gaps/float-literals` (A4, A6, B2, B3, C1, C2, C3) merged into `hierarchy/cleanup` (A1, A2, A3,
A5). Only textual conflict: `Data/Tensor/Algebra/Lawful.lean` (A3's rewritten `DataOps` section vs
A4's `getElem_axpy`/`instLawfulAxpy` and the old `CommRing`-based instances). Resolved by keeping
A3's instances and re-adding the Axpy laws in A3 style: `get_data_axpy` (flat data, `[RingOps K]`),
`instLawfulAxpy : LawfulAxpy K (Tensor X I)` with no hypothesis on `X`, and `getElem_axpy` derived
from it. Auto-merged and checked by hand: `RCLike/Basic.lean` (A2/A3 + `machinePrec`, B2 fields
and laws, `realAtan2`, `asin`, C1 `@[macro_inline]`), `RCLike/Lawful.lean` (ℝ instances get
`machinePrec := 0`, `acos/atan/atan2/pi` with `rfl` laws), `Tensor/Algebra/Ops.lean` (`instAxpy*`
land in A3's `[RingOps K]` section), `Prod/Algebra/Group.lean`, `NumLean.lean`, `Tests.lean`,
`lakefile.lean`, this plan (missing A4/A6/B3/C2 done notes added). `Tests/Axpy.lean`: generic
lawful example restated over `[RingOps K]` (plus a `CommRing` variant), `LawfulAxpy ℝ (ℝ^[Fin 3])`
and the `axpy_eq` law at `ℝ`. Status: `lake build NumLeanAll`, `lake test` (all registered tests
run) and `lake build prodIndexBenchmark scalarCompareBenchmark complex64GemvBenchmark` green;
acceptance greps clean (priority-30 instances all `scoped`, no `extends Norm`/`MetricSpace` under
`Interfaces/`, no `MachinePrecision`, one `inner`/`rnorm` source on `Tensor`).
`Tests/TensorReshape.lean` is not imported by `Tests.lean` (pre-existing, already so at `73d2d9d`).
