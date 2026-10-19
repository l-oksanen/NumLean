# Vector-space operations: products, real action on complex data, `AdjointSpace` (2026-10-19)

Owner decisions of 2026-10-19 (Tomáš). This note is the brief for every step; read it fully before
touching code, together with `NumLean/Interfaces/Algebra/README.md` and the design rules of
`ai/notes/hierarchy_cleanup_plan.md`, which still hold. Never `lake update`, never `lake clean`,
never build Mathlib (it is cached).

## Why

SciLeanReborn will generalize its algorithms from `R^[I]` to general vector spaces `X`. Examples are
Krylov methods, explicit and implicit ODE solvers, quadrature and interpolation values, root finding
and optimization. Typical `X` are tensors, nested tensors, products such as Navier–Stokes `(u, p)`,
and complex tensors (Schrödinger: real time, complex state). Generic code will take the existing
mixins, for example:

```lean
-- ODE: only the real action is needed, so complex states work too
{R Rs} [RealModelOps R Rs] {X} [AddGroupOps X] [SMul R X] [Axpy R X] [RNorm X R]
-- Krylov over K (real or complex)
{R K} [RCOps R K] {X} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]
```

**There is no `VectorSpaceOps` class, and there will be none.** The design rule "no bundled
normed-module tier" holds. A bundle (or `class abbrev`, probed on v4.34.1) is an ordinary structure
class. Its parent projections are instances, and the scalar `K` is not determined by
`AddGroupOps X`. With `[VSOps Float X] [VSOps Complex64 X]`, `AddGroupOps X` was found through
`VSOps ?K X` from whichever came first. The overlapping-instances linter then timed out
(`mk` ↔ projections loop).

Gaps found by `#synth` on 2026-10-19:

- `SMul Float (Complex64^[3])`, `Inner Float (Complex64^[3])`, `Axpy Float Complex64`: missing.
  Complex tensors act only over their storage scalar.
- `Axpy R R` for `[RealModelOps R Rs]`: missing, so an abstract real scalar is not a vector space
  over itself.
- Products: `AddGroupOps`, `Axpy` and `HasFlatRepr` exist. `RNorm` exists only at `ℝ`, as the max
  norm, written out again in four instances (`Data/Prod/Algebra/NormedGroup.lean`). There is no
  `Inner` on `X × Y`. Mathlib has none either: `Inner ℝ (ℝ × ℝ)`, `Inner ℝ (Fin 3 → ℝ)` and
  `Inner ℝ (WithLp 2 (ℝ × ℝ))` all fail to synthesize.
- `instance [Norm K] : RNorm K Real` (`Data/Scalars/Real/Algebra.lean`, auto-named
  `instRNormRealOfNorm`) makes "`rnorm` = Mathlib norm" a global rule for every type with a Mathlib
  `Norm`. Nothing refers to it by name. With it erased in a test file, `RNorm ℝ ℝ`, `RNorm ℂ ℝ`,
  `RNorm (ℝ^[3]) ℝ`, `RNorm (ℂ^[3]) ℝ` and the product `NormedAddGroupOps` still resolve through
  their own instances. On `ℝ^[n]` the two paths agree today (`with_reducible_and_instances rfl`
  passes). An L2 `RNorm` on products would create a second, numerically different instance at `ℝ`.
- `SMul ℝ (ℂ^[3])` resolves through Mathlib (restriction of scalars from `Module ℂ`).
  `Inner ℝ (ℂ^[3])` does not resolve.

(The Complex64 and `Axpy R R` gaps were closed in Phase 3; see its notes.)

## Design rules (fixed)

1. **Mixins, one instance per (operation, scalar, type).** Ops that depend on a scalar are
   `SMul K X`, `Axpy K X` and Mathlib's `Inner K X`. Ops that do not depend on it are
   `AddGroupOps X` and `RNorm X R` (`R` is the real scalar, an outParam). No new bundled data
   class.
2. **No generic instance that derives one scalar's operations from another's** (restriction of
   scalars, real from complex through `algebraMap`/`re`). At `K = R` such an instance duplicates the
   direct one without being definitionally equal to it. Real-on-complex instances are given per
   concrete storage (`Complex64`, `Complex32`), where the storage scalar is syntactically different
   from the real one. At `ℂ`, Mathlib's instances are used, never a second NumLean one.
3. **Model bundles fill fields from existing instances** (`toAxpy := inferInstance`), never by
   writing an operation again.
4. **Where Mathlib has an instance, NumLean reuses it** (`Prod`'s `Add`/`Zero`/`Neg`/`SMul`, the
   ℂ restriction of scalars, `Inner ℝ ℝ`). Where Mathlib has none, NumLean owns exactly one: `Inner`
   and `RNorm` on `X × Y`.
5. **`RNorm` is NumLean's computational Hilbert norm, decoupled from Mathlib's `Norm`.** On a
   product it is L2, `rnorm (x, y) = sqrt (rnorm x ^ 2 + rnorm y ^ 2)`, while Mathlib's `‖·‖` on
   `X × Y` stays the max norm (topology only). On tensors and scalars the two still agree
   (existing lemmas). `instRNormRealOfNorm` becomes a `def` (`RNorm.ofNorm`), never an instance.
6. **Laws are Props only.** The inner-product contract is `AdjointSpace`, as a **Prop mixin**:
   `class AdjointSpace (𝕜 E) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Inner 𝕜 E] : Prop`.
   Its fields are the `InnerProductSpace.Core` laws for the given `Inner` (conjugate symmetry,
   additivity and `smul` in the first argument, nonnegativity, definiteness) and the topological
   equivalence `∃ c d > 0, c‖x‖² ≤ re⟪x,x⟫ ≤ d‖x‖²`. `‖x‖₂ := √(re ⟪x, x⟫)` is a `def`. `Inner` is
   never a field, and there is no global `[AdjointSpace 𝕜 E] → Inner 𝕜 E` instance. Every type keeps
   its single `Inner` instance.
7. **Defeq discipline.** Round-trip tests use `with_reducible_and_instances rfl`, the transparency of
   instance unification, not plain `rfl`. Existing `Prod` round trips are upgraded or, where they
   asserted the removed max `rnorm`, deleted.
8. Style: full types, no `abbrev` for class bundles; `module`/`public import`/`@[expose]` as in
   the surrounding files; keep `@[hierarchy_graph …]` on new classes; comment density as in the
   surrounding code.
9. **No proofs about floating-point arithmetic; laws only at ℝ/ℂ.** Kernels or the compiler may fuse
   multiply-add or reorder operations, so not even `axpy a x y = a * x + y` is stated for floats.
   `Float`, `Float32`, `Complex64`, `Complex32` and their tensors get data instances and `#eval`
   checks on finite data only: no `Lawful*`/`LawfulData*` arithmetic instances, spec lemmas or `rfl`
   facts about their operations. Container and indexing facts (e.g. `LawfulSetElem (Float64Vector n)`)
   are not arithmetic and stay.

## Phase 1: Products: L2 `RNorm`, `Inner`; `RNorm.ofNorm` as a def [done]

- Turn `instRNormRealOfNorm` (`Data/Scalars/Real/Algebra.lean`) into `def RNorm.ofNorm`, not an
  instance. Fix every place that silently relied on it while elaborating (build `NumLeanAll` and
  `Tests`), by giving the type its own instance or by using `RNorm.ofNorm` as a term. Record the
  fixed places in this note.
- `Data/Prod/Algebra/NormedGroup.lean`: one generic `instance [RNorm A R] [RNorm B R] [ROps R] :
  RNorm (A × B) R` with `rnorm x := ROps.sqrt (a * a + b * b)` (`a`, `b` the component norms), over
  any real scalar `R` (so `Float^[3] × Float^[2]` gets a norm). The `Normed*Ops R (A × B)` instances
  get their `RNorm` parent from it, not by writing `rnorm` again. Remove the `max` versions and the
  bridge round trips that compared the bridged norm with `Prod.normedAddCommGroup`. Prove the
  `LawfulNormedAddGroupOps` laws for the product, including the triangle inequality of the L2
  combination. Check `Data/Prod/Algebra/{NormedRing,NormedField}.lean`, which build on the norm:
  keep them consistent with the new `RNorm`, or remove them if a law no longer holds. Record which,
  and why.
- `Data/Prod/Algebra/Inner.lean` (new): `instance [Inner K A] [Inner K B] [Add K] : Inner K (A × B)`,
  `inner x y := inner K x.1 y.1 + inner K x.2 y.2`, written with projections, not a pattern match.
  At `ℝ`/`ℂ` components prove `inner_prod_def`, and `requiv (rnorm x) ^ 2 = re ⟪x, x⟫` when both
  components satisfy it.
- `Tests/VectorSpaceDiamonds.lean` (new, imported by `Tests.lean`): for `Float^[3] × Float^[2]`,
  `ℝ^[3] × ℝ^[2]`, `(ℝ^[3] × ℝ^[2]) × ℝ` and `Complex64^[3] × Complex64^[2]`, the products from
  this phase must have exactly one route each. Check `#synth` and `with_reducible_and_instances rfl`
  between every path to `Add`, `Zero`, `Neg`, `SMul K`, `SMul ℕ`, `SMul ℤ`, `Axpy K`, `Inner K` and
  `RNorm`. Show that at `ℝ` the product's `rnorm` is the L2 value while `‖·‖` is the max (a concrete
  `norm_num` example). Also show that `RNorm (A × B) ℝ` has no second instance.

Phase 1 notes:

Status: done; all items above hold and the exit criterion is met.

- `instRNormRealOfNorm` became `@[instance_reducible] def RNorm.ofNorm (K : Type u) [Norm K] :
  RNorm K ℝ` (`Data/Scalars/Real/Algebra.lean`); the build of `NumLeanAll` and `Tests` showed no
  place that relied on it (none fixed). `Tests/VectorSpaceDiamonds.lean` has `#assert_no_instance`
  for `RNorm A ℝ` and `RNorm (A × B) ℝ` under `[Norm A] [Norm B]`.
- Products (`Data/Prod/Algebra/Normed*.lean`): `instRNormProd` is the only place that writes
  `rnorm` on `A × B` (L2, over any `ROps R`). `Normed{AddMonoid,AddGroup,Monoid,Group}Ops` on
  products have no fields and take `RNorm` from it; the `max` versions and the four bridge round
  trips against `Prod.normedAddCommGroup`/`Prod.normedCommGroup` are gone.
- `NormedRingOps` on products is kept and consistent: `instNormedRingOpsProd` has no fields and is an
  explicit default-priority instance. Without it, `NormedRingOps ℝ (ℝ × ℝ)` would depend on the
  order of two priority-50 candidates, the generic L2 one and the max one from
  `instNormedRingOpsOfNormedCommRing`. `rnorm_mul_le` holds for L2, because
  |a₁b₁|² + |a₂b₂|² ≤ (|a₁|² + |a₂|²)(|b₁|² + |b₂|²). The laws are proved in
  `NormedRing.lean` (`instLawfulDataNormedRingOpsProd`, `instLawfulNormedRingOpsProd`, with the
  same binders as `instLawfulNormedAddGroupOpsProd`; real helper `sqrt_sq_add_sq_le_mul`). This
  restores `LawfulNormedRingOps` on products, which had resolved through
  `instLawfulNormedRingOpsOfNormedCommRing` for the max norm and stopped resolving when the max
  instance was removed; the `[LawfulNormedRingOps A]` consumers in `NormedAlgebra/Lawful.lean`
  apply to products again.
- `NormedFieldOps` on products is kept as operations only (`instNormedFieldOpsProd`).
  `LawfulNormedFieldOps` never held on a product: zero divisors break `LawfulFieldOps`, and
  `rnorm_mul` fails on `(1, 0) * (0, 1)` for both the max and the L2 norm.
- Hidden max route: the Mathlib→Ops bridges (priority 50) applied to `Prod.normedAddCommGroup`
  still give a max-norm `NormedAddGroupOps ℝ (A × B)`
  (`instNormedAddGroupOpsOfNormedAddCommGroup (E := A × B)`). The default-priority product
  instances hide it from instance search; `Tests/VectorSpaceDiamonds.lean` shows both.
- Consequence: `LawfulNormedAddGroupOps`/`LawfulNormedGroupOps` on products of Mathlib normed groups
  no longer resolve through the bridge (the norm is now L2). The additive one is restored for L2
  (`instLawfulNormedAddGroupOpsProd`, below); the multiplicative one goes to the Phase 4 findings.
- `LawfulRNormOver R E` (`RCLike/Basic.lean`, after `LawfulRCOpsOver`) is a Prop mixin saying
  `requiv (E := E) r = requiv (E := R) r` for `r : R`. Every `LawfulDataRNorm E` carries its own
  `R ≃ ℝ`, so without it the norm values of the components of a product (in `R`) cannot be compared
  with `R`'s own `requiv`, which `ROps.sqrt` and `+`/`*` on `R` act through. The L2 product laws
  need it. Instances: scalars through `LawfulRCOpsOver` (`ℝ`, `ℂ`, `K := R`), tensors
  (`Tensor.instLawfulRNormOver`) and Mathlib normed groups over `ℝ` (priority 50, `rfl`).
- L2 laws on products (`Data/Prod/Algebra/NormedGroup.lean`): the product's `LawfulDataRNorm` is
  `R`'s own `requiv` (`instLawfulDataRNormProd`), so `LawfulRNormOver R (A × B)` holds by `rfl` and
  nested products compose. `requiv_rnorm_prod` gives `√(‖x.1‖² + ‖x.2‖²)` when both components
  satisfy `LawfulRNormOver R`; `instLawfulNormedAddGroupOpsProd` proves the laws from it, the
  bridged component normed groups and Minkowski in `ℝ²` (`sqrt_sq_add_sq_le`). This restores
  `LawfulNormedAddGroupOps` on products, now for the L2 norm (e.g. `ℝ × ℝ`,
  `(Fin 3 → ℝ) × ℝ^[2]`). The binder `[LawfulRNormOver R A]` comes after `[ROps R]
  [LawfulDataROps R]`, which its type needs.
- `Data/Prod/Algebra/Inner.lean`: `instInnerProd` (projections, `[Add K]`), `inner_prod_def` and
  `requiv_rnorm_prod_sq` (`requiv (rnorm x) ^ 2 = re ⟪x, x⟫` for a product whose components satisfy
  it); applied to `ℝ^[3] × ℝ^[2]` over `ℝ` and `ℂ^[3] × ℂ^[2]` over `ℂ` in the tests.
- Diamond tests (`Tests/VectorSpaceDiamonds.lean`): for `Float^[3] × Float^[2]`,
  `ℝ^[3] × ℝ^[2]`, `(ℝ^[3] × ℝ^[2]) × ℝ` and `Complex64^[3] × Complex64^[2]`, `#synth` finds one
  instance each of `Add` (`Prod.instAdd`), `Zero`, `Neg`, `SMul K` (`Prod.instSMul`), `SMul ℕ`,
  `SMul ℤ`, `Axpy K` (`instAxpyProd`), `Inner K` (`instInnerProd`) and `RNorm P R`
  (`instRNormProd`); the file also shows `rnorm (3,4) = 5` next to `‖(3,4)‖ = 4` at `ℝ × ℝ`.
  `with_reducible_and_instances rfl` holds between each and its other paths:
  `AddMonoidOps`/`AddGroupOps`/`NormedAddGroupOps R` parents, the `NormedAdd{Monoid,Group}Ops`
  `toRNorm`, and at `ℝ` Mathlib's `AddCommGroup`, `Module ℝ`, `NSMul.toSMul`, `ZSMul.toSMul` and
  `InnerProductSpace.toInner`. No instance had to be changed to make them agree.

Findings for Phase 4 (public instances removed or changed in Phase 1):

- The four `max` instances `NormedAddMonoidOps`/`NormedAddGroupOps`/`NormedMonoidOps`/
  `NormedGroupOps ℝ (A × B)` and the `NormedRingOps`/`NormedFieldOps` ones in
  `Data/Prod/Algebra/Normed*.lean` are replaced by the field-free generic `instNormed*OpsProd`
  over any `ROps R`, whose `rnorm` is the single L2 `instRNormProd`. Mathlib's `‖·‖` on `A × B`
  stays the max norm.
- The four bridge round-trip examples against `Prod.normedAddCommGroup`/`Prod.normedCommGroup`
  are deleted (they asserted the max `rnorm`).
- `instRNormRealOfNorm` (instance) → `RNorm.ofNorm` (non-instance def, `(K : Type u) [Norm K] :
  RNorm K ℝ`); nothing in the build relied on it.
- The Mathlib→Ops bridges (priority 50) applied to `Prod.normedAddCommGroup` still give a max-norm
  `NormedAddGroupOps ℝ (A × B)`, hidden from instance search by the default-priority product
  instances; reachable as `instNormedAddGroupOpsOfNormedAddCommGroup (E := A × B)`.
- `LawfulNormedGroupOps` on products no longer resolves through the bridge. The additive
  `LawfulNormedAddGroupOps` comes back for the L2 norm (`instLawfulNormedAddGroupOpsProd`). The
  multiplicative one is not restored in Phase 1.
- New class `LawfulRNormOver R E` (see above).
- `LawfulNormedFieldOps` on products never held (kept as operations only); `NormedRingOps` on
  products is kept with the L2 norm, and `LawfulNormedRingOps` is proved for it
  (`instLawfulNormedRingOpsProd`).

Exit criterion: `NumLeanAll` and `Tests` build, and `instRNormRealOfNorm` is not an instance. The
product has one L2 `RNorm` over any real `R` and one `Inner`, both lawful at ℝ, and the diamond
tests pass.

## Phase 2: `AdjointSpace` as a Prop mixin in NumLean [done]

The class exists as a data class in NumLeanAD (`NumLeanAD/Mathlib/AdjointSpace/{Basic,Adjoint,
Submodule,Calculus}.lean`, about 1000 lines; ported from PhysLib's `InnerProductSpace'`). Read it
there (read-only). **Do not edit NumLeanAD**; it will switch to the NumLean version in a later
change.

- `NumLean/Mathlib/AdjointSpace/` (new, next to `FiberedAddTorsor`) with the four files, restructured
  per rule 6.
  - `AdjointSpace 𝕜 E` takes `[Inner 𝕜 E]` and has only Prop fields.
  - `def AdjointSpace.toCore : InnerProductSpace.Core 𝕜 E` (with `toInner := inferInstance`), so
    that the existing proofs keep their shape.
  - `def norm₂` with the `‖x‖₂` notation.
  - The `WithLp 2 E` translation: a scoped L2 norm and inner product, `toL2`/`fromL2`.
  - Instances (all Props):
    - `InnerProductSpace 𝕜 E → AdjointSpace 𝕜 E`;
    - `AdjointSpace 𝕜 (E × F)` for the Phase 1 `Inner`;
    - `AdjointSpace 𝕜 (ι → E)` for a pi `Inner`. Mathlib has none; add it in the same file under
      rule 4, with the same defeq tests.
  - The adjoint operator, submodule and calculus material, ported.
  - No `sorry`.
- Tensor link: `AdjointSpace 𝕜 (Tensor X I)` follows from its `InnerProductSpace`. Add lemmas
  `requiv (rnorm x) = ‖x‖₂` for tensors and products at ℝ/ℂ.
- Tests: `AdjointSpace ℝ (ℝ^[3] × ℝ^[2])` and `AdjointSpace ℂ (ℂ^[3] × ℂ^[2])` synthesize. The
  `Inner` they use is the single Phase 1 instance (`with_reducible_and_instances rfl`).
  `toInnerProductSpaceWithL2` agrees with Mathlib's `WithLp 2 (E × F)` inner product on products.

Exit criterion: the four modules build without `sorry`, the instances and tests above pass, and
`NumLean.lean`/`NumLeanAll.lean` import them.

Phase 2 notes:

- Everything is in `namespace NumLean` (`NumLean.AdjointSpace`, `NumLean.norm₂`), as in
  `Mathlib/FiberedAddTorsor`.
- `AdjointSpace 𝕜 E` is a `Prop` class over `[Inner 𝕜 E]` with the five `InnerProductSpace.Core`
  laws (`conj_inner_symm`, `re_inner_nonneg`, `add_left`, `smul_left`, `definite`) and
  `inner_top_equiv_norm`. There is no `Norm₂` class and no `core` field; no instance gives
  `Inner` or `InnerProductSpace.Core` from it (`Tests/AdjointSpace.lean` asserts the latter).
- `norm₂ (𝕜) (x) := √(re ⟪x, x⟫)` takes `𝕜` explicitly (not determined by `x`). The notation
  `‖x‖₂` is *local* (`local notation "‖" x "‖₂" => norm₂ 𝕜 x`) in each section that fixes `𝕜`,
  like `⟪x, y⟫`; a global one cannot name `𝕜`. `norm₂_sq_eq_re_inner` replaces the old field.
- `AdjointSpace.toCore` is `@[reducible]`, so `toCore.toInner` is the given `Inner` at instance
  transparency (`with_reducible_and_instances rfl`). Ported proofs use it as `let`/`letI` where
  NumLeanAD wrote `hE.core`.
- All `WithLp 2 E` instances (`toNormWithL2`, `toInnerWithL2`, `toNormedAddCommGroupWithL2`,
  `toNormedSpaceWithL2`, `toInnerProductSpaceWithL2`, `CompleteSpace`) are `scoped` in
  `NumLean.AdjointSpace`; `open NumLean.AdjointSpace` (or `open scoped`) to use them.
  `norm_withLp2_eq_norm₂` holds by `rfl` without `|·|`.

- `instAdjointSpaceProd : AdjointSpace 𝕜 (E × F)` is stated for `instInnerProd` with Mathlib's max
  norm and `Prod.normedSpace`; the laws are componentwise and `inner_top_equiv_norm` is NumLeanAD's
  proof (`c = min c₁ c₂`, `d = 2 * max d₁ d₂`). No second product `Inner`, no `prod_inner_apply'`.
- Agreement of `AdjointSpace.toInnerProductSpaceWithL2 (E := E × F)` with Mathlib's
  `WithLp.instProdInnerProductSpace` (generic `InnerProductSpace` components, and `ℝ^[3] × ℝ^[2]`,
  `ℂ^[3] × ℂ^[2]`): the equality of the two `toInner` and the pointwise equality of `inner`
  both hold by `rfl` (default transparency). Neither holds at `with_reducible_and_instances rfl`
  (the two `WithLp 2 (E × F)` instances reach `Seminormed` through different paths, and `WithLp.fst`
  is a plain def), so `Tests/AdjointSpace.lean` uses `rfl`.

- New global instance `instInnerPi {K ι E : Type*} [Fintype ι] [Inner K E] [AddCommMonoid K] :
  Inner K (ι → E)`, `inner x y := ∑ i, inner K (x i) (y i)`, with `inner_pi_def` (`rfl`). Mathlib
  has an `Inner` only on `WithLp 2 (ι → E)`, so `Inner ℝ (Fin 3 → ℝ)` did not synthesize (rule 4).
  `instAdjointSpacePi : AdjointSpace 𝕜 (ι → E)` uses it with Mathlib's sup norm (`Pi.normedSpace`);
  `inner_top_equiv_norm` has `c`, `card ι * d` and a maximizing index, with `c = d = 1` for empty
  `ι`. The tests check that the pi `Inner` on `Fin 3 → ℝ` and `Fin 2 → ℂ^[3]` is `instInnerPi` over
  the component `Inner` (`with_reducible_and_instances rfl`).
- Files: `NumLean/Mathlib/AdjointSpace/{Basic,Adjoint,Calculus,Submodule}.lean` (umbrella
  `NumLean.Mathlib.AdjointSpace`, all imported by `NumLean.lean`), and
  `NumLean/Data/Tensor/Algebra/AdjointSpace.lean` (imported by `NumLean.lean` only, not by the
  `Tensor/Algebra.lean` umbrella). Main declarations: `NumLean.AdjointSpace`, `AdjointSpace.toCore`,
  `norm₂`, `HasAdjoint`, `adjoint`, `fderivInnerCLM'`, `HasFDerivAt.inner'`,
  `DifferentiableAt.inner'`, `AdjointSpaceSubmodule.*`, and the primed inner lemmas.
- `Adjoint.lean`: `HasAdjoint` needs only the `Inner`s; lemmas that do not use the laws
  (`congr_adj`, `hasAdjoint_id`, `comp`, …) are generalised with `omit` rather than carrying unused
  `AdjointSpace`/normed section variables (no `unusedSectionVars` warnings). `prodMk`/`fst`/`snd`
  go through `inner_prod_def`. `Calculus.lean` adds `[Inner ℝ F]` to its section variables, and
  `Submodule.lean` is ported unchanged. NumLeanAD's `_root_.adjoint` is `NumLean.adjoint`.
- Tensor link: `AdjointSpace K (Tensor X I)` comes from `instInnerProductSpaceRCLike` through the
  generic instance. `Tensor.requiv_rnorm_eq_norm₂` (from `norm₂_eq_norm`) and
  `requiv_rnorm_prod_eq_norm₂` (from Phase 1's `requiv_rnorm_prod_sq`, with `hA`, `hB` such as
  `Tensor.norm_sq_eq_reHom_inner`) are tested at `ℝ^[3]`, `ℂ^[3]`, `ℝ^[3] × ℝ^[2]`, `ℂ^[3] × ℂ^[2]`; the nested `(ℝ^[3] × ℝ^[2]) × ℝ` is only checked to synthesize, with no `requiv`
  example.
- Findings for Phase 4: the new global instances are `instAdjointSpaceOfInnerProductSpace`,
  `instAdjointSpaceProd`, `instAdjointSpacePi` and `instInnerPi`. NumLeanAD's root
  `AdjointSpace`/`norm₂`/`HasAdjoint` coexist with the `NumLean.` versions until NumLeanAD switches.

## Phase 3: Real action on complex data; scalars as vector spaces [done]

Owner decision (2026-10-19), replacing the earlier "prove the laws at the lawful level" text: see
design rule 9. Proofs only at Mathlib's ℝ and ℂ (and `ℝ^[I]`, `ℂ^[I]`).

1. **Complex64** (rule 2, per storage).
   - Scalars: `Axpy Float Complex64` (`⟨a * x.re + y.re, a * x.im + y.im⟩`) and
     `Inner Float Complex64` (`a.re * b.re + a.im * b.im`).
   - Tensors with `Complex64Vector` storage (generic in `X`, `I`): `SMul Float`, `Axpy Float`,
     `Inner Float` (= `re` of the complex dot). They use native C kernels over the `2n`
     interleaved floats (externs in `Complex64/NativeKernels.lean`, C in `c/`).
   - Checks: `#eval` checks against the route through the complex scalar
     (`algebraMap r : Complex64`). Benchmarks go in the existing compiled `complex64GemvBenchmark`
     exe (`Benchmarks/Complex64GemvBenchmark.lean`; the lakefile is fixed), recorded in this note;
     the native route must not be slower. No lemmas.
2. **Remove** `LawfulAxpy` on `Float`/`Float32`/`Complex64`/`Complex32` and any other arithmetic
   law instance or lemma on float types. List the removals and their downstream users in the
   Phase 3 Findings.
3. **ℂ level.** `SMul ℝ (ℂ^[3])` resolves through Mathlib's instance `NormedSpace.complexToReal`.
   `Inner ℝ (ℂ^[3])` does not resolve because Mathlib makes `InnerProductSpace.complexToReal` a
   `def` on purpose (`Mathlib/Analysis/InnerProductSpace/Basic.lean`, diamond with
   `PiLp.innerProductSpace`). NumLean adds no instance (rule 2). The tower law
   `r • x = algebraMap ℝ ℂ r • x` and `inner ℝ x y = re (inner ℂ x y)` are proved at `ℂ^[3]` in
   `Tests/VectorSpaceDiamonds.lean`, using Mathlib's restriction locally. At Complex64 there are
   only `#eval` checks.
4. **Complex32**: `Axpy Float32 Complex32`, `Inner Float32 Complex32` and the `RCOps` smul hygiene
   only. Tensor instances are deferred until `Complex32Vector` has a tensor stack (`Complex32^[3]`
   does not elaborate today).
5. **`Axpy R R` for abstract real scalars**: add `Axpy R R` to `RealModelOps` as a parent. Each
   concrete model fills it from the existing instance (`Axpy Float Float`, `Axpy ℝ ℝ`, …; rule 3).
   There is no complex model bundle class (`Data/Scalars/Real/ComplexModel.lean` only has `ℂ`
   instances); do not add one. Test: `#synth Axpy R R` under `[RealModelOps R Rs]`, and
   `with_reducible_and_instances rfl` between the bundle route and the concrete instance for
   `Float` and `ℝ`.
6. **Hygiene**: `RCOps Float Complex64` (and `Complex32`) takes its `smul` from the existing
   `SMul Float Complex64` instance instead of writing it again.
7. **Diamond tests** in `Tests/VectorSpaceDiamonds.lean`:
   - `Float^[3]`: one `SMul Float`, the storage `Tensor.instSMul`; the new instance does not apply.
   - `Complex64^[3]`: one `SMul Float` and one `SMul Complex64`.
   - Tower law and inner relation at Complex64 by `#eval` only (done; the `ℂ^[3]` versions are
    proved).

Exit criterion: `NumLeanAll` and `Tests` build, and all of the following hold:
- The Complex64 scalar and tensor real-on-complex instances exist with native kernels, are
  `#eval`-checked against the complex route, and have benchmarks recorded here.
- The Complex32 scalar instances exist.
- `RCOps` takes `smul` from the `SMul` instance.
- No arithmetic law or lemma exists on float types (removals in Findings).
- The tower law and `inner ℝ = re inner ℂ` are proved at `ℂ^[3]`.
- The diamond tests pass.
- `Axpy R R` resolves for abstract `R`.

### Phase 3 notes

**Findings (removed by rule 9).**
- Removed `instance : LawfulAxpy Float Float` (`Data/Scalars/Float64/Algebra.lean`),
  `LawfulAxpy Float32 Float32` (`Float32/Algebra.lean`), `LawfulAxpy Complex64 Complex64`
  (`Complex64/Algebra.lean`) and `LawfulAxpy Complex32 Complex32` (`Complex32/Algebra.lean`). The
  `Axpy` data instances stay.
- `Tests/Axpy.lean`: dropped `example : LawfulAxpy Float Float`; `LawfulAxpy Float (Float × Float)`
  became `LawfulAxpy ℝ (ℝ × ℝ)` (the generic `Prod` instance stays covered); the
  `Axpy.lawfulAxpy_ofSMulAdd` example is now generic in `{R X} [SMul R X] [Add X]`. The
  `Axpy Float …` data examples and the runtime `run` checks stay (finite-data checks).
- Downstream: projects that use `LawfulAxpy` at these types (or `simp [LawfulAxpy.axpy_eq]` there)
  lose it; they are not checked here. Nothing in NumLean used them.
- Audit of `NumLean/`, `Tests/`, `Benchmarks/` found no other arithmetic law or lemma on float
  types. Kept, reviewed:
  - `LawfulSetElem (Float64Vector n)` and the `Float64Array`/`Float32Vector`/`Complex64Vector`
    size, `getElem`, `set`, `push`, `append` lemmas, `Float64Vector.fold_equiv`: container facts.
  - Generic `HasFlatRepr` scalar `Lawful{Add,Mul,SMul,…} R Rs` instances
    (`Interfaces/HasFlatRepr/Lawful.lean`): component access on a scalar, the same operation on both
    sides, generic in `R`.
  - `LawfulTensorRingOps (Vector K) K` and the `Vector` scatter lemmas: generic reference model.
  - `Tests/FloatLiterals.lean` cast `rfl`s: they identify the cast instance, not arithmetic.
  - Experimental `HasKernelExpr` rules: DSL denotation, the same Float operation on both sides.

**Benchmarks (native real action vs the complex-scalar route).** 2026-10-19, `Complex64^[n]`,
`Benchmarks/Complex64GemvBenchmark.lean`, best of 5 trials, output threaded through the loop (the
dot threads an accumulator). Command: `lake build complex64GemvBenchmark && lake exe
complex64GemvBenchmark`. "Complex route" is `algebraMap r • x`, `Axpy.axpy (algebraMap r) x y`,
`RCOps.re (inner Complex64 x y)`; "native" is the `Float` instance over the `2n` interleaved floats.
Checksums of both routes agree.

| op    | n     | complex route | native   | speedup |
|-------|-------|---------------|----------|---------|
| scal  | 16    | 163.5 ns      | 26.2 ns  | 6.2x    |
| axpy  | 16    | 219.3 ns      | 27.9 ns  | 7.9x    |
| inner | 16    | 182.5 ns      | 24.5 ns  | 7.5x    |
| scal  | 1024  | 1.7 µs        | 857.7 ns | 2.0x    |
| axpy  | 1024  | 2.1 µs        | 968.5 ns | 2.2x    |
| inner | 1024  | 1.7 µs        | 497.1 ns | 3.4x    |
| scal  | 65536 | 100.8 µs      | 56.9 µs  | 1.8x    |
| axpy  | 65536 | 127.2 µs      | 99.3 µs  | 1.3x    |
| inner | 65536 | 100.8 µs      | 62.9 µs  | 1.6x    |

The native route is faster in every case. The first version of the `realDot` kernel (one
accumulator, index order) was slower than the complex route at n = 1024 and 65536 (0.93x and
0.84x): a single dependency chain of `2n` additions against two chains in the complex dot. The
kernel now sums in four lanes (lane `j` takes `k ≡ j (mod 4)`, result `(l₀ + l₁) + (l₂ + l₃)`); the
Lean reference `Complex64Vector.realDot` and `Tests/Complex64NativeKernels.lean` state the same
order. Scal and axpy are memory bound and unchanged.

**ℂ level.** Mathlib has a restriction `InnerProductSpace.complexToReal`
(`Mathlib/Analysis/InnerProductSpace/Basic.lean`), but it is a `def` on purpose: as an instance it
would be a diamond with `PiLp.innerProductSpace` on `ℂ^n`. So `Inner ℝ (ℂ^[3])` does not resolve
(`#assert_no_instance`), while `SMul ℝ (ℂ^[3])` does, through the instance
`NormedSpace.complexToReal`. NumLean adds no instance (rule 2). In `Tests/VectorSpaceDiamonds.lean`
(section "ℂ level"), `complexTensor_real_smul_eq` (`r • x = algebraMap ℝ ℂ r • x`, from
`algebraMap_smul`) needs no restriction, and `complexTensor_real_inner_eq_re`
(`inner ℝ x y = re (inner ℂ x y)`, from `real_inner_eq_re_inner`) uses
`attribute [local instance] InnerProductSpace.complexToReal` in its own section. At Complex64 the
same relations are `#eval` checks on finite data only (`Tests/RealOnComplexEval.lean`).

**Kernels and checks (conventions for later phases).**
- The C kernels are built with `-ffp-contract=off` (lakefile). Even so, rule 9 holds: no statement
  about their rounding is made, only the `#eval` checks below.
- `Tensor.instAxpyFloatComplex64` passes `y.data` as the owned argument, so it mutates `y` when it
  is exclusive (like `Tensor.instAxpy`); scal and axpy copy through `ensure_exclusive` otherwise.
  The `#eval` checks confirm shared inputs stay unchanged.
- The checks are build-time `#eval`s (a failing check fails the build) in
  `Tests/RealOnComplexEval.lean` and `Tests/Complex64NativeKernels.lean`, on n = 0, 1, 3 (or 7), 37.
  In a `module` test file the interpreter needs `import meta NumLean` (`public meta import NumLean`)
  to find the IR of the library definitions. Scal and axpy are compared exactly per component, the
  dot exactly on small-integer data and within a relative tolerance on pseudo-random data.
- The Phase 3 gaps listed under *Why* (`SMul`/`Inner`/`Axpy` Float on Complex64, `Axpy R R`) are now
  closed; `Inner ℝ (ℂ^[3])` stays unresolved by design.

**Complex32 deferral.** Only the scalar instances (`Axpy Float32 Complex32`,
`Inner Float32 Complex32`) and the `RCOps` smul hygiene are done. Tensor instances wait until
`Complex32Vector` has a tensor stack (`Complex32^[3]` does not elaborate today).

**Files and main declarations.**
- `Data/Scalars/{Complex64,Complex32}/Algebra.lean`: `instAxpyFloatComplex64`,
  `instInnerFloatComplex64`, `instAxpyFloat32Complex32`, `instInnerFloat32Complex32`; the `RCOps`
  instances take `smul` from the `SMul` instance.
- `c/complex64_tensor_ops.c`, `Complex64/NativeKernels.lean`, `Complex64/TensorAlgebra.lean`,
  `Complex64/Impl/TensorAlgebra.lean`: `Complex64Vector.realScal`, `realAxpy`, `realDot` (native,
  with per-element reference definitions, no lemmas).
- `Data/Scalars/Complex64/RealAction.lean`: `Tensor.instSMulFloatComplex64`,
  `Tensor.instAxpyFloatComplex64`, `Tensor.instInnerFloatComplex64`.
- `Interfaces/RealModel.lean`, `Float64/RealModel.lean`, `Real/RealModel.lean`: `Axpy R R` parent
  of `RealModelOps`, filled with `toAxpy := inferInstance`.
- Tests: `Tests/RealOnComplexEval.lean` (build-time `#eval` checks), `Tests/VectorSpaceDiamonds.lean`,
  `Tests/RealModel.lean`, `Tests/Complex64NativeKernels.lean`, `Tests/Axpy.lean`;
  `Benchmarks/Complex64GemvBenchmark.lean`.

**New global instances (for the Phase 4 Findings).** The four scalar instances above, the three
`Tensor.inst*FloatComplex64` instances, and the new parent projection `RealModelOps.toAxpy`
(`Axpy R R` from any `[RealModelOps R Rs]`). No instance was changed or removed besides the four
`LawfulAxpy` instances (rule 9), and no `Inner ℝ (ℂ^[n])` instance was added.

**Exit criterion check.** `NumLeanAll` and `Tests` build. The Complex64 scalar and tensor
instances exist with native kernels, are `#eval`-checked against the complex route, and have
benchmarks above. The Complex32 scalar instances exist. `RCOps` takes `smul` from the `SMul`
instance. No arithmetic law or lemma exists on float types. The tower law and
`inner ℝ = re inner ℂ` are proved at `ℂ^[3]`. The diamond tests pass. `Axpy R R` resolves for
abstract `[RealModelOps R Rs]`.

## Phase 4: Documentation, audit, downstream notes [done]

- `NumLean/Interfaces/Algebra/README.md`: a section "Vector spaces" with the nine rules above, the
  generic signatures from *Why*, and the product/`AdjointSpace` convention (`RNorm` = Hilbert norm,
  `‖·‖` = Mathlib's topology).
- Audit: grep for instances that build one scalar's ops from another's (`algebraMap`, `re`, `ofReal`
  inside `instance` bodies) and for remaining plain-`rfl` round trips on `Prod`. Fix them, or list
  them with the reason they are safe.
- Findings for the owner: every public instance removed or changed (the `max` product norms,
  `instRNormRealOfNorm`, …) with its replacement. Downstream projects (SciLeanReborn, LeanFMM,
  LeanFEM, NumLeanAD) are not edited by this plan; the owner checks their builds after the merge.

Exit criterion: README section written, audit list in this note, Findings complete.

Status: done; all items above hold and the exit criterion is met. The README section is
"Vector spaces" in `NumLean/Interfaces/Algebra/README.md`; the audit and the Findings are in the
Phase 4 notes below. This closes the plan: the remaining work is the owner's downstream build check
after the merge.

### Phase 4 notes

**Audit.** Method: grep `NumLean/`, `Tests/`, `Benchmarks/` for `algebraMap`, `ofReal` and coercions,
`re`/`RCOps.re`/`RCLike.re`/`reHom`, `restrictScalars`/`complexToReal`/`IsScalarTower` inside
`instance` bodies; and for `Prod`/`×` round trips (`inferInstance = …`) proved by plain `rfl`.
The question for each hit: does an instance build one scalar's action or ops out of another's, so
that two syntactically different routes to the same structure could appear?

Fixed in s2:
- `instRCOpsRealComplex`: `smul r z := r • z` (Mathlib's `SMul ℝ ℂ`, was `(r : ℂ) * z`); diamond
  tests against `Algebra.toSMul` and `⇑(algebraMap ℝ ℂ)` in `Tests/VectorSpaceDiamonds.lean`.
- The six product bridge round trips in `Data/Prod/Algebra/{Group,Ring}.lean` now use
  `with_reducible_and_instances rfl`.

Safe:
- Mathlib→Ops bridges `instRCOpsOfRCLike` (`smul := inst.smul`, `algebraMap := algebraMap ℝ K`,
  `re := RCLike.re`: Mathlib's own structure, priority 50) and `instNormedAlgebraOpsOfNormedAlgebra`
  (`smul := inst.smul`).
- Scoped Ops→Mathlib bridge `instAlgebraOfOps` (not global; agreement with `inst.toAlgebra` is a
  theorem in `NormedAlgebra/Lawful.lean`) and the reducible def `inferRCLike` (its `smul` is
  spelled via `requiv.invFun` on purpose, so that it is Mathlib's `RCLike ℝ` at instance transparency;
  see its docstring). Neither is a global instance.
- Per-storage instances `SMul`/`Axpy`/`Inner Float Complex64`, the Float32/Complex32 ones,
  `RCOps Float Complex64`/`RCOps Float32 Complex32` (`algebraMap r := ⟨r, 0⟩`, `re`), and
  `Tensor.inst{SMul,Axpy,Inner}FloatComplex64` (rule 2: the storage scalar is syntactically
  different from the real one; `smul` taken from the `SMul` instance, tested).
- `RCOps Float Float`, `RCOps Float32 Float32` (same scalar, identity `algebraMap`/`re`).
- `instRCOpsRealComplex`'s `algebraMap r := r` and `re := Complex.re` (the operations this instance
  defines; `algebraMap` agrees with `algebraMap ℝ ℂ` at instance transparency, tested in s2).
- `Tensor.instRNorm` (`Data/Tensor/Algebra/Ops.lean`, `sqrt (re ⟪x, x⟫_K)`): the single
  scalar-independent `RNorm` of the type, not a second action.
- Prop instances using `re`/`reHom`/`algebraMap`/`ofReal` only in proofs or fields of Prop classes:
  `Tensor.instInnerProductSpace`/`instInnerProductSpaceRCLike`, `instAdjointSpaceProd`/
  `instAdjointSpacePi`, `instLawfulDataRCOpsRealComplex`, `instLawfulRCOpsRealComplex` (`Real/ComplexModel.lean`, Prop-valued, derived from the `RCLike` bridge),
  `instLawfulROpsOfRCLikeReal`, `instLawful*OfRCLike`, `HTuple.instIsScalarTower`.
- `Tests/VectorSpaceDiamonds.lean`'s `attribute [local instance] InnerProductSpace.complexToReal`:
  local to one test section.

Plain `rfl` that stays:
- The `WithLp 2 (E × F)` agreement examples in `Tests/AdjointSpace.lean`: they do not hold at
  instance transparency (two `Seminormed` paths, `WithLp.fst` a plain def); see the Phase 2 notes.
- Unfolding lemmas, not round trips: `inner_prod_def`, `rnorm_prod_def`, `FiberedAddTorsor`
  `prod_vadd`/`prod_vsub`/`mprod_*`, `IndexType.fromFin_prod`, `Prod/Fold.lean`, `Prod/Order.lean`,
  `Data/Sigma.lean` (Sigma, not Prod).
- Type-notation and data tests in `Tests/TensorNotation.lean`, `Tests/TensorReshape.lean`.
- Plain-`rfl` round trips not on `Prod` are outside this audit and left as they are:
  `Tests/RealModel.lean` (~lines 25–55), `Tests/RNormBridge.lean`, `RCLike/Lawful.lean`
  `rclikeOfRCOps ℝ`, `HTuple/Algebra.lean` `ZSMul.toSMul`.

**Findings for the owner.** One list of everything this plan removed or changed in `NumLean/`
(checked against `git diff f331317 HEAD -- NumLean`; the per-phase findings above stay as the
detailed record). Downstream projects are not edited by this plan; the owner checks their builds
after the merge.

*Removed or changed (public)*
- The four `max` instances `Normed{AddMonoid,AddGroup,Monoid,Group}Ops ℝ (A × B)` were anonymous;
  Lean derives the names `NumLean.instNormed{AddMonoid,AddGroup,Monoid,Group}OpsRealProd` (derived,
  not read from the old source; checked by declaring the same signatures in a scratch file). They
  are replaced by the field-free `instNormed{AddMonoid,AddGroup,Monoid,Group}OpsProd`, generic over
  any `ROps R`, whose `RNorm` parent is the L2 `instRNormProd`.
- `NormedRingOps ℝ (A × B)` and `NormedFieldOps ℝ (A × B)` (derived names
  `instNormedRingOpsRealProd`, `instNormedFieldOpsRealProd`) → `instNormedRingOpsProd`,
  `instNormedFieldOpsProd`, generic over `R`. `LawfulNormedFieldOps` on products never held and
  still does not.
- `instRNormRealOfNorm` (`instance [Norm K] : RNorm K Real`) → `RNorm.ofNorm (K) [Norm K] : RNorm K ℝ`,
  a non-instance `@[instance_reducible] def`. Code that needs "`rnorm` = Mathlib norm" at a type
  without its own `RNorm` writes `RNorm.ofNorm K` (or `letI`). Nothing in NumLean or its tests
  relied on it.
- Semantic change: `rnorm` on products is now L2, `sqrt (rnorm x ^ 2 + rnorm y ^ 2)`. Values and
  tolerances of any norm taken on a product change (`rnorm (3, 4) = 5` instead of `4` at `ℝ × ℝ`),
  and `requiv (rnorm x) = ‖x‖` no longer holds on products, because Mathlib's `‖·‖` is still the max
  norm. Use `requiv (rnorm x) = ‖x‖₂` (`requiv_rnorm_prod_eq_norm₂`). The bridged
  `NormedAddGroupOps ℝ (A × B)` from `Prod.normedAddCommGroup` (max) still exists as
  `instNormedAddGroupOpsOfNormedAddCommGroup (E := A × B)` but is shadowed.
- `LawfulNormedGroupOps` on products is lost (it resolved through the max bridge), with no
  replacement. `LawfulNormedAddGroupOps` (`instLawfulNormedAddGroupOpsProd`) and
  `LawfulNormedRingOps` (`instLawfulNormedRingOpsProd`) are restored for the L2 norm.
- `LawfulAxpy` removed on `Float`, `Float32`, `Complex64`, `Complex32` (`LawfulAxpy X X` for each; no
  replacement, rule 9). The `Axpy` data instances stay.
- `RealModelOps` has a new parent `Axpy R R` (`RealModelOps.toAxpy`). **Lean fills it
  automatically:** a `RealModelOps` instance written with `where`/`{}` and no `toAxpy` still elaborates
  when `Axpy R R` resolves for the concrete scalar (checked with
  `instance : RealModelOps Float64 Float64Vector := {}` in a scratch file against this tree). The
  in-tree instances (`Float64/RealModel.lean`, `Real/RealModel.lean`) nevertheless say
  `toAxpy := inferInstance` explicitly (rule 3). A downstream instance for a scalar without an
  `Axpy R R` instance must provide one or give `toAxpy`.
- The `smul` fields of `RCOps Float Complex64`, `RCOps Float32 Complex32` and `RCOps ℝ ℂ` now come from
  the `SMul` instances (`r • z`) instead of being written out (`⟨r * z.re, r * z.im⟩`,
  `(r : ℂ) * z`). Definitional rewrites: the values do not change.
- Plain-`rfl` product bridge round trips in `Data/Prod/Algebra/{Group,Ring}.lean` are now
  `with_reducible_and_instances rfl` (examples, not public declarations).

*New global instances and classes*
- Products: `instRNormProd`, `instInnerProd`, `instLawfulDataRNormProd`, `instLawfulRNormOverProd`,
  `instLawfulNormedAddGroupOpsProd`, `instLawfulNormedRingOpsProd` (and the supporting
  `instNormed*OpsProd`, `instLawfulData*Prod`, `instLawfulNormedAddMonoidOpsProd`).
- The class `LawfulRNormOver R E` with `instLawfulRNormOverOfLawfulRCOpsOver`, `Tensor.instLawfulRNormOver`
  and (priority 50) `instLawfulRNormOverOfNormedAddCommGroup`.
- `NumLean.instAdjointSpaceOfInnerProductSpace`, `instAdjointSpaceProd`, `instAdjointSpacePi`.
- `instInnerPi`: a new global `Inner K (ι → E)` (`∑ i, inner (x i) (y i)`, `[Fintype ι] [AddCommMonoid K]`).
  Mathlib has an `Inner` only on `WithLp 2 (ι → E)`, so this can clash with downstream code that
  defines its own pi inner product on `ι → E`.
- Real-on-complex: `Axpy Float Complex64`, `Inner Float Complex64`, `Axpy Float32 Complex32`,
  `Inner Float32 Complex32` (anonymous, scalar level) and `Tensor.instSMulFloatComplex64`,
  `Tensor.instAxpyFloatComplex64`, `Tensor.instInnerFloatComplex64`.
- The parent projection `RealModelOps.toAxpy` (`Axpy R R` from any `[RealModelOps R Rs]`).
- NumLeanAD's root `AdjointSpace`, `norm₂`, `HasAdjoint`, `adjoint` coexist with the `NumLean.`
  versions of the same names until NumLeanAD switches (it does not require NumLean today).

**Downstream grep hints** (read-only, 2026-10-19; `.lake` and `.agentcall` excluded; not builds).
LeanFMM was not found; `~/Documents/FastMultipoleMethod` was read instead. All four directories
were readable. The hits are hints, not failures.
- SciLeanReborn (requires `../NumLean`): no hits for `instRNormRealOfNorm`, `LawfulAxpy`,
  `AdjointSpace`, `HasAdjoint`, the old product auto-names, `LawfulNormedGroupOps`, a pi `Inner`
  or an `instance … RealModelOps`. 152 uses of `[RealModelOps R Rs]` as a hypothesis (unaffected: the
  new `Axpy R R` parent only adds an instance), `class ValueSpace … extends AddGroupOps Y, SMul R Y,
  RNorm Y R` (`Basic.lean`) with its tensor and scalar instances, and `RNorm.rnorm` on tensors
  (`Quadrature/…/Adaptive.lean`, `LinearAlgebra`): scalars and tensors keep `requiv (rnorm x) = ‖x‖`.
  No `rnorm` on a product found. Check: the `ValueSpace` instances if a product is ever added, and
  the 11 `Axpy` mentions for a clash with the new `RealModelOps.toAxpy`.
- LeanFEM (requires `../NumLean`): no hits for any removed name. 109 `[RealModelOps R Rs]`
  hypotheses (unaffected), no `RealModelOps`/`Inner` instances, no `rnorm`. 17 `attribute [local
  instance]` lines are about finiteness instances, not NumLean ones.
- FastMultipoleMethod (requires `../NumLean`): no hits for any removed name, no `RealModelOps`. 14
  `RNorm.rnorm (R := Float)` uses on `Complex64` values (`FMMImplTests/Main.lean`,
  `Spec/Flat/*`): scalar `RNorm`, unaffected.
- NumLeanAD: its `lakefile.lean` requires only Mathlib, so its build does not see this plan. Its own
  `AdjointSpace` (a data class with `instance [AdjointSpace 𝕜 E] : Inner 𝕜 E`, `local instance :
  Inner 𝕜 (E × F)` in `Mathlib/AdjointSpace/Basic.lean:385`), `norm₂`, `HasAdjoint` and `adjoint`
  (about 520 / 160 / 420 mentions) are the pre-port versions; once it imports NumLean it must drop
  them for the `NumLean.` ones (Prop mixin over a given `Inner`, no `Inner` instance from it).

**Exit criterion check.** README section written (`NumLean/Interfaces/Algebra/README.md`,
"Vector spaces"), audit list in this note (Phase 4 notes, **Audit**), Findings complete (above).
