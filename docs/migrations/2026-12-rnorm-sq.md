# The squared norm `rnormSq` and the notation `‖x‖₂` (December 2026, for downstream packages)

`RNorm K R` (`NumLean/Algebra/Normed.lean`) has two fields, the squared norm first:

```lean
class RNorm (K : Type u) (R : outParam (Type v)) where
  rnormSq : K → R
  rnorm : K → R
```

`rnormSq` is the primitive: a tensor computes `rnormSq x = re ⟪x, x⟫` (one `dot` kernel at the floats) and
`rnorm x = sqrt (rnormSq x)`; a product adds the `rnormSq` of its components and a function on a finite type
`ι → E` sums them. `rnorm` stays a field so that a scalar keeps its exact `abs` (floats) or hypot-style `abs`
(complex floats) and a tensor can later get a scaled `nrm2`. The class cannot name a square root on `R`, so
there is no default: every instance gives both.

| Type | `rnormSq x` | `rnorm x` |
|---|---|---|
| `Float64`, `Float32` | `x * x` | `abs x` |
| `Complex64`, `Complex32` | `re * re + im * im` | hypot-style `abs` |
| `ℝ`, `ℂ`, any `NormedAddCommGroup` (bridge) | `‖x‖ ^ 2` | `‖x‖` |
| `Tensor X I` | `re ⟪x, x⟫` | `sqrt (rnormSq x)` |
| `R^⟦n⟧` (`SmallTensor`) | `dot x x` | `norm x` |
| `A × B` | `rnormSq x.1 + rnormSq x.2` | `sqrt (rnormSq x)` |
| `ι → E`, `[Fintype ι] [AddCommMonoid R]` (new) | `∑ i, rnormSq (x i)` | `sqrt (rnormSq x)` |

## Notation (global)

| Notation | Term |
|---|---|
| `‖x‖₂` | `RNorm.rnorm x` |
| `‖x‖₂²` | `RNorm.rnormSq x` |
| `‖x‖₂[R]` | `RNorm.rnorm (R := R) x` |
| `‖x‖₂²[R]` | `RNorm.rnormSq (R := R) x` |

The notation is not scoped: it needs no `open NumLean`. Goals print `‖x‖₂` and `‖x‖₂²`. The simp normal form of
a squared norm is `‖x‖₂²`: `LawfulRNorm.rnorm_sq : ‖v‖₂ ^ 2 = ‖v‖₂²` and
`LawfulNormedAddGroupOps.rnorm_sq : toReal ‖x‖₂ ^ 2 = toReal ‖x‖₂²` are `@[simp]`. A package with its own
`‖x‖₂` notation gets ambiguous parses and has to drop it.

## Laws

| Class | New field |
|---|---|
| `LawfulRNorm X` | `rnorm_sq : ∀ v, ‖v‖₂ ^ 2 = ‖v‖₂²` |
| `LawfulRNormInner 𝕜 X` | `rnormSq_eq_re_inner : ∀ v, ‖v‖₂² = RCLike.re ⟪v, v⟫` |
| `LawfulNormedAddGroupOps E` (so also the ring, field and `LawfulRCOps` tiers) | `rnorm_sq : ∀ x, toReal ‖x‖₂ ^ 2 = toReal ‖x‖₂²` |
| `LawfulRCOps K` | `rnormSq_eq_def : ∀ z, toReal ‖z‖₂² = re z ^ 2 + im z ^ 2` (through `toReal`), replacing `rnorm_sq_eq_def` |

Rounding: `Tensor.Lemmas.rnormSq_error_le` (`|toReal ‖x‖₂² - ‖toRn x‖ ^ 2| ≤ γ_N ‖toRn x‖ ^ 2 +
loopUnderflow u η N`) and `rnormSq_error_le_complex` (`≤ √2 γ_{N+1} ‖toCn x‖ ^ 2 + cdotAbsErr R N`), next to
`rnorm_error_le`, which now goes through them.

## What breaks downstream

| Before | After | What to do |
|---|---|---|
| `instance : RNorm T R := ⟨f⟩`, `where rnorm := f` | needs `rnormSq` too; the anonymous constructor is `⟨rnormSq, rnorm⟩` | Give both, e.g. `⟨fun u => ‖u.coeffs‖₂², fun u => ‖u.coeffs‖₂⟩` (SciLeanFEM `Space/Basic.lean`). |
| hand-written `LawfulRNorm`, `LawfulRNormInner`, `LawfulNormedAddGroupOps`, `LawfulRCOps` instances | the new fields above | Prove `rnorm_sq` / `rnormSq_eq_re_inner` / `rnormSq_eq_def`. |
| `LawfulRCOps.rnorm_sq_eq_def z : toReal (rnorm z) ^ 2 = re*re + im*im` | `(LawfulNormedAddGroupOps.rnorm_sq z).trans (LawfulRCOps.rnormSq_eq_def z)` | |
| `rnorm_prod_def : rnorm x = sqrt (rnorm x.1 * rnorm x.1 + rnorm x.2 * rnorm x.2)` | `rnorm_prod_def : ‖x‖₂ = ROps.sqrt ‖x‖₂²`, `rnormSq_prod_def : ‖x‖₂² = ‖x.1‖₂² + ‖x.2‖₂²` | Rewrite with both; at the floats the product norm now squares inside the components (one rounding less per component). |
| `toReal_rnorm_prod` with any components | needs `[LawfulNormedAddGroupOps A] [LawfulNormedAddGroupOps B]`; `toReal_rnormSq_prod` has no law hypothesis | |
| `instLawfulRNormInnerProd` with `[NormedAddCommGroup X] [NormedSpace 𝕜 X] [AdjointSpace 𝕜 X]` binders | only `[Inner 𝕜 X] [RNorm X ℝ] [LawfulRNormInner 𝕜 X]` | Only explicit `@` uses change. |
| `RNorm (ι → E) ℝ`: the sup norm of the Mathlib bridge | the L2 `instRNormPi`, also as `NormedAddGroupOps ℝ (ι → E)` | Code that stops or scales on `rnorm` of a function-valued state changes values. |
| local `‖x‖₂` for `norm₂ 𝕜 x` in `Mathlib/AdjointSpace/Basic.lean` | removed; write `norm₂ 𝕜 x`, or `‖x‖₂` with `LawfulRNormInner 𝕜` | |
| (missing) `LawfulRNorm ℝ`, `LawfulRNorm ℂ` | `instLawfulRNormReal`, `instLawfulRNormComplex` (`Scalar/Real.lean`) | Products and pi types with a scalar component are now lawful. |

## Known downstream sites (December 2026)

| Package, file | Break | Fix |
|---|---|---|
| NumLeanOpenCL `NumLeanOpenCL/Data/Scalar/Float32Algebra.lean:145`, `Float64Algebra.lean:145` | `instance : RNorm CLFloat32 CLFloat32 where rnorm := abs` has no `rnormSq` | add `rnormSq x := x * x` |
| NumLeanOpenCL `NumLeanOpenCL/Data/Scalar/Complex32Algebra.lean:135`, `Complex64Algebra.lean:135` | `RNorm CLComplex32 CLFloat32` with only `rnorm := abs` | add `rnormSq z := z.re * z.re + z.im * z.im` |
| SciLeanFEM `SciLeanFEM/Space/Basic.lean:228` | `⟨fun u => RNorm.rnorm u.coeffs⟩` | `⟨fun u => ‖u.coeffs‖₂², fun u => ‖u.coeffs‖₂⟩` |
| SciLeanSlopManual `SciLeanSlopManual/Differentiation/Structures.lean:458` (an elaborated `lean` block) | `RNorm (Particle X R) R` with only `rnorm p := sqrt (a * a + b * b + mass * mass)` | `rnormSq p := ‖p.pos‖₂² + ‖p.vel‖₂² + p.mass * p.mass` and `rnorm p := ROps.sqrt (‖p.pos‖₂² + ‖p.vel‖₂² + p.mass * p.mass)`, the shape of the product instance |
| SciLean tests `ValuesGeneral.lean:182`, `FiniteDifferences.lean:1179,1184`, `Generalization/Probe.lean:638,741,781` | `rnorm_prod_def` changed its statement | `rnorm_prod_def`, `rnormSq_prod_def`, or `toReal_rnorm_prod` with lawful components |
| NumLeanAD `NumLeanAD/Mathlib/AdjointSpace/Basic.lean:43`, `Rules/NumLean/MProd.lean:150` | global `‖x‖₂` for its `Norm₂`: ambiguous with NumLean's | remove `Norm₂` and its notation, use `RNorm E ℝ` |

Code that writes `‖x‖₂ * ‖x‖₂` (e.g. SciLean `SciLeanTests/OptimizationGeneral.lean:100`,
`FiniteDifferences.lean:1186`) is not simplified to `‖x‖₂²`: write `‖x‖₂ ^ 2` (simp rewrites it to `‖x‖₂²`
under `LawfulRNorm` or `LawfulNormedAddGroupOps`) or `‖x‖₂²` directly.
