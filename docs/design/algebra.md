# Algebra Interfaces

NumLean splits algebraic interfaces into three parts, so that programs stay executable and theorems say
what they assume. How the families fit together (`XOps`, `LawfulXOps`, `LawfulRoundingXOps`, the binder
pattern for a program, an exact theorem and a bound) is in [`overview.md`](overview.md); this page gives
the reasons for the split and explains the Mathlib bridges.

1. `*Ops`: computational operations used by programs.
2. `ToReal R`: the one noncomputable map `toReal : R → ℝ` from a real scalar to the real number it
   represents, needed to state the laws.
3. `Lawful*Ops`: propositions (`Prop` only) saying that the operations satisfy the expected laws.

A program is written against operations, `{R : Type} [ROps R]`. A theorem about it adds the lawful
assumptions, `{R : Type} [ROps R] [ToReal R] [LawfulROps R]`. Computational code stays independent of
proof-only structure, and the statements still recover the usual mathematical meaning. The workflow is:
write the program polymorphic in the base type, instantiate the operations for concrete backends, prove its
properties under `ToReal` and `Lawful*Ops`, and use the Mathlib bridges when standard theorems are needed.
For real-like models the bundles are `RealModelOps` and `LawfulRealModelOps`; `ℝ` is the reference model, so
there is at least one model where the operations behave exactly as expected.

## Why `*Ops`, `ToReal` and `Lawful*Ops` are separate

### `*Ops`

The `*Ops` classes contain the operations that programs call: addition, multiplication, norms, scalar
multiplication, real and complex functions. They must be usable for machine floats, custom array types and
other efficient representations, so they require no proofs and no noncomputable structure to run a program.

### `ToReal`

Laws need to talk about the real number a value stands for. All of it is determined by one map on the real
scalar, `class ToReal (R : Type u) where toReal : R → ℝ` (`Scalar/ToReal.lean`); for `ℝ` it is the
identity. The map is noncomputable data, so it is not a field of `ROps`. Law classes take `[ToReal R]` as a
*parameter*, never as a parent (Mathlib's mixin pattern), for three reasons: it is noncomputable, so it must
stay out of the operations; the exact laws and the rounding laws share the same map; and a single
`ToReal ℝ` path gives no diamond at `ℝ`.

The exact model is "`toReal` is a bijective field and order homomorphism": `LawfulROps.toReal_bijective`
together with `toReal_zero`, `toReal_add` and `toReal_mul` (`toReal_one` and the order laws are derived; for
`LawfulRCOps` the order is `le_iff_re_im`). `LawfulROps.requiv R : R ≃ ℝ` is `toFun := toReal`,
`invFun := ToReal.ofReal`; `ToReal.ofReal` is a field of `ToReal`, built by `Function.invFun` for the float
types and the identity at `ℝ`. For complex scalars `RCOps.toComplex z` is built from `toReal (RCOps.re z)`
and `toReal (RCOps.im z)`.

No Mathlib data class is a parent of anything here: a parent would be a global instance tried on every
search for that class. The norm laws (`rnorm_add_le`, `rnorm_neg`, `rnorm_mul`, completeness, …) are stated
in the `Lawful*Ops` classes on `toReal ‖x‖₂` (`‖x‖₂` is `RNorm.rnorm x`, `‖x‖₂²` the squared norm
`RNorm.rnormSq x`, with the law `toReal ‖x‖₂ ^ 2 = toReal ‖x‖₂²`), and Mathlib's `Norm`, `MetricSpace` and
`NormedAddCommGroup`/`NormedField`/… are built from it inside `NumLean.Bridge` with
`‖x‖ := toReal ‖x‖₂` and `dist x y := toReal ‖x - y‖₂` (the convention of Mathlib's `ℝ`, so the
bridges reproduce `ℝ`'s instances definitionally). The norm and the metric are reachable only as projections
of the bridged structures; there is no separate `Norm` or `MetricSpace` bridge. The one `RCLike` builder is
`rclikeOfRCOps K` over a lawful real scalar `R` (`K := R` for real scalars); `rclikeOfRCOps ℝ` is Mathlib's
`RCLike ℝ` by `with_reducible_and_instances rfl`.

On products and on functions `ι → E` over a finite `ι` the norm is L2, not Mathlib's max or sup norm:
`‖(x, y)‖₂² = ‖x‖₂² + ‖y‖₂²` (`instRNormProd`, `Algebra/Prod.lean`) and `‖f‖₂² = ∑ i, ‖f i‖₂²`
(`instRNormPi`, `Algebra/Pi.lean`, for an `R` with `AddCommMonoid R`, today `ℝ`), with `‖·‖₂` the square root
of `‖·‖₂²`. Their default-priority `NormedAddGroupOps` instances hide the max/sup-norm ones that the
priority-50 Mathlib bridges would give, so `toReal ‖x‖₂ = ‖x‖` holds on scalars and tensors but not on
products and functions, where `‖x‖₂ = norm₂ 𝕜 x` (`LawfulRNormInner`).

### `Lawful*Ops`

The `Lawful*Ops` classes are proof-only propositions. They say that the operations of `*Ops`, interpreted
through `toReal`, satisfy the expected algebraic and analytic laws: associativity, distributivity,
compatibility of norms, real and complex semantics, compatibility with scalar actions. Floats violate
most of them, which is why the laws live in separate classes (see the naming convention in
[`overview.md`](overview.md)).

## Mathlib bridges

For the main algebraic concepts NumLean has bridges between its interface and the Mathlib class:
`Ops + ToReal + LawfulOps ↔ Mathlib concept`. A lawful NumLean structure becomes a Mathlib ring, field,
normed field, normed algebra or `RCLike`-style structure; a Mathlib structure, especially `ℝ` and `ℂ`,
populates the NumLean operations and laws. The bridges are the evidence that the `*Ops`/`ToReal`/`Lawful*Ops`
split means what a user expects. They do not make a computational approximation exact mathematics: the
contract is that programs are written against operations, and theorems are proved only under lawful
assumptions that connect those operations to standard structures.

The two directions are registered differently:

- **Mathlib → Ops is global.** `instRingOpsOfCommRing`, `instNormedAddGroupOpsOfNormedAddCommGroup`,
  `instRCOpsOfRCLike`, … (priority 50) are ordinary instances, so any Mathlib type can be used where NumLean
  operations are expected.
- **Ops → Mathlib is scoped.** `instAddCommGroupOfOps`, `instCommRingOfOps`, `instFieldOfOps`,
  `instNormedFieldOfOps`, `instNormedAlgebraOfOps`, `instModuleOfOps`, `instStarRingOfRCOps`, … are
  `scoped instance`s in the namespace `NumLean.Bridge`. Activate them with `open scoped NumLean.Bridge` (or
  `open scoped NumLean.Bridge in` on one declaration), or use them as terms by full name, for example
  `NumLean.Bridge.instAddCommGroupOfOps`.

The Ops → Mathlib bridges are scoped because, as global instances, they form cycles with the
Mathlib → Ops bridges (`Field X → FieldOps X → RCOps → RCLike X → … → Field X`). Every *failing* search for a
Mathlib class on a Mathlib type (`Field X` for a ring `X`, `One ↥s` for a submodule `s`, …) would then explore
the NumLean hierarchy, often until a heartbeat timeout, and downstream files cannot fix this with
`attribute [-instance]`. `Tests/Algebra/InstanceSearchBoundary.lean` checks that such failing searches stay
fast.

How to use them:

- **Generic code takes Mathlib hypotheses directly** when it needs Mathlib structure, as
  `Tensor/Algebra/Module.lean` does with `[CommRing K]`.
- **Concrete NumLean types apply a bridge as a term**: `instAddCommGroup := Bridge.instAddCommGroupOfOps`.
- **Round trips are `example … = inst := rfl`** next to each bridge: they show that the split is faithful to
  Mathlib, and they are not meant for global instance search.
- **Norm and metric come only as projections** of the bridged structures, with `‖x‖ := toReal ‖x‖₂`.
