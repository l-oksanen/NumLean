# Algebra Interfaces

NumLean splits algebraic interfaces into three parts:

1. `*Ops`: computational operations used by programs.
2. `ToReal R`: the one noncomputable map `toReal : R → ℝ` from a real scalar to the real number
   it represents, needed to state the laws.
3. `Lawful*Ops`: propositions (`Prop` only) proving that the operations satisfy the expected laws.

The goal is to let users write executable, polymorphic code against small operation classes, then
prove properties only when those operations are known to be lawful.

For example, a program can be written with assumptions like:

```lean
{R : Type} [ROps R]
```

Theorems about that program can add the lawful assumptions:

```lean
{R : Type} [ROps R] [ToReal R] [LawfulROps R]
```

This keeps computational code independent from proof-only structure while still allowing theorem
statements to recover the usual mathematical meaning.

## Why Three Parts?

### `*Ops`

The `*Ops` classes contain the operations that programs actually call: addition, multiplication,
norms, scalar multiplication, real functions, complex functions, and so on.

These classes should be usable for concrete computational types such as machine floats, custom array
types, or other efficient representations. They should not require proofs or noncomputable structure
just to run a program.

### `ToReal`

Laws need to talk about the real number a value stands for. All of it is determined by one map on
the real scalar, `class ToReal (R : Type u) where toReal : R → ℝ` (`Interfaces/ToReal.lean`);
for `ℝ` it is `fun x => x`. The map is noncomputable data, so it is not a field of `ROps`. Law
classes take `[ToReal R]` as a *parameter*, never as a parent (Mathlib's mixin pattern), for three
reasons: it is noncomputable, so it must stay out of the operations; the exact laws here and the
rounding laws of Phase 3 share the same map; and a single `ToReal ℝ` path gives no diamond at
`ℝ`.

The exact model is "`toReal` is a bijective field/order homomorphism": `LawfulROps.toReal_bijective`
together with `toReal_zero/add/mul` (`toReal_one` and the order laws are derived; for `LawfulRCOps`
the order is `le_iff_re_im`). `LawfulROps.requiv R : R ≃ ℝ` is a definition (`toFun := toReal`,
`invFun := ToReal.ofReal`), and `ToReal.ofReal` is its inverse (`ToReal.ofReal` is a field of
`ToReal`; `Function.invFun` builds it for the float types, and at `ℝ` it is the identity). For
complex scalars `RCOps.toComplex z` is built from `toReal (RCOps.re z)` and `toReal (RCOps.im z)`.
No mathlib data class is a parent of anything here: a parent would be a global instance tried on
every search for that class. The norm laws (`rnorm_add_le`, `rnorm_neg`, `rnorm_mul`, completeness,
…) are stated in the `Lawful*Ops` classes on `toReal (rnorm x)`, and mathlib's `Norm`,
`MetricSpace` and `NormedAddCommGroup`/`NormedField`/… are built from it inside `NumLean.Bridge`
with `‖x‖ := toReal (rnorm x)` and `dist x y := toReal (rnorm (x - y))` (the convention of
mathlib's `ℝ`, so the bridges reproduce `ℝ`'s instances definitionally). The norm and metric are
only reachable as projections of the bridged structures; there is no separate `Norm` or
`MetricSpace` bridge.

The one `RCLike` builder, `rclikeOfRCOps K` over a lawful real scalar `R` (`K := R` for real
scalars), gives `rclikeOfRCOps ℝ` = Mathlib's `RCLike ℝ` (`ToReal.ofReal` on `ℝ` is the
identity, so this holds by `with_reducible_and_instances rfl`).

### `Lawful*Ops`

The `Lawful*Ops` classes are proof-only propositions. They say that the operations from `*Ops`,
interpreted through `toReal`, satisfy the expected algebraic and analytic laws.

This includes laws such as associativity, distributivity, compatibility of norms, real/complex
semantics, and compatibility with scalar actions.

## Mathlib Bridges

For the main algebraic concepts, NumLean provides bridges between the NumLean interface and the
corresponding mathlib class:

```lean
Ops + ToReal + LawfulOps  <->  mathlib concept
```

For example, lawful NumLean structures can be turned into mathlib structures such as rings, fields,
normed fields, normed algebras, and `RCLike`-style structures. Conversely, existing mathlib
structures can be used to populate the corresponding NumLean operations and laws.

These bridges are important because they give confidence that the operations in `*Ops` mean what the
user expects. If a type has operations, `ToReal`, and lawful proofs, then those operations can be
viewed as an instance of the corresponding standard mathlib concept. In the other direction,
standard mathlib models, especially `ℝ` and `ℂ`, induce NumLean operations with the expected
behavior.

This does not prove that every computational approximation is exact mathematics. It does provide a
clear contract: programs are written against operations, and theorems are proved only under lawful
assumptions that connect those operations to standard mathematical structures.

The two directions are registered differently:

- **Mathlib → Ops is global.** `instRingOpsOfCommRing`,
  `instNormedAddGroupOpsOfNormedAddCommGroup`, `instRCOpsOfRCLike`, … (priority 50) are ordinary
  instances, so any mathlib type can be used where NumLean operations are expected.
- **Ops → Mathlib is scoped.** `instAddCommGroupOfOps`, `instCommRingOfOps`, `instFieldOfOps`,
  `instNormedFieldOfOps`, `instNormedAlgebraOfOps`, `instModuleOfOps`, `instStarRingOfRCOps`, …
  are `scoped instance`s in the namespace `NumLean.Bridge`. Activate them with
  `open scoped NumLean.Bridge` (or `open scoped NumLean.Bridge in` on a single declaration), or use
  them as terms by full name, e.g. `NumLean.Bridge.instAddCommGroupOfOps`.

The Ops → Mathlib bridges are scoped because, as global instances, they form cycles with the
Mathlib → Ops bridges (`Field X → FieldOps X → RCOps → RCLike X → … → Field X`).
Every *failing* search for a mathlib class on a mathlib type (`Field X` for a ring `X`, `One ↥s`
for a submodule `s`, …) then explores the NumLean hierarchy, often until a heartbeat timeout, and
downstream files cannot fix this with `attribute [-instance]`. The bridges exist to show that the
`*Ops`/`ToReal`/`Lawful*Ops` split is faithful to mathlib (see the `example … = inst := rfl`
round trips next to each bridge), not for global instance search. Generic code that needs mathlib
structure should take mathlib hypotheses directly, as `Data/Tensor/Algebra/Lawful.lean` does with
`[CommRing K]`; concrete NumLean types build their mathlib instances by applying a bridge as a term
(`instAddCommGroup := Bridge.instAddCommGroupOfOps`). `Tests/InstanceSearchBoundary.lean` checks
that such failing searches stay fast.

## Programming And Proving

The intended workflow is:

1. Write programs polymorphic in the base type using `*Ops`.
2. Instantiate those operations for concrete computational backends.
3. Prove properties of the programs under `ToReal` and `Lawful*Ops` assumptions.
4. Use the mathlib bridges (`open scoped NumLean.Bridge`) when standard mathematical theorems are
   needed.

This lets the same program be used with multiple numeric representations while keeping the proof
story explicit. A theorem does not silently assume that arbitrary operations are mathematically
valid; it asks for the corresponding lawful structure.

For real-like models, this pattern is expressed by classes such as `ROps`, `ToReal`, and
`LawfulROps`, and by higher-level bundles such as `RealModelOps` and `LawfulRealModelOps`. Users can
write programs against `RealModelOps`, then prove their properties assuming the corresponding lawful
real model.

At minimum, the standard real numbers provide the reference model. This anchors the hierarchy: there
is at least one model where the operations behave exactly as expected, and other implementations can
state and prove the same contract when appropriate.

## Testing For Zero In Generic Code

Every `ROps R` carries `machinePrec : R`, the machine precision of the real scalar (`Float64`:
`2⁻⁵²`, `Float32`: `2⁻²³`; at `ℝ` it is `0`). A complex scalar `K` over `R` has no field
of its own: use `ROps.machinePrec (R := R)`, so the two cannot drift. Its laws are
`LawfulROps.toReal_machinePrec` (`0` at exact models) and `LawfulRoundingROps.unitRoundoff_nonneg`
(rounding models).

To decide whether a quantity is zero in code generic in the scalar, compare with
`machinePrec * scale`, where `scale` is the natural magnitude of the quantity (for example the norm
of the inputs it was computed from). Never test `x == 0`, and never use a bare
`|x| ≤ machinePrec`, which is wrong whenever the data are not of size one. At `ℝ` the threshold
is `0`, so the specifications stay exact.

## Rounding family, `floorInt`, `cellIndex`, `minSubnormal`

Next to `machinePrec`, `ROps` carries `minSubnormal : R` (the smallest positive subnormal, `0` at
`ℝ`, which has none). `floor`, `ceil` and `round` are `R → R`, as in C and NumPy: exact on
finite values (`toReal (floor x) = ⌊toReal x⌋`, signed zeros kept on floats), NaN and `±∞`
pass through, `round` takes halves away from zero (`realRound`; Mathlib's `round` takes them up).
Code off the hot path that needs an integer uses `floorInt : R → Int` (exact, `0` on NaN and
`±∞`; `floorInt (ceil x)` is `⌈x⌉`). Interpolation uses `cellIndex x n : Fin (n + 1)`, the
clamped `⌊x⌋` in `[0, n]` (NaN and `-∞` give `0`, `+∞` gives `n`). The exact laws are
`LawfulROps.toReal_floor`, `toReal_ceil`, `toReal_round`, `floorInt_eq`, `cellIndex_eq`,
`toReal_minSubnormal`. The rounding *error* laws (`unitRoundoff`, `underflowBound`, `x - floor x`,
`ElementaryFnAccuracy`, complex multiplication) live in `NumLean/Interfaces/Rounding/`.

## Vector spaces

### What generic vector-space code takes

Code that is generic in a vector space `X` takes small mixins, one per operation it uses, and no
bundle. An ODE solver needs only the real action, so complex states work too:

```lean
{R Rs} [RealModelOps R Rs] {X} [AddGroupOps X] [SMul R X] [Axpy R X] [RNorm X R]
```

A Krylov method works over a real or a complex scalar, and which one is a semantic choice: on
`Complex64^[n]` an operator may be only real-linear. So a real solver and a complex solver are
separate declarations, and each infers its scalar from `X`:

```lean
-- real solver (`gmres`)
{X : Type} {R : Type} [RealScalarOf X R] [ROps R] [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X]
-- complex solver (`gmresc`)
{X : Type} {C : Type} [ComplexScalarOf X C] [AddGroupOps X] [SMul C X] [Axpy C X] [Inner C X]
```

after the scalar class come the operations of the scalar that the solver uses (`[ROps R]`,
`[Div C]`, `[SMul R X]`, …; see `gmresStep` and `gmrescStep` in `Tests/ScalarOf.lean`).
`RealScalarOf X R` and `ComplexScalarOf X C` are fieldless `Prop` markers with the scalar an
`outParam`, in `NumLean/Interfaces/Algebra/RCLike/Basic.lean` next to `ComplexOf`. The instances:

- `instRealScalarOfRCOps`: every scalar `K` with `RCOps R K` is a space over its real scalar
  (`Float64 ↦ Float64`, `Complex64 ↦ Float64`, `Complex32 ↦ Float32`, `ℝ ↦ ℝ`,
  `ℂ ↦ ℝ`, …);
- `instComplexScalarOfRCOps`: complex scalars only (those with `ComplexOf R C`: `Complex64`,
  `Complex32`, `ℂ`);
- `instRealScalarOfProd`, `instComplexScalarOfProd`: the components must agree on the scalar;
- `Tensor.instRealScalarOf`, `Tensor.instComplexScalarOf`
  (`NumLean/Data/Tensor/Algebra/ScalarOf.lean`): read from the storage scalar of the tensor, so
  nested tensors work.

A real space (`Float64^[n]`, `ℝ^[n]`, `Float64`) has no `ComplexScalarOf`, so a complex solver
does not apply to it. The consistency `ComplexScalarOf X C` + `RealScalarOf X R` ⟹ `ComplexOf R C`
holds by construction of the instance set and is tested (`scalarsAgree` in `Tests/ScalarOf.lean`),
not stated: as a lemma it would be vacuous (the classes are fieldless and `ComplexOf R C` is always
`⟨⟩`), and as an instance it would search `RealScalarOf ?X R` with `X` unknown.

#### Complex scalars stored in tensors

Code that stores complex scalars in tensors (a Hessenberg matrix `K^[k + 1, k]`, the Givens
rotations of GMRES) takes the complex model next to the real one:

```lean
{R Rs : Type} [RealModelOps R Rs] {K Ks : Type} [ComplexModelOps R K Ks]
```

after which `K^[m, n]` needs no further storage binders. `ComplexModelOps`
(`NumLean/Interfaces/ComplexModel.lean`) extends `RCOps R K`, `ArrayType Ks K`,
`HasDefaultFlatRepr K Ks`, `TensorType Ks`, `TensorRingOps Ks K` and `Axpy K K`. `RealModelOps R Rs`
is an instance argument and not a parent, so there is no diamond and `FieldOps R` has a single path;
`R`, `Rs` and `Ks` are `outParam`s, so a call site that knows `K` infers them. Instances:
`Complex64` (storage `Buffer Complex64`), `Complex32` (`Buffer Complex32`) and `ℂ` (`Array ℂ`,
`instComplexModelOpsComplex`); `LawfulComplexModelOps` mirrors `LawfulRealModelOps` (an instance at
`ℂ`).

The model also carries the storage conversions `ComplexModelOps.ofRealData`, `reData` and `imData`
(one pass over the storage, no boxing, no fill), and their tensor wrappers `Tensor.ofReal`,
`Tensor.re` and `Tensor.im` (`NumLean/Data/Tensor/Algebra/ComplexModel.lean`) with the lemmas
`Tensor.getElem_ofReal`, `getElem_re` and `getElem_im`.

There is **no real-case instance** `ComplexModelOps R R Rs`. It was measured to slow down and
reroute existing real-scalar instance search (`TensorRingOps Rs R` 121 → 164 heartbeats,
`Axpy R (R^[n])` 308 → 340, and the new parent projections are tried before `RealModelOps.toX`),
for a feature the model-per-scalar split does not need. So code generic in `K` needs a separate
`[RealModelOps R Rs]` version for a real `K`.

Tests: `Tests/ComplexModel.lean`; `Tests/ComplexModelDiamonds.lean` checks the parent projections
against the standalone instances and elaborates the generic signatures under
`synthInstance.maxHeartbeats 250`.

There is no `VectorSpaceOps` (normed-module) class. A bundle, including a `class abbrev`, is an
ordinary structure class whose parent projections are instances, and the scalar is not determined by
`AddGroupOps X`. With `[VSOps Float64 X] [VSOps Complex64 X]` in scope, `AddGroupOps X` is found
through `VSOps ?K X` from whichever hypothesis comes first, and the overlapping-instances linter
times out on the loop between the constructor and its projections. The mixins avoid this: each
hypothesis names its scalar, and the scalar-independent ones carry none.

### Conventions

1. **Mixins, one instance per (operation, scalar, type).** The operations that depend on the scalar
   are `SMul K X`, `Axpy K X` and `Inner K X`. The ones that do not are `AddGroupOps X` and
   `RNorm X R`, where `R`, the real scalar, is an `outParam`. There is no further bundled data
   class.
2. **No generic instance derives one scalar's operations from another's** (restriction of scalars,
   or a real action through `algebraMap`/`re`). At `K = R` such an instance would duplicate the
   direct one without being definitionally equal to it. Real-on-complex instances are given per
   storage type, where the storage scalar is syntactically different from the real one:
   `Axpy Float64 Complex64`, `Inner Float64 Complex64`, `Axpy Float32 Complex32`,
   `Inner Float32 Complex32`; on tensors stored in `Buffer K` they are the generic
   `Tensor.instSMulReal`, `Tensor.instAxpyReal`, `Tensor.instInnerReal`
   (`Data/Tensor/Algebra/RealAction.lean`), which need `ComplexPairOps R K` and so never apply at
   `K = R`, with the native `Complex64` versions `Tensor.instSMulRealComplex64`,
   `Tensor.instAxpyRealComplex64`, `Tensor.instInnerRealComplex64` chosen first. At `ℂ` the
   instances of Mathlib are used, never a second NumLean one: `SMul ℝ (ℂ^[n])` comes from
   `NormedSpace.complexToReal`. `Inner ℝ (ℂ^[n])` is deliberately not an instance, because
   Mathlib makes `InnerProductSpace.complexToReal` a `def` (as an instance it would be a diamond
   with `PiLp.innerProductSpace`). Activate it locally with
   `attribute [local instance] InnerProductSpace.complexToReal`; see
   `complexTensor_real_inner_eq_re` in `Tests/VectorSpaceDiamonds.lean`.
3. **Model bundles fill their fields from existing instances** and never write an operation again:
   `RealModelOps.toAxpy := inferInstance` (so `Axpy R R` holds for every `[RealModelOps R Rs]`), and
   the `smul` field of `RCOps` takes the `SMul` instance of the scalar.
4. **Mathlib is reused where it has an instance** (`Prod`'s `Add`/`Zero`/`Neg`/`SMul`, the
   restriction of scalars from `ℂ`, `Inner ℝ ℝ`). Where Mathlib has none, NumLean owns exactly
   one: `instInnerProd` (`Inner K (A × B)`), `instRNormProd` (`RNorm (A × B) R`) and `instInnerPi`
   (`Inner K (ι → E)`; Mathlib has an `Inner` only on `WithLp 2 (ι → E)`). The two `Inner`
   instances sit side by side in `NumLean/Mathlib/Analysis/InnerProductSpace/ProdPi.lean`, which
   imports only Mathlib.
5. **`RNorm` is NumLean's computational Hilbert norm, decoupled from Mathlib's `Norm`.** It is not
   derived from `Norm`: `RNorm.ofNorm` builds an `RNorm K ℝ` from a `Norm K`, but it is an opt-in
   `def`, not an instance.
6. **Laws are Props only.** The inner product contract is `NumLean.AdjointSpace 𝕜 E`, a `Prop`
   mixin over a given `[Inner 𝕜 E]`. Its fields are the laws of `InnerProductSpace.Core` for that
   `Inner` and the equivalence of `re ⟪x, x⟫` with `‖x‖²` (`inner_top_equiv_norm`).
   `AdjointSpace.toCore` repackages them as an `InnerProductSpace.Core` and
   `norm₂ 𝕜 x = √(re ⟪x, x⟫)` is the Hilbert norm (local notation `‖x‖₂` in
   sections that fix `𝕜`). The instances on `WithLp 2 E` (`toNormWithL2`, `toInnerWithL2`,
   `toInnerProductSpaceWithL2`, …) are scoped in `NumLean.AdjointSpace`. `Inner` is never a field
   and no instance produces it from `AdjointSpace`, so every type keeps a single `Inner` instance.
7. **Defeq discipline.** Round trips between two routes to the same class are checked at the
   transparency of instance unification, `with_reducible_and_instances rfl`, not plain `rfl`. The
   diamond matrix (every path to `Add`, `Zero`, `Neg`, `SMul K`, `SMul ℕ`, `SMul ℤ`, `Axpy K`,
   `Inner K`, `RNorm` on the product and tensor types) is in `Tests/VectorSpaceDiamonds.lean`.
8. **Style.** Full types are written out, class bundles are not `abbrev`s, `@[hierarchy_graph …]`
   stays on new classes, and the files use `module`/`public import`/`@[expose]` like their
   neighbours.
9. **No proofs about floating-point arithmetic; laws only at `ℝ`/`ℂ`.** Kernels or the compiler
   may fuse a multiply-add or reorder operations, so not even `axpy a x y = a * x + y` is stated for
   floats. `Float64`, `Float32`, `Complex64`, `Complex32` and their tensors get data instances and
   `#eval` checks on finite data (`Tests/RealOnComplexEval.lean`), but no `Lawful*` arithmetic
   instances, spec lemmas or `rfl` facts about their operations. Container and indexing facts (e.g.
   `LawfulSetElem` of a tensor in `Buffer Float64`) are not arithmetic and stay.

### Norm laws and in-place copy

`LawfulRNorm X` says that `rnorm` is a continuous seminorm over `ℝ`: the triangle inequality,
`rnorm (c • v) = |c| * rnorm v` and continuity. `LawfulRNormInner 𝕜 X` says
`rnorm v = norm₂ 𝕜 v`. Both are `Lawful*` classes because rounded norms (`Float64`) violate
them (convention 9).

They live in `NumLean/Interfaces/Algebra/RNorm/Lawful.lean`, which the aggregator
`NumLean/Interfaces/Algebra.lean` does not import, to avoid an import cycle through
`AdjointSpace.Basic`. Consequences: `LawfulRNorm.rnorm_zero`, `LawfulRNorm.rnorm_neg`,
`LawfulRNorm.rnorm_nonneg`.

Instances (`NumLean/Data/Tensor/Algebra/Lawful.lean`): `Tensor.instLawfulRNorm` for every tensor
over an `[RCLike K]` storage scalar (`ℝ^[I]`, `ℝ^[I, J]`, nested `Tensor (ℝ^[J]) I`,
`ℂ^[I]`; its `Module ℝ` and `IsScalarTower ℝ K` arguments are the tensor's own at `ℝ` and
Mathlib's `Module.complexToReal` at `ℂ`; `rnorm x = ‖x‖` is `rfl`), and
`Tensor.instLawfulRNormInner`, generic over the same `[RCLike K]` storage scalar. Products
(`NumLean/Data/Prod/Algebra/LawfulRNorm.lean`): `instLawfulRNormProd` and
`instLawfulRNormInnerProd`. Floats have none.

Generic code takes them as instance arguments, never as hypotheses: `[LawfulRNorm X]` for error
bounds stated in `rnorm`, `[LawfulRNormInner ℝ X]` where both norms are used. Tests:
`Tests/LawfulRNorm.lean`.

`CopyInto X` (`NumLean/Interfaces/CopyInto.lean`) has `copyInto x dst = x`: the result reuses
`dst`'s buffer when it is exclusive and never reads `dst`. `axpy 1 x (0 • dst)` is not a
replacement: a NaN in `dst` would survive (`0 * NaN = NaN`), and it costs an extra pass.

The law `copyInto_eq` is a field (`[simp]`). There is no `LawfulCopyInto`, because a copy does no
arithmetic and the law holds for floats (the naming rule: `*Ops` classes carry the laws that hold
for every instance). `CopyInto.byValue` is the plain implementation, opt-in as a `def`, not an
instance.

Instances: `instCopyIntoOfRCOps` (scalars), `instCopyIntoProd` (componentwise) and
`Tensor.instCopyInto` (`NumLean/Data/Tensor/CopyInto.lean`; every storage, one
`TensorType.copySlice` on the identity layout, which is one `memcpy` for contiguous `Buffer`
storage). Tests: `Tests/CopyInto.lean`.

### Products and `AdjointSpace`

On `A × B`, `rnorm` is the L2 norm, `rnorm (x, y) = sqrt (rnorm x ^ 2 + rnorm y ^ 2)`, over any
`ROps R` (`instRNormProd`), while Mathlib's `‖·‖` stays the max norm and is used only for the
topology. At `ℝ × ℝ`, `rnorm (3, 4) = 5` but `‖(3, 4)‖ = 4`.

So `toReal (rnorm x) = ‖x‖` holds on scalars and tensors but not on products. There
`toReal (rnorm x) = ‖x‖₂` (`LawfulRNormInner.rnorm_eq_norm₂`, at the product instance and
for tensors `Tensor.instLawfulRNormInner`).

`AdjointSpace 𝕜 (E × F)` (`instAdjointSpaceProd`) is stated for `instInnerProd` with Mathlib's
max norm, and `AdjointSpace 𝕜 (ι → E)` (`instAdjointSpacePi`) for `instInnerPi` with the sup
norm; both `Inner` instances are in `NumLean/Mathlib/Analysis/InnerProductSpace/ProdPi.lean`, the
`AdjointSpace` instances in `NumLean/Mathlib/AdjointSpace/Basic.lean`.
`AdjointSpace.inner_top_equiv_norm` is the equivalence of the Hilbert norm `‖x‖₂` with that
norm.

The inner-product algebra for a bare `AdjointSpace` is a minimal set of `protected` lemmas in
`NumLean.AdjointSpace` (`AdjointSpace.inner_add_left`, `inner_smul_left`, `inner_conj_symm`,
`ext_inner_right`, `real_inner_comm`, `isBoundedBilinearMap_inner`, `continuous_inner`,
`contDiff_inner`, `hasFDerivAt_inner`, `fderiv_inner_apply`, …). They share names with Mathlib's
root lemmas for `InnerProductSpace`, which is why they are `protected`: `open NumLean.AdjointSpace`
never makes them ambiguous on types that have both instances (e.g. `ℝ^[3]`).

The Mathlib → Ops bridges applied to `Prod.normedAddCommGroup` still give a max-norm
`NormedAddGroupOps ℝ (A × B)`, reachable as
`instNormedAddGroupOpsOfNormedAddCommGroup (E := A × B)`. It is shadowed in instance search by the
default-priority product instances, which have the L2 norm.
