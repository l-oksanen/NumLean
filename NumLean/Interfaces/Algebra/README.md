# Algebra Interfaces

NumLean splits algebraic interfaces into three layers:

1. `*Ops`: computational operations used by programs.
2. `LawfulData*Ops`: extra data needed to state lawfulness, usually noncomputable.
3. `Lawful*Ops`: propositions proving that the operations satisfy the expected laws.

The goal is to let users write executable, polymorphic code against small operation classes, then
prove properties only when those operations are known to be lawful.

For example, a program can be written with assumptions like:

```lean
{R : Type} [ROps R]
```

Theorems about that program can add the lawful assumptions:

```lean
{R : Type} [ROps R] [LawfulDataROps R] [LawfulROps R]
```

This keeps computational code independent from proof-only structure while still allowing theorem
statements to recover the usual mathematical meaning.

## Why Three Layers?

### `*Ops`

The `*Ops` classes contain the operations that programs actually call: addition, multiplication,
norms, scalar multiplication, real functions, complex functions, and so on.

These classes should be usable for concrete computational types such as machine floats, custom array
types, or other efficient representations. They should not require proofs or noncomputable structure
just to run a program.

### `LawfulData*Ops`

Some laws need extra data before they can even be stated. This data is often noncomputable or
mathematical rather than operational. Examples include:

- an equivalence with `ℝ` used to interpret a computational real type;
- functions into `ℝ` used to state real and complex semantics;
- decidable equality or other auxiliary structure needed by a mathlib class.

This layer is intentionally narrow. It should contain data needed to state the laws, not a whole
mathlib structure when smaller data is enough. In particular no mathlib data class is a parent of a
`LawfulData*` class: a parent would be a global instance tried on every search for that class, and
it would be independent data tied to the operations only by a law. For norms the data layer
(`LawfulDataRNorm`) holds only `requiv : R ≃ ℝ`; the norm laws (`rnorm_add_le`, `rnorm_neg`,
`rnorm_mul`, completeness, …) are stated in the `Lawful*Ops` classes on `requiv (rnorm x)`, and
mathlib's `Norm`, `MetricSpace` and `NormedAddCommGroup`/`NormedField`/… are built from it inside
`NumLean.Bridge` with `‖x‖ := requiv (rnorm x)` and `dist x y := requiv (rnorm (x - y))` (the
convention of mathlib's `ℝ`, so the bridges reproduce `ℝ`'s instances definitionally). The norm and
metric are only reachable as projections of the bridged structures; there is no separate `Norm` or
`MetricSpace` bridge.

### `Lawful*Ops`

The `Lawful*Ops` classes are proof-only propositions. They say that the operations from `*Ops`,
interpreted through the data from `LawfulData*Ops`, satisfy the expected algebraic and analytic laws.

This includes laws such as associativity, distributivity, compatibility of norms, real/complex
semantics, and compatibility with scalar actions.

## Mathlib Bridges

For the main algebraic concepts, NumLean provides bridges between the NumLean interface and the
corresponding mathlib class:

```lean
Ops + LawfulDataOps + LawfulOps  <->  mathlib concept
```

For example, lawful NumLean structures can be turned into mathlib structures such as rings, fields,
normed fields, normed algebras, and `RCLike`-style structures. Conversely, existing mathlib
structures can be used to populate the corresponding NumLean operations and laws.

These bridges are important because they give confidence that the operations in `*Ops` mean what the
user expects. If a type has operations, lawful data, and lawful proofs, then those operations can be
viewed as an instance of the corresponding standard mathlib concept. In the other direction, standard
mathlib models, especially `ℝ` and `ℂ`, induce NumLean operations with the expected behavior.

This does not prove that every computational approximation is exact mathematics. It does provide a
clear contract: programs are written against operations, and theorems are proved only under lawful
assumptions that connect those operations to standard mathematical structures.

The two directions are registered differently:

- **Mathlib → Ops is global.** `instRingOpsOfCommRing`, `instNormedGroupOpsOfNormedCommGroup`,
  `instRCOpsOfRCLike`, … (priority 50) are ordinary instances, so any mathlib type can be used
  where NumLean operations are expected.
- **Ops → Mathlib is scoped.** `instAddCommGroupOfOps`, `instCommRingOfOps`, `instFieldOfOps`,
  `instNormedFieldOfOps`, `instNormedAlgebraOfOps`, `instModuleOfOps`, `instStarRingOfRCOps`, … are
  `scoped instance`s in the namespace `NumLean.Bridge`. Activate them with
  `open scoped NumLean.Bridge` (or `open scoped NumLean.Bridge in` on a single declaration), or use
  them as terms by full name, e.g. `NumLean.Bridge.instAddCommGroupOfOps`.

The Ops → Mathlib bridges are scoped because, as global instances, they form cycles with the
Mathlib → Ops bridges (`Field X → FieldOps X → NormedFieldOps → RCOps → RCLike X → … → Field X`).
Every *failing* search for a mathlib class on a mathlib type (`Field X` for a ring `X`, `One ↥s`
for a submodule `s`, …) then explores the NumLean hierarchy, often until a heartbeat timeout, and
downstream files cannot fix this with `attribute [-instance]`. The bridges exist to show that the
`*Ops`/`LawfulData*Ops`/`Lawful*Ops` split is faithful to mathlib (see the `example … = inst := rfl`
round trips next to each bridge), not for global instance search. Generic code that needs mathlib
structure should take mathlib hypotheses directly, as `Data/Tensor/Algebra/Lawful.lean` does with
`[CommRing K]`; concrete NumLean types build their mathlib instances by applying a bridge as a term
(`instAddCommGroup := Bridge.instAddCommGroupOfOps`). `Tests/InstanceSearchBoundary.lean` checks
that such failing searches stay fast.

## Programming And Proving

The intended workflow is:

1. Write programs polymorphic in the base type using `*Ops`.
2. Instantiate those operations for concrete computational backends.
3. Prove properties of the programs under `LawfulData*Ops` and `Lawful*Ops` assumptions.
4. Use the mathlib bridges (`open scoped NumLean.Bridge`) when standard mathematical theorems are
   needed.

This lets the same program be used with multiple numeric representations while keeping the proof
story explicit. A theorem does not silently assume that arbitrary operations are mathematically valid;
it asks for the corresponding lawful structure.

For real-like models, this pattern is expressed by classes such as `ROps`, `LawfulDataROps`, and
`LawfulROps`, and by higher-level bundles such as `RealModelOps` and `LawfulRealModelOps`. Users can
write programs against `RealModelOps`, then prove their properties assuming the corresponding lawful
real model.

At minimum, the standard real numbers provide the reference model. This anchors the hierarchy: there
is at least one model where the operations behave exactly as expected, and other implementations can
state and prove the same contract when appropriate.

## Testing For Zero In Generic Code

Every `RCOps R K` carries `machinePrec : R`, the machine precision of the real scalar of `K`
(`Float`: `2⁻⁵²`, `Float32`: `2⁻²³`, complex scalars inherit it from their real part; at `ℝ`
and every `RCLike`-derived instance it is `0`). Its law is `0 ≤ requiv machinePrec`.

To decide whether a quantity is zero in code generic in the scalar, compare with
`machinePrec * scale`, where `scale` is the natural magnitude of the quantity (for example the
norm of the inputs it was computed from). Never test `x == 0`, and never use a bare
`|x| ≤ machinePrec`, which is wrong whenever the data are not of size one. At `ℝ` the threshold is
`0`, so the specifications stay exact.
