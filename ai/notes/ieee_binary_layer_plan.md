# Cleanup C1: one generic IEEE-binary layer for `Float` and `Float32` (2026-10-22)

Owner decision of 2026-10-22 (Tomáš): after the rounding plan (PR #5, merged as `5c09e15`),
NumLean's cleanup runs as separate plans, one PR each: C1 (this note) → G2 (gaps for FMM and
LeanAMR) → C2 (exactness toolkit: FMA model, Sterbenz, TwoSum/TwoProduct, …) → G1 → C3 → C4.
C1 is the base of C2: every exactness lemma of C2 is stated once on this layer, not per type.

This note is the brief for every step; read it fully before touching code, together with
`NumLean/Interfaces/README.md` and the design rules of `ai/notes/rounding_plan.md` (rule 1:
which Float facts are allowed; still in force). Never `lake update`, never `lake clean`, never
build Mathlib (it is cached).

## Why

`NumLean/Data/Scalars/Float64/Rounding.lean` (749 lines) and `Float32/Rounding.lean` (713 lines)
are the same file twice: after normalising type names and format constants only 92 lines
differ. Every fact in them is a fact about Lean core's format-generic model
`Float.Model.UnpackedFloat` (`unpack`, `pack`, `add spec`, `round spec`, …) at
`.binary64` resp. `.binary32`, reached through `rfl` unfoldings of `x.toModel.unpack`. The
per-type part is small: how a value is unpacked, the format, a few constants (`machinePrec`,
`minSubnormal`, `π`, `two63`), and the literal tables. C2 will add many more such lemmas; written
per type they would double again.

Sweep findings closed by this plan (`PersonalManager/workflows/drafts/pr5-sweep/findings.md`, not
in this repository): **D1** (Float64 vs Float32 `Rounding.lean`, `Floor.lean`), **A7** (order
logic `max/min_exact`, `isFinite_max/min` re-proved per float), **E2** (generic IEEE model code in
the `Float64` files), **C6** (`toReal_of_unpack_pack`: one 4-line template copied 9 times in
`Float64/Rounding.lean` around lines 138–216).

## Design rules (fixed)

1. **One layer, laws proved once.** A class for "a type whose values are IEEE binary floats of a
   fixed format through core's model" (working name `IEEEBinary F`, file
   `NumLean/Data/Scalars/IEEE/Binary.lean`): the format (`Float.Model.Format`), the unpacking
   `F → UnpackedFloat`, and the definitional facts that today are `rfl` theorems
   (`unpack_add`, `unpack_sub`, `unpack_mul`, `unpack_div`, `unpack_sqrt`, `unpack_neg`,
   `unpack_abs`, the comparison, `isFinite`/`isNaN`, the constants), stated as fields. The
   `Float` and `Float32` instances prove every field by `rfl` (or one `decide`/`norm_num` for a
   constant). Everything else (the standard model, exact operations, max/min, the rounding
   family, `cellIndex`) is proved once in the `IEEEBinary` namespace from those fields.
2. **The scalar instances are assembled from the layer.** `ToReal F`,
   `LawfulRoundingROps F` (via a constructor such as `LawfulRoundingROps.ofIEEEBinary`) come
   from the layer; the `Float`/`Float32` files keep only what genuinely differs (instance fields,
   literal tables, `π`). Target: about 80 lines of `Rounding.lean` per type. `Complex64`/`Complex32`
   and the `TensorRounding` files already go through the law classes; they change only where they
   call per-type lemmas (`Float.isFinite_sub`, …), which become the law-class accessors or the
   `IEEEBinary` lemmas.
3. **No shims, no aliases.** The per-type theorems (`NumLean.Float.add_error_le`,
   `NumLean.Float32.max_exact`, …) are deleted, not kept as wrappers; callers use the law
   classes (`LawfulRoundingROps`, the intended API) or the generic `IEEEBinary.*` lemma.
   Downstream projects are pinned to an older NumLean and adapt at their next bump: record every
   removed public name and its replacement in the plan note (Phase 2), the downstream bump notes
   read it.
4. **Rule 1 of the rounding plan still holds**: only facts true for every IEEE-conforming
   evaluation. The layer adds no algebraic identities and no `Lawful*` arithmetic instances.
5. **Generic code lives in the generic files** (E2): `UnpackedFloat.floorInt/ceilInt/roundInt`,
   `floorToIntegral/ceilToIntegral/roundToIntegral` move from `Float64/Floor.lean` to
   `IEEE/Floor.lean` (so `Float32` no longer imports `Float64.Floor`);
   `fitsExponentRange_zero_binary32/64` become one lemma over the format; the `toNat_toUInt64_eq_floor`
   argument behind `cellIndex` is stated once. Scattered `Sign.*`/`Format.*` lemmas of
   `IEEE/Ops.lean`, `Pack.lean`, `Round.lean` go to `IEEE/Basic.lean` when a step touches them.
6. **Run time unchanged.** `exactFloor`, `cellIndex`, `two63` and every operation keep their
   compiled code; the layer is propositional. If a definition has to move, it moves verbatim
   and stays `@[inline]` as before; no new run-time work.
7. **Readable statements** (project rule): `ROps.IsFinite`, `let`-named constants,
   `unitRoundoff F`/`underflowBound F` rather than raw `2 ^ (-53 : ℤ)`; the numeric values per type
   stay as `@[simp]`-able equations (`unitRoundoff_eq_two_zpow`) for users.
8. **Mathlib-style binders**: named binders before the colon, shared binders in `variable`
   (`variable {F : Type} [IEEEBinary F] …`), one-line human statements in the public file,
   long proofs in `Internal/` where that is the existing layout of the area.

## Names (proposed; the owner reviews them after Phase 1)

- Class `IEEEBinary F` in namespace `NumLean`, file `NumLean/Data/Scalars/IEEE/Binary.lean`;
  generic lemmas `NumLean.IEEEBinary.add_error_le`, `…max_exact`, … (same names as today's
  per-type lemmas, so the move is readable in the diff).
- Constructor `LawfulRoundingROps.ofIEEEBinary` (a `def` used by the two instances), unless the
  generic instance `[IEEEBinary F] → LawfulRoundingROps F` turns out diamond-free and cheap for
  instance search; the planner checks and records which, the gate reviews it.
  **Chosen in Phase 1 (pending the owner's review):** both names as proposed; the constructor was chosen (see "Phase 1
  record"). `IEEEBinary.format` takes `F` explicitly (`format F`).

## Phase 1: The layer, and `Float` through it [done]

Workflow-step-build: changed

- Add `IEEEBinary` (rule 1) and its `Float` instance; prove the generic theorems of the
  sections "The standard model", "Exact operations" (including A7: `max`/`min` from
  `lt_iff_toReal_lt` plus the NaN guard, once), "The constants", and "The rounding family" of
  today's `Float64/Rounding.lean` in the layer; fold the 9 copies of `toReal_of_unpack_pack` into
  one lemma (C6).
- Rebuild `LawfulRoundingROps Float` and `ToReal Float` from the layer (rule 2); delete the
  per-type copies in `Float64/Rounding.lean` (rule 3); keep the literal and `π` section per type
  if it depends on `Float.exactlyRepresentablePowersOfTen` (else generic too).
- `Float32/Rounding.lean` is **not** touched in this phase (except imports, if a moved name
  forces it): it is the comparison point for the review.
- Adapt the callers in `Complex64/Rounding.lean`, `Float64/TensorRounding.lean`, tests.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; `IEEEBinary` and
its `Float` instance exist; `LawfulRoundingROps Float` is built from the layer; the generic
lemmas carry the content of the four sections; `Float64/Rounding.lean` keeps only per-type
material; the plan note records the class fields, the instance-vs-constructor choice (with the
reason), and the line counts before/after. Stop after this phase for the owner's review.

### Phase 1 record

**Fields of `IEEEBinary F [ROps F]`** (`IEEE/Binary.lean`; all generic in `format F`, no binary64
numerals; the `Float` instance is in `Float64/Rounding.lean`). No deviation from the recommended
shapes; since `format`'s type does not mention `F`, its projection takes `F` explicitly
(`format F`).

| Field | Meaning | `Float` proof |
|---|---|---|
| `format` | the `Format` (binary64) | `.binary64` |
| `unpack` | decoding to `UnpackedFloat` | `x.toModel.unpack` |
| `exists_unpack_eq` | every value is the unpacking of some bit pattern | `⟨x.toModel.toBits.toBitVec, rfl⟩` |
| `unpack_add/sub/mul/div/sqrt` | the operation is the model operation on unpackings | `rfl` |
| `unpack_neg/abs` | negation / absolute value on unpackings | `rfl` |
| `unpack_floor/ceil/round` | rounding to integral on unpackings | `rfl` |
| `floorInt_eq` | `floorInt` is the model's | `rfl` |
| `isFinite_eq`, `isNaN_eq` | the predicates are those of `unpack` | `rfl` |
| `le_iff`, `lt_iff` | order is the model order | `decide_eq_true_iff` (core's `≤` is `decide (… ≤ …) = true`) |
| `max_def`, `min_def` | `max`/`min` with the NaN guard | `rfl` |
| `unpack_zero/one/machinePrec/minSubnormal` | unpackings of the constants | `rfl` |
| `fitsExponentRange_zero` | `0` fits the format's exponent range | `fitsExponentRange_zero_binary64` |
| `two63`, `unpack_two63` | the constant `2⁶³` and its unpacking | `Float.two63`, `rfl` |
| `cellIndex_def` | `cellIndex` unfolds to the generic body | `rfl` |

**Choices.**

- `ToReal` is the generic low-priority instance `IEEEBinary.instToReal`. One instance path, so
  the layer's statements match at `Float`. Diamond-free, because no type has both an `IEEEBinary`
  and another `ToReal` instance once the per-type ones are deleted. Cheap, because the direct `ℝ`
  instance is tried first and other types fail at `ROps`/`IEEEBinary`.
- `LawfulRoundingROps` comes from the constructor `LawfulRoundingROps.ofIEEEBinary`, not a generic
  instance: the literal and π laws are per type and would otherwise have to be non-definitional
  `IEEEBinary` fields.
- The literal and π section stays per type (`Float.ofScientific_error_le`, `isFinite_pi`,
  `pi_error_le`), because it depends on `Float.exactlyRepresentablePowersOfTen` and on the bits of
  π.

**Line counts** (`wc -l`). Before: `Float64/Rounding.lean` 749, `Float32/Rounding.lean` 713.
After: `Float64/Rounding.lean` 270, `IEEE/Binary.lean` 620, `Float32/Rounding.lean` 713
(unchanged). The `Float`-specific part is 270 lines, against the about-80-lines target of rule 2:
the per-type literal table (`pow10`, `ofNat_small`, `ofScientific_error_le`) and π account for
most of the remainder, and the rest is the instance (about 30 lines) plus the docstrings. The
layer is 620 lines, one copy for both float types, so if `Float32` ends near 270 lines too, the
total is about 1160 lines against 1462 today (an estimate, not measured).

**Status.** Phase 1 is done and gated: `lake build NumLeanAll Tests` passes with no new warnings,
no `sorry`/`axiom`/`native_decide`. The layer holds the four sections once, in `NumLean.IEEEBinary`
(constants, standard model with the single C6 lemma `toReal_of_unpack_pack`, exact operations with
`max_exact`/`min_exact` from `lt_iff_toReal_lt` and the NaN guard (A7), the rounding family with
`floorInt` and `cellIndex`), under the same names as the old per-type lemmas. `Float32` keeps its
direct `ToReal` instance and has no `IEEEBinary` instance yet, so there is no diamond; `Float` has
no `LawfulROps`. Tests: `Tests/Rounding.lean` checks the layer at `Float`; `Tests/Audit.lean`
requires `NumLean.instIEEEBinaryFloat` and `NumLean.IEEEBinary.add_error_le`.

**Removed names so far** (rule 3; the Phase 2 table starts from these). The old per-type
`NumLean.Float.*` theorems whose name changed, or that have no direct replacement, are listed
below. All other old per-type theorems (`add_error_le`, `max_exact`, `floor_exact`,
`cellIndex_exact`, `toReal_def`, `isFinite_iff`, `unpack_add/…/abs`, `unpack_zero`,
`unpack_machinePrec`, …) keep their names under `IEEEBinary`, as lemmas or class fields.

| Old | Replacement |
|---|---|
| `Float.isFinite_add/sub/mul` | `LawfulRoundingROps.isFinite_add/sub/mul` |
| `Float.toReal_one` | `LawfulRoundingROps.toReal_one` |
| `Float.isFinite_one` | `IEEEBinary.isFinite_one` |
| `Float.gammaValid_two` | `IEEEBinary.gammaValid_two` |
| `Float.unpack_exactFloor/unpack_exactCeil/unpack_exactRound` | class fields `IEEEBinary.unpack_floor/unpack_ceil/unpack_round` |
| `Float.unpack_exactFloor_eq/unpack_exactCeil_eq/unpack_exactRound_eq` | `IEEEBinary.unpack_floor_eq/unpack_ceil_eq/unpack_round_eq` |
| `Float.unpack_pack_toModel_unpack` | `IEEEBinary.unpack_pack_unpack` |
| `Float.unpack_eq` (`a.toModel.unpack = UnpackedFloat.unpack .binary64 a.toModel.toBits.toBitVec`) | none; the nearest is the class field `IEEEBinary.exists_unpack_eq` |
| direct `ToReal Float` instance | `IEEEBinary.instToReal` (low priority, noncomputable, same body) |

Kept per type in `Float64/Rounding.lean`: `Float.ofScientific_error_le`, `isFinite_pi`,
`pi_error_le`, `unitRoundoff_eq_two_zpow`, `underflowBound_eq_two_zpow` (the last two now proved
from `IEEEBinary.unitRoundoff_eq`/`underflowBound_eq`).

**For Phase 2.** Mirror `instance : IEEEBinary Float`: every field `rfl`, except `le_iff`/`lt_iff`
(`decide_eq_true_iff`) and `fitsExponentRange_zero` (the binary32 lemma, until it becomes one lemma
over the format). Build `LawfulRoundingROps Float32` with `LawfulRoundingROps.ofIEEEBinary`,
passing the three per-type laws (`ofScientific_error_le`, `isFinite_pi`, `pi_error_le`); delete
`Float32`'s direct `ToReal` instance at the same time. The generic `ToReal` is noncomputable, so
test examples that use it are `noncomputable example`. Minor open point, not blocking:
`toReal_machinePrec`/`toReal_minSubnormal` still carry the old `(R := F)` binder; `(ROps.machinePrec
: F)` would read better, change it if a step touches them.

## Phase 2: `Float32`, the generic `Floor` code, documentation

Workflow-step-build: changed

- `Float32` gets its `IEEEBinary` instance; `LawfulRoundingROps Float32` and `ToReal Float32`
  come from the layer; delete the per-type copies in `Float32/Rounding.lean`; adapt
  `Complex32/Rounding.lean`, `Float32/TensorRounding.lean`, tests.
- E2 (rule 5): move the generic `UnpackedFloat` floor/ceil/round definitions and lemmas to
  `IEEE/Floor.lean`; one `fitsExponentRange_zero` over the format; the `cellIndex` argument once.
- Docs: module docstrings of the touched files; `NumLean/Interfaces/README.md` (where the scalar
  rounding instances come from); a `### Removed names` table in this note (old public name → its
  replacement) for the downstream bumps.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; both float types go
through `IEEEBinary`; no per-type copy of a generic lemma remains (check: normalise the two
`Rounding.lean` files as in "Why" and report the remaining difference); `Float32` imports no
`Float64` module; line counts before/after recorded; the removed-names table is complete.
