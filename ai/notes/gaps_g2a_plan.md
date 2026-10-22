# Gap batch G2a: API gaps of FMM and LeanAMR (2026-10-22)

Owner decision of 2026-10-22 (Tomáš): after C1 (PR #6, merged as `93f34da`), the FMM and LeanAMR gaps
run as two plans, one PR each: G2a (this note, API) → G2b (`gaps_g2b_plan.md`, storage and run
time) → C2. The gaps come from `~/Documents/FastMultipoleMethod/NUMLEAN_GAPS.md` (A2, A5) and
`~/Documents/LeanAMR/NUMLEAN_GAPS.md` (18), plus one clash found by the SciLeanFEM port on
2026-10-22. Read both gap files for the context of each item; do not edit them (downstream repos).

Never `lake update`, never `lake clean`, never build Mathlib (it is cached).

## Triage (owner, 2026-10-22), for the record

Already fixed in NumLean before this plan (verified, closed in the downstream bumps): FMM D1
(`Tensor.NDArray`), D7 (`Tensor.Bucketed`), LeanAMR 19 (`abs`/`max`/`min`/`atan2` in `ROps`, `BEq`
in `RCOps`), 1 (native code at `-O2`; stays), 5/17 (`ArrayType.uget`/`uset`), 12.1
(`Buffer.uninit`), 6/14 (`FastLiterals`). In G2b: LeanAMR 2/13, 3, 4, 12.3 and the removal of the
scalar arrays. Moved to G1: LeanAMR 12.2 (fused BLAS-1 kernels, with SciLean N27) and 16 (`x[i, j]`
elaboration timeout, = SciLean N14). Out: FMM A6 (`VecOf`, short vectors need more design; stays
local in FMM), P4 (SIMD pairwise kernel), LeanAMR 11/12.4 (writes into shared arrays break Lean's
value semantics). Later: `DynTensor` (static rank, dynamic sizes; with SciLean N13).

## Design rules (fixed)

1. **Laws with the operations.** Every new operation comes with its specification lemmas
   (`toArray`/`get` level) in the same PR; no `sorry`, no `axiom`, no `native_decide`.
2. **Run time.** New code is `@[inline]`/`@[specialize]` as the surrounding code; no new boxing on
   the `Float` path (check the generated C of one use for each new operation).
3. **No shims, no aliases.** A renamed declaration is renamed everywhere; record it in the
   `### Removed names` table below (old → new) for the downstream bumps.
4. **Readable statements**, named binders before the colon, shared binders in `variable`
   (project rules).

## Phase 1: `Inhabited Complex64`, `ComplexOf`, `NDArray.push`, the `ByteArray` clash [done]

- **A2 (done).** `Inhabited Complex64` (and `Complex32`) next to the scalar definitions (`default := 0`).
- **A5 (done).** `class ComplexOf (R : Type) (C : outParam Type) : Prop` (no fields: a marker that makes
  `C` an output of `R`; `RCOps R C` stays the operations class), instances `ComplexOf Float
  Complex64`, `ComplexOf Float32 Complex32`, `ComplexOf ℝ ℂ`; docstring with the intended binder
  pattern `{C : Type} [ComplexOf R C] [RCOps R C]` and why `RCOps Float ?C` alone cannot work
  (`ROps R` extends `RCOps R R`). FMM's local copy (`FastMultipoleMethod/Impl/ComplexOf.lean`) is
  the reference. Not in scope: splitting a lighter `ComplexOps` out of `RCOps` (FMM D10).
  Landed as specified: the marker is tagged `@[hierarchy_graph algebra_ops]`, the instances sit next
  to the `ComplexPairOps` instances, `Tests/ComplexOf.lean` uses it with `C` inferred (at `ℝ` as a
  `noncomputable example`), and the README has a bullet. `Inhabited Complex64`/`Complex32` sit after
  their `Zero` instances.
- **LeanAMR 18 (done).** A growable `NDArray` along the leading axis: `NDArray.push` (one element `x : X`
  onto a rank-1 array) and `NDArray.append` (two arrays whose shapes agree except in the leading
  dimension), through `ArrayType.push`/`append` of the storage, with the `size_data` invariant
  proved and `withTensor`/`toTensor?` lemmas for the result (the old elements and the new one at
  their indices). Amortized: no copy beyond the storage's own growth. A test builds an
  `NDArray Float` of 10⁶ elements by `push` and reads it back through `withTensor`; the bench
  reports ns per push (must not grow with the size).
- **Clash with Batteries (done).** `NumLean/Data/ByteRepr/Lemmas.lean` declares `ByteArray.size_set` (and
  neighbours) at the root, where `Batteries.Data.ByteArray` declares a lemma of the same name:
  every downstream file importing both fails ("environment already contains"). Move NumLean's
  `ByteArray` lemmas into `NumLean.ByteArray` (or drop those Batteries/core already provide), and
  add a regression test module that imports `NumLean` together with all of `Batteries` and builds.
  Then check the other root-namespace declarations of NumLean (`_root_.` and top-level
  `namespace ByteArray`/`FloatArray`/`Array`/… blocks) against Batteries and Mathlib names; list
  what was found in this note.

**Chosen signatures (LeanAMR 18).** `NDArray.push (xs : NDArray X) (x : X) : NDArray X` is total: it
reads any array as its flattened rank-1 storage (like NumPy's `append` without an axis) and
returns a rank-1 array of shape `h(xs.shape.numel + 1)`. `NDArray.append (xs ys : NDArray X)
(h : xs.shape.SameExceptLeading ys.shape) : NDArray X` takes a decidable proof that the shapes agree
except in the leading axis (`Tensor.Shape.leading`, `withLeading`, `SameExceptLeading`); with
`NDArray.emptyWithCapacity` and `Inhabited` it makes an `NDArray` growable.

Vocabulary added for it. `Tensor.Shape` (`Tensor/Shape.lean`): `leading`, `withLeading`, the
inductive Prop `SameExceptLeading` (shapes of possibly different profiles) with a `Decidable`
instance (`decSameExceptLeading`), `SameExceptLeading.rank_eq`, `numel_withLeading_leading_add`.
`leading_withLeading` needs `HasLeadingAxis r` (the leftmost leaf of the profile is not `unit`; for
`unit` the `leading` is 0), so it is `leading_withLeading (hr : HasLeadingAxis r) s n`. Tensor level
(`Tensor/Append.lean`, built directly on `HasFlatRepr.push` and `ArrayType.append`; `HasFlatRepr` got
`get_append_left`/`get_append_right` for it): `Tensor.push`, `Tensor.append`, `Tensor.appendRows`
with the `getElem` lemmas `getElem_push_castSucc`, `getElem_push_last`, `getElem_append_castAdd`,
`getElem_append_natAdd`, `getElem_appendRows_castAdd`, `getElem_appendRows_natAdd`, and `@[simp]`
`data_*` lemmas. `NDArray` (`Tensor/NDArray.lean`): `emptyWithCapacity`, `Inhabited`, `push`,
`append`, all `@[inline]` with `size_data` proved, `@[simp]` `rfl` lemmas `rank_*`/`shape_*`/`data_*`;
the checked conversion is covered by `toTensor?_emptyWithCapacity`, `toTensor?_push`,
`withTensor_push`, `toTensor?_append` (rank 1, `Fin m`/`Fin n` to `Fin (m + n)`), `withTensor_append`,
`toTensor?_appendRows` (`Fin m × J`, `Fin n × J` to `Fin (m + n) × J`; takes `[IndexType J nJ]`
next to `[TensorIndexType J nJ q sJ]`), stated cast-free in terms of `Tensor.push`/`append`/
`appendRows`. `Tests/NDArray.lean` builds an `NDArray Float` of 10⁶ elements by `push` and checks all
entries through `withTensor` (`buildByPush`, about 9 s for the module).

**Exit criterion (met):** `lake build NumLeanAll Tests` passes with no new warnings; the four items are in;
the Batteries regression module builds; the `NDArray.push` bench is flat in the size; the removed
names table is complete (empty is fine).

### Phase 1 bench: `NDArray.push`

`Benchmarks/NDArrayPushBenchmark.lean` (`lean_exe ndArrayPushBenchmark`) builds an array of `N`
elements by `N` pushes from an empty one (storage growth included), `10⁷ / N` builds per row, best of
8 trials; the three methods are timed one after the other with the order rotating per trial, in one
process. Reference rows: `ArrayType.push` on `Buffer Float` and `FloatArray.push`. The result of each
build (size, last element) is consumed. The timed unit is a `@[noinline]` `IO` function, since a pure
`let g := work ...` between two `IO.monoNanosNow` calls is moved out of the timed region by the
compiler (the first version printed 4·10⁻⁶ ns per push).

Machine state (2026-10-22): i7-1280P, `LD_LIBRARY_PATH=.lake/build/lib taskset -c 11`, gated on
load1 < 6 (5.38 at the start, 4.95–4.65 during and after) and CPUs 10/11 under 5% busy over 3 s;
10.7 s wall, 10.6 s user; no suspend.

| N | NDArray ns/push | `Buffer Float` ns/push | `FloatArray` ns/push | NDArray/Buffer |
|---|---|---|---|---|
| 10³ | 10.6 | 7.1 | 7.0 | 1.50 |
| 10⁴ | 10.7 | 6.7 | 6.6 | 1.60 |
| 10⁵ | 10.3 | 6.8 | 6.6 | 1.51 |
| 10⁶ | 10.4 | 6.9 | 6.7 | 1.51 |
| 10⁷ | 11.1 | 7.5 | 7.4 | 1.47 |

`NDArray.append` of two 10⁶-element arrays (first one shared, so its storage is copied once): 1.1 ns
per result element.

Result: ns/push is flat in `N` (10.3–11.1; the growth of the storage is amortised, nothing is
proportional to `N`). The ratio to `Buffer` is 1.5, not 1.3: a constant extra of about 3.5 ns per
push, which is the work of the structure around the storage (exclusivity checks and field loads of
the `NDArray` and of its rank-1 shape, the `n + 1` of the shape). Three versions were measured: the first
`push` (`h(xs.shape.numel + 1)`) called `HTuple.numel` and allocated a shape per push, 19–26 ns (3.2–4.2×);
matching `rank`/`shape` in two branches allocated the structure per push, 15–16 ns (2.3–3.0×);
the present `push` (`pushShape`, one `match` on the shape, one constructor site) reuses the structure
and the shape cell, 10–11 ns (1.5×).

C check of `.lake/build/ir/Benchmarks/NDArrayPushBenchmark.c`, the `buildNDArray` loop: the payload
reaches `Bytes.pushZeros` exclusive (the only `lean_inc` of `data` is in the branch where the `NDArray`
itself is shared; in the loop the structure is `lean_is_exclusive` and is reused with `lean_ctor_set`);
the in-place `lean_sarray_set_size` shrink and the `pushZeros` growth (`2 * s + k` capacity) are the
same code as in the `Buffer` row, there is no copy of the `ByteArray` per push except that growth,
and there is no `lean_box_float` and no `lean_apply_*` in the loop (the `Float` goes to
`__builtin_memcpy` as a `double`). `NDArray.append` (`appendIfSame`): when the first array is
exclusive its data is not `lean_inc`ed and `lean_byte_array_copy_slice` writes into it after the
capacity growth; the shapes are only read.

**The 1.3 target was not met.** The ratio stays at 1.47–1.60; the exit criterion asks for a flat
`push`, which holds (10.3–11.1 ns at every N), and the remaining constant is accepted. A last attempt
to remove it measured where it sits. Two temporary rows, in the same process and alternated with the
others, ran a plain structure `{rank, shape, data : Buffer Float}` (not kept in the bench): replacing
only `data` per push (`W0`) took 1.10–1.28× the `Buffer` row, so the structure, its exclusivity
check and its field stores cost about 1 ns; additionally replacing the rank-1 shape with
`NDArray.pushShape` (`W1`) took 1.48–1.64×, the same as `NDArray.push`. The remaining ~2.4 ns is the
shape update: in the C (the loop of `buildNDArray`) one `lean_obj_tag` test, one `lean_is_exclusive`
test, the load of the old size, the checked `lean_nat_add` and the store, per push. `size_data` is a
proof and `rank` a boxed constant, so neither costs a load or a store beyond the field write. The shape
size cannot be derived from the storage size without dividing by `nX` (not valid for `nX = 0`), and
not updating the shape would not be `push`. So nothing more is gained without changing the layout of
`NDArray`.

### Removed names

| Old | New | Note |
|---|---|---|
| `ByteArray.set_eq_set!` | `NumLean.ByteArray.set_eq_set!` | moved into the `NumLean` namespace; statement unchanged |
| `ByteArray.getElem?_set!_self` | `NumLean.ByteArray.getElem?_set!_self` | moved into the `NumLean` namespace; statement unchanged |
| `ByteArray.getElem?_set!_of_ne` | `NumLean.ByteArray.getElem?_set!_of_ne` | moved into the `NumLean` namespace; statement unchanged |
| `ByteArray.getElem?_set_self` | `NumLean.ByteArray.getElem?_set_self` | moved into the `NumLean` namespace; statement unchanged |
| `ByteArray.getElem?_set_of_ne` | `NumLean.ByteArray.getElem?_set_of_ne` | moved into the `NumLean` namespace; statement unchanged |
| `ByteArray.getElem?_append_left` | `NumLean.ByteArray.getElem?_append_left` | moved into the `NumLean` namespace; statement unchanged |
| `ByteArray.getElem?_append_right` | `NumLean.ByteArray.getElem?_append_right` | moved into the `NumLean` namespace; statement unchanged |
| `ByteArray.getElem?_extract_zero` | `NumLean.ByteArray.getElem?_extract_zero` | moved into the `NumLean` namespace; statement unchanged |
| `ByteArray.size_set` (NumLean's) | Batteries' `ByteArray.size_set` (index is a `Fin`), or `NumLean.ByteArray.set_eq_set!` plus core's `ByteArray.size_set!` | dropped: it clashed with Batteries' lemma of the same name |
| `Float.Model.UnpackedFloat.pack_unpack` (NumLean's statement, `spec.Valid b → pack spec (unpack spec b) = b`) | `Float.Model.UnpackedFloat.pack_unpack_of_valid` (Batteries) | Batteries' own `pack_unpack` has a different statement |
| `Float.Model.UnpackedFloat.packComponents_unpack` | `Float.Model.UnpackedFloat.packComponents_unpackSign_unpackExponent_unpackMantissa` (Batteries) | |
| `Float.ofBits_toBits`, `Float32.ofBits_toBits` | same names, now Batteries' | identical statement, `@[simp]` |
| `Float.Model.UnpackedFloat.Sign.ofBitVec_toBitVec` | same name, now Batteries' | identical, `@[simp]` |
| `Float.Model.UnpackedFloat.Sign.toBitVec_ofBitVec` | same name, now Batteries' | identical, now `@[simp]` |
| `Float.Model.UnpackedFloat.unpackSign_packComponents` | same name, now Batteries' | takes `(s e m)` explicitly, `@[simp]` |

### Root-namespace declarations (checked 2026-10-22)

Method. Two scratch scripts outside the repository (`lake env lean --run`, interpreted, `loadExts := false`).
The first imports `NumLean` and lists every constant of a `NumLean.*` module whose name is neither
under `NumLean.` nor private (570 constants). The second imports `Batteries` and `Mathlib`, reads that
list and reports the names for which `env.contains` holds, with the module of each side
(`env.getModuleIdxFor?`, `env.header.moduleNames`). Run after s2 and s3.

**(1) Clashes found, and how they were resolved.**

- `ByteArray.size_set` (`Batteries.Data.ByteArray`): NumLean's copy was dropped (s2); the other eight
  `ByteArray` lemmas of `NumLean/Data/ByteRepr/Lemmas.lean` moved to `NumLean.ByteArray.*` (s2).
- Six names of `Batteries.Data.Float.Lemmas` (s3): `Float.ofBits_toBits`, `Float32.ofBits_toBits`,
  `Float.Model.UnpackedFloat.pack_unpack`, `packComponents_unpack`, `Sign.ofBitVec_toBitVec`,
  `unpackSign_packComponents`: NumLean's copies were dropped in favour of Batteries' (s3).
- `Tests/BatteriesCompat.lean` imports `NumLean` with `Batteries` and builds.

After s2 and s3 the scan reports no clash with a declared lemma, only the two generated names of (2).

**(2) Duplicates that are harmless.** Two generated equation lemmas are in both environments:
`Fin.clamp.eq_1` (`NumLean.Mathlib.Analysis.LinearInterp`) and `finProdFinEquiv.eq_1`
(`NumLean.Data.FinHTuple.Basic`). Lean generates `.eq_n`, `congr_simp` and `_sparseCasesOn_*.else_eq`
on demand for core and Mathlib definitions, so they do not clash on import (checked by importing
NumLean together with `Mathlib.Algebra.Homology.SpectralObject.HasSpectralSequence`). The scan of
the 570 names has 140 such generated names (`.eq_1` … `.eq_16`, 4 `.congr_simp`, 4
`_sparseCasesOn_*.else_eq`, 2 `_sparseCasesOn_1`), for definitions of NumLean itself (e.g.
`Float.Model.UnpackedFloat.isNaN`, `Float.toBits`, `compare` are not among the clashes; the scan
found no clash for them).

**(3) Root-namespace families that do not clash today** (counts from the 570 names):

| Family | Count | Module(s) |
|---|---|---|
| `Float.Model.UnpackedFloat.*` | 244 | `NumLean.Data.Scalars.IEEE.{Ops,Floor,Basic,Mantissa,Round,Compare,Sqrt,Pack,OfScientific,Binary}` |
| `Float.Model.Format.*` | 18 | `NumLean.Data.Scalars.IEEE.*` |
| `Float.Model.*`/`Float32.Model.*` (other) | 6 | `NumLean.Data.Scalars.{Float64,Float32}.Bits` |
| `Float.*`, `Float32.*`, `Nat.toFloat*_eq_fast` | 8 | `NumLean.Data.Scalars.{FastLiterals,Float64.Bits,Float32.Bits}` |
| `Real.*` | 18 | `NumLean.Mathlib.Analysis.{LinearInterp,Backward,SpecialFunctions.*}`, `NumLean.Rounding.LinearInterp` |
| `Complex.*` | 7 | `NumLean.Mathlib.Analysis.Normed.AbsBounds` |
| `Matrix.*` | 18 | `NumLean.Data.Tensor.Algebra.ToRn`, `NumLean.Mathlib.Analysis.Normed.AbsBounds` |
| `Nat.*`, `Int.*` | 7 | `NumLean.Mathlib.Data.{Nat.Log2,Int.Floor,Int.Abs}` |
| `Fin.toIdx`, `UInt64.equivFin`, `Zero.ofEquiv` (and `Add/Neg/…ofEquiv`) | 3 + 9 | `NumLean.Data.Idx`, `NumLean.Interfaces.Algebra.Equiv` |
| `Vector.*` (`Vector.Range.*` 67, with the `Vector.inst*` instances) | 131 | `NumLean.Data.Vector.{Algebra,Ops,RangeIterator}` |
| `Sigma.*` (with `Sigma.inst*`) | 25 | `NumLean.Data.Sigma` |
| `Std.Rco.*`, `Std.Do.Spec.forIn'_rco_htuple` | 15 | `NumLean.Data.{RangeEnum,HTuple.RangeIterator,HTuple.RangeIteratorSpec,Vector.RangeIterator}` |
| `ContinuousLinearMap.*`, `IsContinuousLinearMap.*`, `FunLike.coe.arg_a.*`, `Prod.*.arg_*`, `ite`/`dite`/`HAdd`/`Neg…arg_*` | 24 + 3 + 2 + 3 + … | `NumLean.Mathlib.IsContinuousLinearMap` |
| `Lean.Parser.Category.*` (syntax categories) | 7 | `NumLean.Data.{HTuple,Tensor}.*Notation`, `NumLean.Interfaces.SetElem` |
| `SciLean.*` | 4 | `NumLean.Meta.RewriteBy` |

Risks. The IEEE model layer `Float.Model.UnpackedFloat.*`/`Float.Model.Format.*` is the largest
family and the highest risk, since Batteries is adding lemmas in that namespace (s3 was such a
clash). `SciLean.*` from `NumLean/Meta/RewriteBy.lean` would clash with SciLean itself if both are
imported. Moving the IEEE model layer under `NumLean.` is not done in G2a; it is a candidate for C2.

**Removed names.** The table above covers s2 (the nine `ByteArray` names) and s3 (the Float bit lemma
names); no other name was removed or renamed in Phase 1. One existing-API change besides the table:
`NumLean/Data/Scalars/IEEE/Bits.lean` now has `public import Batteries.Data.Float.Lemmas` (it keeps
only `toNat_one_append`; the round trip is Batteries' `pack_unpack_of_valid`), so NumLean depends on
that Batteries module; `Float.Model.ofBits_toBits`/`Float32.Model.ofBits_toBits` are reproved with it
and `Float.toBits_injective` is kept.

**State after Phase 1.** All four items are in; `lake build NumLeanAll Tests` passes (3772 jobs), and
the step reports state no new warnings. The `NDArray.push` target of 1.3× `Buffer` was missed (1.5×)
and the constant is accepted, as the bench section says; removing it would need a change to the
`NDArray` layout, which no plan schedules yet. Moving the IEEE model layer under `NumLean.` is a
candidate for C2 (see Risks above); `SciLean.*` in `NumLean/Meta/RewriteBy.lean` would clash with
SciLean itself if both are imported, and no plan moves it yet. The table above and
`Tests/BatteriesCompat.lean` exist for the downstream bumps.
