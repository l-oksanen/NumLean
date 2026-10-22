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

## Phase 1: `Inhabited Complex64`, `ComplexOf`, `NDArray.push`, the `ByteArray` clash

- **A2.** `Inhabited Complex64` (and `Complex32`) next to the scalar definitions (`default := 0`).
- **A5.** `class ComplexOf (R : Type) (C : outParam Type) : Prop` (no fields: a marker that makes
  `C` an output of `R`; `RCOps R C` stays the operations class), instances `ComplexOf Float
  Complex64`, `ComplexOf Float32 Complex32`, `ComplexOf ℝ ℂ`; docstring with the intended binder
  pattern `{C : Type} [ComplexOf R C] [RCOps R C]` and why `RCOps Float ?C` alone cannot work
  (`ROps R` extends `RCOps R R`). FMM's local copy (`FastMultipoleMethod/Impl/ComplexOf.lean`) is
  the reference. Not in scope: splitting a lighter `ComplexOps` out of `RCOps` (FMM D10).
- **LeanAMR 18.** A growable `NDArray` along the leading axis: `NDArray.push` (one element `x : X`
  onto a rank-1 array) and `NDArray.append` (two arrays whose shapes agree except in the leading
  dimension), through `ArrayType.push`/`append` of the storage, with the `size_data` invariant
  proved and `withTensor`/`toTensor?` lemmas for the result (the old elements and the new one at
  their indices). Amortized: no copy beyond the storage's own growth. A test builds an
  `NDArray Float` of 10⁶ elements by `push` and reads it back through `withTensor`; the bench
  reports ns per push (must not grow with the size).
- **Clash with Batteries.** `NumLean/Data/ByteRepr/Lemmas.lean` declares `ByteArray.size_set` (and
  neighbours) at the root, where `Batteries.Data.ByteArray` declares a lemma of the same name:
  every downstream file importing both fails ("environment already contains"). Move NumLean's
  `ByteArray` lemmas into `NumLean.ByteArray` (or drop those Batteries/core already provide), and
  add a regression test module that imports `NumLean` together with all of `Batteries` and builds.
  Then check the other root-namespace declarations of NumLean (`_root_.` and top-level
  `namespace ByteArray`/`FloatArray`/`Array`/… blocks) against Batteries and Mathlib names; list
  what was found in this note.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; the four items are in;
the Batteries regression module builds; the `NDArray.push` bench is flat in the size; the removed
names table is complete (empty is fine).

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
