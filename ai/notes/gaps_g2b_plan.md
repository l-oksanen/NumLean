# Gap batch G2b: storage and run-time gaps of LeanAMR (2026-10-22)

Second of the two G2 plans (owner decision 2026-10-22; triage and context in `gaps_g2a_plan.md`):
LeanAMR gaps 2/13, 3, 4 and 12.3 of `~/Documents/LeanAMR/NUMLEAN_GAPS.md` (read it, do not edit
it), and the removal of NumLean's own scalar arrays. One PR. Never `lake update`, never
`lake clean`, never build Mathlib (it is cached). Design rules 1–4 of `gaps_g2a_plan.md` apply.

## Why

`NumLean/Data/ScalarArrays.lean` (`USizeArray`, `Int32Array`, `Int64Array`, 245 lines) and
`c/scalar_arrays.c` predate `Buffer`: their accessors are out-of-line calls through the PLT (LeanAMR
gap 2/13: a multigrid V-cycle at 1930 ns/cell against 170 with inline accessors) and their `push`
allocates `size + 1` and copies every time (gap 3: building an index list is quadratic). `Buffer K`
already does both right: reads and writes are inline-C `memcpy`s, and `push` grows through core
`ByteArray` (amortized; measured 2026-10-22 at a flat ~25 ns/push from 10⁵ to 4·10⁶). `ByteRepr`
instances exist for `UInt32`, `UInt64`, `Int32`, `Int64`.

## Design rules (fixed)

5. **Indices are `UInt64`** (owner, 2026-10-22), not `USize`: `USize` has no fixed byte width, so no
   `ByteRepr USize` without a platform assumption. `UInt64.toUSize` is free on 64-bit targets.
   `UInt32` where an index provably fits and memory traffic matters (compact CSR); the planner
   proposes where, the gate reviews.
6. **No second array family.** After this plan NumLean has no `*Array` scalar types of its own:
   `Buffer UInt64`, `Buffer UInt32`, … are the packed integer arrays.

## Phase 1: Scalar arrays → `Buffer`, `reserve`

Workflow-step-build: changed

- Port `Data/Tensor/Bucket.lean`, `Ragged.lean`, `Lookup.lean` and their tests (`Tests/Bucket.lean`,
  `Tests/Ragged.lean`, `Tests/BucketScatter.lean`) from `USizeArray` to `Buffer UInt64` (rule 5);
  keep the certificates (`Bucketed.Certificate`, …) and their proofs, restated on `Buffer`.
- Delete `NumLean/Data/ScalarArrays.lean` and `c/scalar_arrays.c` (and the lakefile entries).
- `ArrayType.reserve (xs : Ks) (m : Nat) : Ks` with the law `toArray (reserve xs m) = toArray xs`
  (capacity at least `m` afterwards; in place when exclusive and large enough). `Buffer` implements
  it with a small C extern (allocate with the new capacity, `memcpy`), since core `ByteArray` has
  `emptyWithCapacity` but no `reserve` on an existing array; every other `ArrayType` instance
  forwards to what its storage offers (identity where nothing does).
- Benches: the Bucket/Ragged/Lookup benches before and after (must not get slower), and `push` of
  10⁶ `UInt64` into `Buffer UInt64` with and without `reserve`.

**Exit criterion:** `lake build NumLeanAll Tests` and the benches pass with no new warnings; no
`USizeArray`/`Int32Array`/`Int64Array` left (`grep`); the removed-names table lists every deleted
public name and its replacement; bench numbers recorded here. Stop after this phase for the owner's
review.

## Phase 2: Loop bounds and contiguous copies

- **Gap 4.** `for_all_fast` over a `USize` range (`forAllInRcoNativeLoop`) takes the `Std.Rco` object:
  each loop entry boxes the bounds and each iteration reads `upper` from the object. Specialize the
  loop on the unpacked bounds (`upper` as a parameter), keep `forAllInRcoNativeLoop_eq_foldl` (or
  its replacement) proved. Check the generated C: no `lean_box_usize`/`lean_alloc_ctor` at loop
  entry. LeanAMR's numbers: ~2 ns/cell on 8–16 cell rows.
- **Gap 12.3.** `TensorType.copySlice` with contiguous source and destination maps becomes one
  `memcpy` for `Buffer`-backed storage (the strided element loop stays the general case); a lemma
  or test shows both paths agree.
- Docs: `NumLean/Interfaces/README.md` (where packed integer arrays come from now), module
  docstrings of the touched files.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; the short-row loop
bench and a contiguous-copy bench recorded here (before/after); generated C checked for both.

### Removed names

(filled by the plan)
