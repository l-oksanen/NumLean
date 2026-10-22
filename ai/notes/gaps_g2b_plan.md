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

Detail settled in s2: `Bytes.reserve` is an `@[extern c inline]` in `NumLean/Data/ByteRepr/Native.lean`
(next to `Bytes.pushZeros`), not a function in `c/`; no `Tensor`/`NDArray` `reserve`.

### Phase 1 bench: Bucket/Ragged/Lookup

`Benchmarks/BucketBenchmark.lean` (`lake build bucketBenchmark`), the code as it is on `USizeArray`
(commit 3cf85aa plus the bench), N = 10⁶ keys/elements, 4096 buckets, M = 10⁵ segments. Only the
input helpers (`Idx`, `idxOfFn`, `idxSize`, `idxAt`, `mkKeys`, `mkTable`, `mkOffsets`) name the index
array type; the port changes only them, and the "after" run uses the identical file. Each trial
times every row once, the order rotating per trial; a row reports the best of 8 trials, in ns per
unit (`bucketOffsets+bucketCursors` is 1000 repetitions per timed call, per bucket).

Command (i7-1280P, P-core thread 11):
`LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/bucketBenchmark`.
Machine state: each run started only when load1 < 6 and CPUs 10 and 11 were both ≤ 5% busy over 3 s
(round 1: load1 3.99, CPU 10 4%, CPU 11 0%; round 2: load1 3.74, CPU 10 5%, CPU 11 0%); wall 10.6 s
and 10.8 s against user 10.3 s and 10.8 s (no suspend). CPU 10 was 24–28% busy right after each run
(other workflows), CPU 11 stayed at 0%. A third round never found the gate open and was dropped.
Between the two rounds every row moved by 0–4% except the reference row (+6.5%), so compare ratios
to the reference row.

| row | unit | before, round 1 | before, round 2 |
|---|---|---|---|
| `Tensor.bucket? 4096 keys` (whole) | ns/key | 445.0 | 460.8 |
| `bucketCounts` | ns/key | 32.3 | 33.2 |
| `bucketOffsets` + `bucketCursors` | ns/bucket | 26.2 | 26.9 |
| `bucketMaps` | ns/key | 57.4 | 57.1 |
| `Bucketed.mkLinear?` | ns/key | 354.6 | 354.1 |
| `LookupMap.mk? N N table` | ns/entry | 25.3 | 25.8 |
| `Tensor.gather` of a `Float^[N]` | ns/element | 11.7 | 12.1 |
| `Ragged.mk?` (`OffsetsValid`) | ns/offset | 102.2 | 102.5 |
| pass of `finish i - start i` over all segments | ns/segment | 16.6 | 16.7 |
| reference: sum of a `FloatArray` of N | ns/element | 2.72 | 2.90 |

`offsetsValidDecidable` ran at M = 10⁵ without a stack overflow, so M was not reduced. The whole
`bucket?` is dominated by `mkLinear?` (80%): the certificate check costs six times the bucketing.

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
