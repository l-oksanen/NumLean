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

### Phase 1 bench: reserve

`Benchmarks/ReserveBenchmark.lean` (`lake build reserveBenchmark`, no warnings): `N` calls of
`ArrayType.push` on a `Buffer UInt64`, ~10⁷ pushes per row (`10⁷ / N` builds), best of 8 trials, the
four methods alternated with the order rotating per trial, one process, every buffer consumed (size
and last element). (a) from `emptyWithCapacity 0`; (b) the same after `reserve xs N`; (c) from
`emptyWithCapacity N`; (d) an exclusive buffer of `min 10⁵ (N/2)` elements (built untimed), then
`reserve` to `N` and the remaining pushes (timed, per remaining push; N = 10⁵ has a 5·10⁴ base).

Command (i7-1280P, P-core thread 11):
`LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/reserveBenchmark`.
Machine state: both runs back to back, started when load1 < 6 and CPU 11 ≤ 5% busy over 3 s (load1
4.06, CPU 11 0%); CPU 10, its sibling thread, never went below ~10–45% busy in 30 gate attempts
(other workflows), so the s1 gate on both threads could not be used. Wall 6.70 s / 6.73 s against
user 6.60 s / 6.62 s (no suspend).

| N | run | (a) no reserve | (b) reserve N | (c) capacity N | (d) 10⁵ + reserve | b/a | b/c |
|---|---|---|---|---|---|---|---|
| 10⁵ | 1 | 6.73 | 5.77 | 5.74 | 6.59 | 0.86 | 1.01 |
| 10⁵ | 2 | 6.65 | 5.91 | 5.76 | 6.54 | 0.89 | 1.03 |
| 10⁶ | 1 | 6.85 | 5.76 | 5.77 | 6.04 | 0.84 | 1.00 |
| 10⁶ | 2 | 6.79 | 5.80 | 5.94 | 6.02 | 0.85 | 0.98 |
| 10⁷ | 1 | 7.32 | 5.76 | 5.84 | 5.76 | 0.79 | 0.99 |
| 10⁷ | 2 | 7.83 | 6.00 | 6.04 | 5.97 | 0.77 | 0.99 |

ns per push. (b) ≈ (c) < (a) at every N, as expected: (b) is 11–23% faster than (a), and the gap
grows with N (fewer doubling copies and page faults). (d) is slightly above (c) at 10⁵/10⁶, where
its timed part includes the one copy of the base into the reserved array.

C check (`.lake/build/ir/Benchmarks/ReserveBenchmark.c`):
- the reserve (`buildB`, `finishD`) is the inline block of `Bytes.reserve`: `lean_is_exclusive`,
  `lean_sarray_capacity(b_) < k_`, `lean_alloc_sarray(1, s_, k_ > s_ ? k_ : s_)`, `__builtin_memcpy`,
  `lean_dec_ref`; `lp_NumLean_NumLean_Bytes_reserve` appears only as a declaration, never called;
- the push loop (`forIn'.loop … fill_spec__0___redArg`) has no `lean_box_uint64` and no `lean_apply_*`;
  the `lean_box_uint64` calls in the file are in `checksum` and `work`, outside the loop;
- the payload stays exclusive: the loop is a `goto _start` carrying the byte array through the
  inline truncate/extend/set blocks; the timings show no copies ((b) = (c)).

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

`NumLean/Data/ScalarArrays.lean`, `c/scalar_arrays.c` and `Tests/ScalarArrays.lean` are deleted
(`libNumLeanNative` collects `c/*.c`, so the lakefile needs no edit; the target stays for the
`Complex64` kernels). The C symbols `lean_{int32,int64,usize}_array_*` and
`lean_mk_empty_{int32,int64,usize}_array` are gone. There is no `GetElem` and no `BEq` on `Buffer`:
compare through `toArray`.

For `A ∈ {Int32Array, Int64Array, USizeArray}` with element `E ∈ {Int32, Int64, USize}`, the
replacement is on `Buffer Int32` / `Buffer Int64` / `Buffer UInt64` (the old `USizeArray` elements
`USize` become `UInt64`; convert with `UInt64.toUSize`/`USize.toUInt64`):

| removed | replacement |
|---|---|
| `A.mk`, `A.data` (structure over `Array E`) | `Buffer.ofArray`, `Buffer.toArray` |
| `A.ext`, derived `BEq A` | `Buffer.ext` (from `xs.toArray = ys.toArray`); compare through `toArray` |
| `A.emptyWithCapacity` | `Buffer.emptyWithCapacity` / `ArrayType.emptyWithCapacity` |
| `Inhabited A` | the `Inhabited (Buffer K)` instance |
| `A.empty`, `EmptyCollection A` | `Buffer.emptyWithCapacity 0` (or `ArrayType.emptyWithCapacity 0`); `Buffer` has no `EmptyCollection` instance and no `Buffer.empty` |
| `A.push` | `Buffer.push` (`ArrayType.push`) |
| `A.size` | `Buffer.size` |
| `A.usize` | `xs.size.toUSize` |
| `A.uget` | `Buffer.uget` |
| `A.get`, `A.get!`, `GetElem A Nat E`, `GetElem A USize E` | `Buffer.get`, `Buffer.get!` (`Buffer.getD`); no `xs[i]` notation |
| `A.uset`, `A.set`, `A.set!` | `Buffer.uset`, `Buffer.set`, `Buffer.set!` (new, see below) |
| `USizeArray.replicate` | `Buffer.replicate` |
| `USizeArray.iota n hn` | `Buffer.ofFn n fun i => i.1.toUInt64` |
| `USizeArray.FitsByteCapacity` | `n < 2 ^ 64` (the `Buffer UInt64` capacity bound is `n * 8` bytes; no hypothesis is needed for building) |
| `USizeArray.size_replicate`, `size_iota`, `get_replicate`, `get_iota`, `get!_iota` | the `Buffer` lemmas `size_replicate`, `size_ofFn`, `get_replicate`, `get_ofFn`, `get!_eq_getD` with `getD_of_lt` |
| `Tests.ScalarArrays` | removed; the same behaviour is tested in `Tests/Buffer.lean` |

Changed signatures (the type is now `Buffer UInt64`, the elements `UInt64`; the names are kept):
`LookupMap.table`, `Ragged.offsets`, `Bucketed.keys`/`permutation`/`inverse`/`offsets`,
`OffsetsValid`, `Bucketed.Certificate`/`LinearCertificate`/`mk?`/`mkLinear?`, `KeysInRange`, the
`bucket*` kernels (`bucketCounts`, `bucketOffsets`, `bucketCursors`, `bucketMaps`, `bucket?`),
`LookupMap.mk?`, `Ragged.mk?`, `copyGatherImpl`. `LookupMap.identity` has the hypothesis
`n < 2 ^ 64` instead of `USizeArray.FitsByteCapacity n`.

Added in this phase: `ArrayType.reserve`, `ArrayType.toArray_reserve` (with `size_reserve`,
`reserve_eq_self`, `get_reserve`), `Bytes.reserve` (inline C extern in `ByteRepr/Native.lean`, with
`Bytes.reserve_eq`), `Buffer.reserve` (with `reserve_eq`, `toArray_reserve`), `Buffer.set!` (with
`set!_eq_set`, `set!_of_le`, `size_set!`, `toArray_set!`), and the simp lemmas `getD_ofArray`,
`get!_ofArray` (and `get_ofArray` now `@[simp]`).

Rule 5 choice: no index of this phase uses `UInt32`. Bucket keys are bounded only by an arbitrary
`nBuckets`, and offsets and permutation entries by an arbitrary `n`; nothing proves they are below
2³², so they are `UInt64`.
