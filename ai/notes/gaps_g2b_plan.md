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

## Phase 1: Scalar arrays → `Buffer`, `reserve` [done]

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

Done (all bullets and the exit criterion): `lake build NumLeanAll Tests bucketBenchmark reserveBenchmark`
passes with no new warnings, the `grep` finds nothing, the benches are below. Beyond the listed files,
`Tests/Gather.lean` and the table read of `copyGatherImpl` (`ArrayType/Impl/TensorType.lean`) were
ported too. Every declaration kept its name, and its statement changed only by the type change
(`USizeArray` → `Buffer UInt64`, `USize` → `UInt64`); the exceptions are the `LookupMap.identity`
hypothesis and the instances that now name the plain-def decision procedures (see "Changed signatures"
and "Added in this phase" below). Proofs were adapted where needed, and no check was weakened.
`Buffer.set!` is the in-place fast path (`setBangImpl`, one scalar bounds test, copy only when shared);
`Buffer.reserve` is in place when exclusive and large enough, else one alloc and `memcpy`.

Rules for Phase 2 and later plans, settled in this phase:
- `Buffer.size` of an `ofArray` literal does not reduce by `rfl` (it is a well-founded loop): tests
  state the size as a lemma (`repeatedKeys_size`, `pipelineKeys_size`) and cast with `▸`, or prove it
  by `simp`; the literal-reading simp lemmas are `get_ofArray`, `get!_ofArray`, `getD_ofArray`,
  `size_ofArray`.
- Performance trap: the compiler does not specialise the body of an `instance`, nor code generic in
  the element type, so a `Buffer.get!` there stays the boxed generic `getBangImpl`. Hot decision
  procedures are therefore plain `def`s that the instances only name, and generic code reads through
  a non-generic `@[noinline]` function (`Tensor.offsetNat`). Check the generated C of every ported
  loop for `getBangImpl___redArg` and `lean_apply_*`.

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

| row | unit | before 1 | before 2 | after 1 | after 2 | after/before, normalised |
|---|---|---|---|---|---|---|
| `Tensor.bucket? 4096 keys` (whole) | ns/key | 445.0 | 460.8 | 127.0 | 103.6 | 0.27 / 0.26 |
| `bucketCounts` | ns/key | 32.3 | 33.2 | 4.46 | 4.02 | 0.13 / 0.14 |
| `bucketOffsets` + `bucketCursors` | ns/bucket | 26.2 | 26.9 | 8.47 | 7.22 | 0.30 / 0.31 |
| `bucketMaps` | ns/key | 57.4 | 57.1 | 13.2 | 11.1 | 0.22 / 0.23 |
| `Bucketed.mkLinear?` | ns/key | 354.6 | 354.1 | 106.3 | 79.9 | 0.28 / 0.26 |
| `LookupMap.mk? N N table` | ns/entry | 25.3 | 25.8 | 5.79 | 5.02 | 0.21 / 0.23 |
| `Tensor.gather` of a `Float^[N]` | ns/element | 11.7 | 12.1 | 10.2 | 9.11 | 0.82 / 0.88 |
| `Ragged.mk?` (`OffsetsValid`) | ns/offset | 102.2 | 102.5 | 80.3 | 71.1 | 0.74 / 0.81 |
| pass of `finish i - start i` over all segments | ns/segment | 16.6 | 16.7 | 12.9 | 10.6 | 0.73 / 0.74 |
| reference: sum of a `FloatArray` of N | ns/element | 2.72 | 2.90 | 2.90 | 2.49 | 1 |

"before" is the `USizeArray` code (s1), "after" the `Buffer UInt64` code (Phase 1), the same file
with only the input helpers changed. Comparison method: round *k* of "after" against round *k* of
"before", each row divided by the reference row of its own round (the last column: after/before of
those ratios; the raw ratios differ by at most 0.1 because the reference row moved by +7% and
−14%). All the machine states passed the s1 gate (load1 < 6, CPUs 10 and 11 ≤ 5% busy over 3 s
before the run: after 1 load1 5.21, CPU 10 5%, CPU 11 0%; after 2 load1 2.91, CPU 10 5%, CPU 11 0%;
wall 3.2 s and 2.7 s against user 3.2 s and 2.7 s). No row is slower: every row is 0.13–0.88 of
its before value, far outside the 0–4% noise of the before rounds, so the stronger comparison of the
old binary against the new one (a scratch build of cc32a6e) was not needed.

First after-run, before the fixes below (one round, same gate): the kernels were already faster
(`bucketCounts` 4.5, `bucketMaps` 13.1 ns/key) but the certificate checks were 3.5× slower than
before (`mkLinear?` 1251, `LookupMap.mk?` 77.7, `Ragged.mk?` 276 ns). Cause, in the generated C:
the compiler does not specialise the body of an `instance` declaration, so the `Buffer.get!` in the
`Nat.all` closures of `certificateDecidable`, `linearCertificateDecidable`, `keysInRangeDecidable`,
`validDecidable` and `offsetsValidDecidable` stayed the generic `getBangImpl` (a boxed `UInt64` per
read, one call per element); the same read inside the definitions of `Ragged`, which are generic in
the element type, stayed generic too. Fixes: the decision procedures are plain `def`s
(`decideCertificate`, `decideLinearCertificate`, `decideKeysInRange`, `LookupMap.decideValid`,
`decideOffsetsValid`) and the instances only name them; `Ragged.start`/`finish` read through the
non-generic `Tensor.offsetNat` (`@[noinline]`, with the simp lemma `offsetNat_eq`). Instance names,
statements and proofs are unchanged.

C check (`.lake/build/ir/NumLean/Data/…`, after the fixes): in `Tensor/Bucket.c`, `Tensor/Lookup.c`,
`Tensor/Ragged.c` and `ArrayType/Impl/TensorType.c` there is no call of the generic
`getBangImpl___redArg`; every `Buffer UInt64` read is the specialised `getBangImpl___at___…` of the
same C file (one scalar bounds test, `lean_unbox(i) < lean_sarray_size(xs) / 8`, an inline 8-byte
`memcpy`) and every write the specialised `setBangImpl` (the same test, an inline copy-if-shared
block and 8-byte `memcpy`); `lean_apply_*` is absent from `Bucket.c` and `Ragged.c` (the one in
`Lookup.c` is the generic `decidableForallFin`, which the `Buffer` checkers do not use). The only
`lean_box_uint64` left in the three tensor files are in the `___boxed` wrappers of the decision
procedures. The table read of `copyGatherImpl` is the inline `__builtin_memcpy(&v_, …, 8)` plus
`lean_uint64_to_usize` (s6, scratch gather); `TensorType.c` itself contains `copyGatherImpl` only as
an `@[inline]` body that is expanded at its call sites.

**State after Phase 1.** `USizeArray`, `Int32Array` and `Int64Array`, `NumLean/Data/ScalarArrays.lean`,
`c/scalar_arrays.c` and `Tests/ScalarArrays.lean` are deleted; `Bucket`, `Ragged`, `Lookup`,
`copyGatherImpl` and their tests (`Tests/Bucket`, `Ragged`, `Lookup`, `BucketScatter`, `Gather`) are on
`Buffer UInt64` with the certificates and their proofs kept; `ArrayType.reserve` (law
`toArray_reserve`) is implemented by `Buffer.reserve` through the inline C `Bytes.reserve`; `Buffer.set!`
(fast path) and the literal-reading lemmas `get!_ofArray`/`getD_ofArray` are new; the removed-names
table is filled. The three benches: Bucket/Ragged/Lookup (s1 and this step) shows every row faster, from
0.88 to 0.13 of the old time; `reserve` (s3) shows `push` with `reserve` 11–23% faster than without
and equal to `emptyWithCapacity N`; the C of all three was checked. `lake build NumLeanAll Tests` and
`lake exe tests` pass with no new warnings.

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

## Phase 2: Loop bounds and contiguous copies [done]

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

Detail settled in s2: the `for_all_fast` loops (`forAllInRcoNativeLoop`, `forAllInRcoNativeMProd{2..6}Loop`
in `NumLean/Meta/ForAll/RcoNative.lean`) keep the range and add `(upper : α) (hupper : xs.upper = upper)`
right after `xs` (the first of the two forms; `(lower upper : α)` was not needed). The test is
`i < upper`; `xs` is used only in types (`a ∈ xs`, `hlo : xs.lower ≤ i`) and in the termination measure,
so Lean's `___redArg` specialisation drops it: in `.lake/build/ir/Tests/ForAllNotation.c` the specialised
loops of the `USize`/`UInt64` tests with 1, 2 and 3 mutable variables have the signature
`(size_t v_upper, size_t v_i, <state>)` (`uint64_t` for `UInt64`), no `lean_ctor_get`, and their callers
have no `lean_alloc_ctor`/`lean_box_usize`/`lean_box_uint64` for the range (the one or two
`lean_alloc_ctor` in the `MProd` loops and callers build the result pair of the test). The range
constructor at the call site is dead code. The `_eq_foldl` theorems start with `subst hupper`
and keep the same right-hand side. The `___redArg`-less wrappers of the C file still list `xs` and
`hupper` (as `lean_object*`), but nothing calls them. `for_all` (`foldRcoNativeLoop` in
`Interfaces/Fold/RcoNative.lean`) is not touched by this step (see s3).

Detail settled in s3: `foldRcoNativeLoop` (`for_all`, `Interfaces/Fold/RcoNative.lean`) and
`forAllInRcoNatLoop` / `forAllInRcoNatMProd{2..6}Loop` (`Meta/ForAll/RcoNat.lean`) take the same
`(upper) (hupper : xs.upper = upper)` after `xs`, with their `_eq_foldl` theorems reproved by
`subst hupper`; `instLawfulFoldRcoNative` and the instances pass `xs.upper rfl`. In
`.lake/build/ir/Tests/ForAllNotation.c` the specialised `foldRcoNativeLoop` loops take
`(size_t|uint64_t upper, i, acc)` with no `lean_box_usize`/`lean_box_uint64`; the `lean_ctor_get` and
`lean_alloc_ctor` left in the two-variable `for_all` loops and callers are the `Prod` accumulator.
Tests with run-time bounds (`@[noinline]` functions whose range ends are arguments, with `#guard`s for
normal, empty and reversed ranges) are in `Tests/ForAllNotation.lean`.

Detail settled in s7: the `memcpy` path of gap 12.3 is the storage method `ArrayType.copyRange`
(LeanAMR's `copyRange`): `copyRange src srcOff dst dstOff len hsrc hdst` replaces the `len` elements
of `dst` at `dstOff` by those of `src` at `srcOff`, with the law `toArray_copyRange` (three `extract`s
appended) and the derived `size_copyRange` and `get_copyRange`. It has no default; `Buffer K` forwards
to `Buffer.copyRange` (one `memcpy`, in place when `dst` is exclusive) and `Array K` runs an in-place
`O(len)` `setIfInBounds` loop (`copyRangeLoop`, proved equal to the spec), so a small run into a large
exclusive array does not copy it.

Detail settled in s8: `copySliceImpl` dispatches at run time on `Tensor.loopContiguous` (every axis of
extent `≠ 1` has the product of the later extents as its stride; rank 0 and extent-1 axes with any
stride are contiguous) of both stride vectors and on a nonzero `Tensor.loopCount`: then it is one
`ArrayType.copyRange` of `count` elements, else the unchanged `copySliceRec` loop (an empty shape takes
the loop, since the type does not constrain its offsets). `Tests/CopySliceContiguous.lean` compares
both paths with `Vector.copySlice` at `Buffer Float`/`Int32`/`Complex64`. In
`.lake/build/ir/Tests/CopySliceContiguous.c` the `Buffer Float` branch is the inline block
`({ lean_object* b_ = (v_dst); if (!lean_is_exclusive(b_)) b_ = lean_copy_byte_array(b_); __builtin_memcpy(lean_sarray_cptr(b_) + lean_unbox(…), lean_sarray_cptr(v_src) + lean_unbox(…), lean_unbox(…)); b_; })`
and the other branch calls the specialised `copySliceRec` with its `copyStrided` loop.

Done (all bullets and the exit criterion): `lake build NumLeanAll Tests` passes with no new warnings,
and the benches and the generated C are recorded in the two bench subsections below.
- **Gap 4.** The `for_all_fast` loops (s2), the `for_all` loop `foldRcoNativeLoop` and the `Nat` loops of
  `RcoNat.lean` (s3) take `upper` as a parameter. The short-row loops with one accumulator
  ((a), (c)) are at their hand-written reference at `w = 8` and `16` (ratio 0.98–1.00; before 4.4–4.7 and
  2.3–2.5); the loops specialised on `UInt64` and on the `MProd` state still lose a per-row cost (the
  `UInt64` size check at the call site, the result pair), and `for_all` over the `MProd` state keeps its
  per-cell boxing; each is explained in the bench subsection.
- **Gap 12.3.** `ArrayType.copyRange` (one inline `memcpy` for `Buffer`) and the contiguous branch of
  `copySliceImpl` (s6–s8). The contiguous copies are at the `ByteArray.copySlice` reference from
  `N = 65536` on (1.00–1.02×; before 2.1–5.0×); at small `N` the fixed layout work (about 200–250 ns per
  call) dominates and is unchanged; the strided row did not get slower in the element loop.
- **Docs.** `NumLean/Interfaces/README.md` (where packed integer arrays come from, `reserve` and `copyRange`
  among the `ArrayType` operations, the `copySlice` and range-loop fast paths); module docstrings of
  `Interfaces/Fold/RcoNative.lean`, `Meta/ForAll/RcoNative.lean`, `Meta/ForAll/RcoNat.lean`,
  `Data/Tensor/LoopShape.lean` (new), `Data/Buffer/Ops.lean`, `Interfaces/ArrayType.lean`,
  `Data/ArrayType/TensorType.lean` and `Impl/TensorType.lean`.

Changed signatures (Phase 2): the loops take `(upper : α) (hupper : xs.upper = upper)` right after
`xs`: `forAllInRcoNativeLoop` and `forAllInRcoNativeMProd{2..6}Loop` (`Meta/ForAll/RcoNative.lean`),
`foldRcoNativeLoop` (`Interfaces/Fold/RcoNative.lean`), `forAllInRcoNatLoop` and
`forAllInRcoNatMProd{2..6}Loop` (`Meta/ForAll/RcoNat.lean`), and their `_eq_foldl` theorems
(`forAllInRcoNativeLoop_eq_foldl`, `forAllInRcoNativeMProd{2..6}Loop_eq_foldl`,
`foldRcoNativeLoop_eq_foldl`, `forAllInRcoNatLoop_eq_foldl`,
`forAllInRcoNatMProd{2..6}Loop_eq_foldl`), whose right-hand sides are unchanged. The instances
(`instForAllIn'RcoNative`, `instFoldRcoNative`, `instForAllIn'RcoNat*` and the lawful ones) keep their
names and statements and pass `xs.upper rfl`. `class ArrayType` has two new fields, `copyRange` and
`toArray_copyRange`, without defaults: every `ArrayType` instance outside the repository must provide them.

Added in Phase 2: `Bytes.copyRange` (inline C extern in `ByteRepr/Native.lean`; lemmas
`copyRange_eq_append`, `size_copyRange`, `getElem?_copyRange_add`, `getElem?_copyRange_of_disjoint` in
`ByteRepr/Lemmas.lean`); `Buffer.copyRange` (with `copyRangeBytes` and its read and relation lemmas,
`copyRange_ofByteArray`, `size_copyRange`, `get_copyRange`, `toArray_copyRange`, and the helper
`Buffer.liftSize`); `ArrayType.copyRange`, `ArrayType.toArray_copyRange`, `ArrayType.size_copyRange`,
`ArrayType.get_copyRange`, and for `Array K` `ArrayType.copyRangeLoop` with `size_copyRangeLoop`,
`getElem_copyRangeLoop`, `copyRangeLoop_zero`; `Tensor.loopContiguous` (with `loopContiguousFrom`) and
`Tensor.loopCount` in `Data/Tensor/LoopShape.lean`; the tests `Tests/CopySliceContiguous.lean` and the
new sections of `Tests/Buffer.lean`, `Tests/ArrayType.lean` and `Tests/ForAllNotation.lean`; the
benchmarks `shortRowBenchmark` (`Benchmarks/ShortRowBenchmark.lean`) and `copySliceBenchmark`
(`Benchmarks/CopySliceBenchmark.lean`), `lean_exe` targets in the lakefile.

**State after Phase 2.** Gap 4 and gap 12.3 are closed, the docs are written, and the exit criterion
holds (`lake build NumLeanAll Tests` passes, 3771 jobs, no warning or error lines; both benches have
before/after rounds and checked C). There is no Phase 3 in this plan. Open items, recorded and not
hidden; none blocks the exit criterion:
- `for_all_fast` over `UInt64` with one accumulator is 1.38× (w = 8) and 1.19× (w = 16) its
  reference: a per-row `lean_obj_once` + `lean_nat_dec_lt` size check at the `rowFast64` call site
  (about 4 ns per row), not a range cost.
- `for_all_fast` with an `MProd` state (`acc + ys`, (b)/(f)) is 2.1–2.3× at w = 8: the loop returns a
  boxed result pair (`lean_box_float` + `lean_alloc_ctor`, about 35–40 ns per row). `for_all` with the
  `MProd` state ((d)) is 6.5–7.2× at every w: the boxed state and the boxed `Float` per iteration. The
  bound parameter does not touch either.
- Small contiguous `copySlice` calls (N ≤ 1024) cost about 200–250 ns of layout work per call (shape and
  stride vectors, `loopCount`, two `loopContiguous`) before the `memcpy`; unchanged by this phase.
- The generic docstring of `Data/ByteRepr/Lemmas.lean` does not name `copyRange`.
- `lake exe tests` was reported passing by the steps (s6, s8); the gate rebuilt `lake build NumLeanAll
  Tests` only.

Rules for later plans, settled in this phase:
- A hot loop over a range takes the bound as a parameter (`(upper) (hupper : xs.upper = upper)`), never
  the `Std.Rco` object: the object costs a box and an allocation at entry and a field read per
  iteration. Keep the `_eq_foldl` theorem's right-hand side unchanged.
- Test a run-time-bound loop through a `@[noinline]` function whose bounds are arguments (a closed range
  is constant-folded), and check the generated C by script (assert every quoted line is in the file).
- Benchmarks compare ratios to a hand-written reference row of the same round, from at least two gated
  rounds (a round's clock can move by 2–25%); 4K aliasing between source and destination (the 3 → 5
  offset rows at N = 10⁶ ran 6.0–6.6 ns per element against 0.95–1.10 with the destination at offset
  261) changes a copy's cost by several times, so benchmark copies at an offset that avoids it as well.

### Phase 2 bench: short rows

`Benchmarks/ShortRowBenchmark.lean` (`lake build shortRowBenchmark`), the code as it is before Phase 2
(commit 26e596c plus the bench). The grid is `rows × w` cells of a `Buffer Float` (`rows = 10⁶ / w`,
so 999 936–1 000 000 cells per pass), `w ∈ {8, 16, 128}`; row `r` is the range `r * w ... r * w + w`
built at run time from the pass's `w` argument (no closed range). Variants, all in ns/cell:
(a) `for_all_fast h : i in lo...hi` over `Std.Rco USize`, one `Float` accumulator, `Buffer.uget`
with the bound from `h` and one scalar check per row; (b) the same with a second `Buffer Float`
updated by `uset` next to the accumulator (the `MProd` path; `ys` is loop state, so its index
check is a scalar test per cell, in the variant and in the reference); (c)/(d) the bodies of (a)/(b)
under `for_all`; (e)/(f) the bodies of (a)/(b) under `for_all_fast` over `Std.Rco UInt64`
(`uget` at `i.toUSize`). "ref" is the hand-written tail-recursive loop with `upper : USize` as a
parameter (LeanAMR's `Flat.loop`) with the body of (a) (for a, c, e) or of (b) (for b, d, f); the
(b)-type rows return only the buffer and store the row sum in `ys[lo]`, so no row allocates a
result pair. Each trial times the variant and its reference once alternately (the `timePair` scheme
of `ForAllBenchmark`, the order flipping per trial), 16 trials (the default), best of the trials;
every result is consumed (the checksum column is the sum of all passes of the variant and its
reference; it is the same for every variant of a kind, so the variants and the references compute
the same sums).

Command (i7-1280P, P-core thread 11), run with no arguments (default: 16 trials, `w = 8 16 128`;
arguments `[trials [w …]]`):
`LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/shortRowBenchmark`.
Both rounds ran the same binary (md5 `3e3061c5…`) built from the final bench source
(`lake build shortRowBenchmark`, then `lake build NumLeanAll Tests`; the C quoted below is that
build's `.lake/build/ir/Benchmarks/ShortRowBenchmark.c`, md5 `3a9eefd7…`).
Machine state: each run started only when load1 < 6 and CPUs 10 and 11 were both ≤ 5% busy over 3 s
(`/proc/stat`), timed with `/usr/bin/time`: before 1: load1 3.36, CPU 10 4%, CPU 11 0%, wall 3.79 s,
user 3.77 s; before 2: load1 3.24, CPU 10 5%, CPU 11 0%, wall 3.43 s, user 3.40 s (wall = user:
no suspend; the gate opened at the 16th and 20th three-second probe, CPU 10 being 25–30% busy with
other workflows in between, CPU 11 0%).

| variant | w | before 1 | before 2 | ref 1 | ref 2 | ratio 1 | ratio 2 | after 1 | after 2 | ref after 1 | ref after 2 | ratio after 1 | ratio after 2 | after/before 1 | after/before 2 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| (a) for_all_fast USize, 1 acc | 8 | 6.43 | 5.46 | 1.44 | 1.23 | 4.47 | 4.44 | 1.40 | 1.34 | 1.43 | 1.34 | 0.98 | 1.00 | 0.22 | 0.23 |
| (c) for_all USize, 1 acc | 8 | 6.58 | 4.96 | 1.44 | 1.06 | 4.57 | 4.68 | 1.44 | 1.34 | 1.44 | 1.34 | 1.00 | 1.00 | 0.22 | 0.21 |
| (e) for_all_fast UInt64, 1 acc | 8 | 6.93 | 6.08 | 1.44 | 1.26 | 4.81 | 4.83 | 1.99 | 1.85 | 1.44 | 1.34 | 1.38 | 1.38 | 0.29 | 0.29 |
| (b) for_all_fast USize, acc + ys | 8 | 13.72 | 12.19 | 4.16 | 3.48 | 3.30 | 3.50 | 8.47 | 7.80 | 4.02 | 3.73 | 2.11 | 2.09 | 0.64 | 0.60 |
| (d) for_all USize, acc + ys | 8 | 33.29 | 30.44 | 4.14 | 3.71 | 8.04 | 8.20 | 24.11 | 24.10 | 3.74 | 3.68 | 6.45 | 6.55 | 0.80 | 0.80 |
| (f) for_all_fast UInt64, acc + ys | 8 | 13.74 | 12.42 | 4.00 | 3.46 | 3.44 | 3.59 | 8.67 | 8.61 | 3.74 | 3.74 | 2.32 | 2.30 | 0.67 | 0.64 |
| (a) for_all_fast USize, 1 acc | 16 | 3.35 | 3.13 | 1.44 | 1.34 | 2.33 | 2.34 | 1.34 | 1.34 | 1.34 | 1.34 | 1.00 | 1.00 | 0.43 | 0.43 |
| (c) for_all USize, 1 acc | 16 | 3.55 | 3.30 | 1.44 | 1.34 | 2.47 | 2.46 | 1.34 | 1.34 | 1.34 | 1.34 | 1.00 | 1.00 | 0.40 | 0.41 |
| (e) for_all_fast UInt64, 1 acc | 16 | 3.73 | 3.44 | 1.44 | 1.34 | 2.59 | 2.57 | 1.59 | 1.59 | 1.34 | 1.34 | 1.19 | 1.19 | 0.46 | 0.46 |
| (b) for_all_fast USize, acc + ys | 16 | 7.88 | 6.80 | 3.26 | 2.86 | 2.42 | 2.38 | 4.76 | 5.31 | 2.98 | 3.22 | 1.60 | 1.65 | 0.66 | 0.69 |
| (d) for_all USize, acc + ys | 16 | 25.92 | 23.53 | 3.22 | 2.71 | 8.05 | 8.68 | 20.20 | 20.78 | 2.89 | 3.00 | 6.99 | 6.93 | 0.87 | 0.80 |
| (f) for_all_fast UInt64, acc + ys | 16 | 7.91 | 6.84 | 3.22 | 2.90 | 2.46 | 2.36 | 5.05 | 5.65 | 2.90 | 3.13 | 1.74 | 1.81 | 0.71 | 0.76 |
| (a) for_all_fast USize, 1 acc | 128 | 1.53 | 1.50 | 1.44 | 1.39 | 1.06 | 1.08 | 1.34 | 1.44 | 1.28 | 1.44 | 1.05 | 1.00 | 0.99 | 0.93 |
| (c) for_all USize, 1 acc | 128 | 1.53 | 1.42 | 1.44 | 1.34 | 1.06 | 1.06 | 1.26 | 1.37 | 1.26 | 1.44 | 1.00 | 0.95 | 0.94 | 0.90 |
| (e) for_all_fast UInt64, 1 acc | 128 | 1.52 | 1.41 | 1.44 | 1.34 | 1.06 | 1.05 | 1.29 | 1.37 | 1.26 | 1.34 | 1.02 | 1.02 | 0.97 | 0.97 |
| (b) for_all_fast USize, acc + ys | 128 | 3.65 | 3.12 | 2.71 | 2.30 | 1.35 | 1.36 | 2.44 | 2.63 | 2.17 | 2.32 | 1.12 | 1.13 | 0.83 | 0.83 |
| (d) for_all USize, acc + ys | 128 | 18.88 | 17.19 | 2.52 | 2.30 | 7.49 | 7.47 | 16.29 | 16.58 | 2.30 | 2.31 | 7.08 | 7.18 | 0.95 | 0.96 |
| (f) for_all_fast UInt64, acc + ys | 128 | 3.33 | 3.08 | 2.49 | 2.30 | 1.34 | 1.34 | 2.66 | 2.65 | 2.25 | 2.29 | 1.18 | 1.16 | 0.88 | 0.86 |

"ratio" is the variant over its own reference in the same round.

Reading the "before" columns: the reference rows are bounded by the `fadd` latency of the single
accumulator (1.06–1.44 ns per cell; the (b)-type reference is 2.3–4.2 because of the per-cell `ys`
test and store). The clock of round 2 was 2–25% faster than that of round 1 (every row, the
references included, is lower in round 2), so compare the ratios: they agree within 0.02 at
`w = 128`, within 0.1 at `w = 16` except (d) (8.05 / 8.68), and within 0.16 at `w = 8`. The loops lose to the reference by
the per-row cost, the entry (range allocation, boxing of two bounds, the row's scalar check) and
the per-iteration reload of `upper`: 4.4–4.8× at `w = 8`, 2.3–2.6× at `w = 16` and 1.05–1.08× at
`w = 128` for (a), (c), (e); the `MProd` path (b), (f) is 3.3–3.6× / 2.4× / 1.35×. `for_all` over
the `MProd` state (d) is 7.5–8.7× the reference at every `w`: the generic `foldRcoNativeLoop` keeps
the state as a boxed `MProd` and boxes the `Float` on every iteration (below), a cost per cell, not
per row, so it does not shrink with `w`.

C of the loops *before* Phase 2 (`.lake/build/ir/Benchmarks/ShortRowBenchmark.c` of the build above; the
lines are quoted verbatim, `...` marks omitted lines of the same function). The loop specialised on
the `for_all_fast` body of (a) reads `upper` out of the range object on every iteration:

```c
LEAN_EXPORT double lp_NumLean_NumLean_Meta_ForAll_forAllInRcoNativeLoop___at___00Benchmarks_ShortRowBenchmark_rowFast_spec__0___redArg(lean_object* v_xs_63_, lean_object* v_xs_64_, size_t v_i_65_, double v_acc_66_){
v_upper_67_ = lean_ctor_get(v_xs_64_, 1);
v___x_68_ = lean_unbox_usize(v_upper_67_);
v___x_69_ = lean_usize_dec_lt(v_i_65_, v___x_68_);
...
v___x_74_ = ({ double v_; __builtin_memcpy(&v_, lean_sarray_cptr(v_xs_63_) + (v___x_73_), 8); v_; });
v_acc_75_ = lean_float_add(v_acc_66_, v___x_74_);
goto _start;
```

and the call site (`rowFast`, once per row) boxes both bounds into the range object and frees it
after the loop:

```c
v___x_94_ = lean_box_usize(v_lo_86_);
v___x_95_ = lean_box_usize(v_hi_87_);
v___x_96_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_96_, 0, v___x_94_);
lean_ctor_set(v___x_96_, 1, v___x_95_);
v___x_97_ = lp_NumLean_NumLean_Meta_ForAll_forAllInRcoNativeLoop___at___00Benchmarks_ShortRowBenchmark_rowFast_spec__0___redArg(v_xs_85_, v___x_96_, v_lo_86_, v_acc0_88_);
lean_dec_ref_known(v___x_96_, 2);
```

(`lean_box_usize` and `lean_box_uint64` are themselves `lean_alloc_ctor(0, 0, 8)` objects in
`lean.h`, so a loop entry makes three allocations and three frees.) `for_all` (c) is the same
with the loop `foldRcoNativeLoop___at___00Benchmarks_ShortRowBenchmark_rowAll_spec__0___redArg`:

```c
LEAN_EXPORT double lp_NumLean_NumLean_foldRcoNativeLoop___at___00Benchmarks_ShortRowBenchmark_rowAll_spec__0___redArg(lean_object* v_xs_237_, lean_object* v_xs_238_, size_t v_i_239_, double v_acc_240_){
v_upper_241_ = lean_ctor_get(v_xs_238_, 1);
v___x_242_ = lean_unbox_usize(v_upper_241_);
v___x_243_ = lean_usize_dec_lt(v_i_239_, v___x_242_);
```

```c
v___x_268_ = lean_box_usize(v_lo_260_);
v___x_269_ = lean_box_usize(v_hi_261_);
v___x_270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_270_, 0, v___x_268_);
lean_ctor_set(v___x_270_, 1, v___x_269_);
v___x_271_ = lp_NumLean_NumLean_foldRcoNativeLoop___at___00Benchmarks_ShortRowBenchmark_rowAll_spec__0___redArg(v_xs_259_, v___x_270_, v_lo_260_, v_acc0_262_);
lean_dec_ref_known(v___x_270_, 2);
```

The `UInt64` loops (e) read `upper` with `lean_unbox_uint64` and build the range with
`lean_box_uint64`:

```c
LEAN_EXPORT double lp_NumLean_NumLean_Meta_ForAll_forAllInRcoNativeLoop___at___00Benchmarks_ShortRowBenchmark_rowFast64_spec__0___redArg(lean_object* v_xs_385_, lean_object* v_xs_386_, uint64_t v_i_387_, double v_acc_388_){
v_upper_389_ = lean_ctor_get(v_xs_386_, 1);
v___x_390_ = lean_unbox_uint64(v_upper_389_);
v___x_391_ = lean_uint64_dec_lt(v_i_387_, v___x_390_);
```

```c
v___x_422_ = lean_box_uint64(v_lo_412_);
v___x_423_ = lean_box_uint64(v_hi_413_);
v___x_424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_424_, 0, v___x_422_);
lean_ctor_set(v___x_424_, 1, v___x_423_);
v___x_425_ = lp_NumLean_NumLean_Meta_ForAll_forAllInRcoNativeLoop___at___00Benchmarks_ShortRowBenchmark_rowFast64_spec__0___redArg(v_xs_411_, v___x_424_, v_lo_412_, v_acc0_414_);
lean_dec_ref_known(v___x_424_, 2);
```

The `MProd` loop of (b) reads `upper` the same way on every iteration, returns the final state
in a fresh `MProd` (a `lean_box_float` and a pair) and `rowFastB` builds the range as above and
takes the result apart again:

```c
LEAN_EXPORT lean_object* lp_NumLean_NumLean_Meta_ForAll_forAllInRcoNativeMProd2Loop___at___00Benchmarks_ShortRowBenchmark_rowFastB_spec__1___redArg(lean_object* v_xs_149_, lean_object* v_xs_150_, size_t v_i_151_, double v_b_152_, lean_object* v_g_153_){
v_upper_160_ = lean_ctor_get(v_xs_150_, 1);
v___x_161_ = lean_unbox_usize(v_upper_160_);
v___x_162_ = lean_usize_dec_lt(v_i_151_, v___x_161_);
v___x_166_ = lean_box_float(v_b_152_);
lean_ctor_set(v___x_164_, 1, v_g_153_);
...
v___x_207_ = lean_box_usize(v_lo_194_);
v___x_208_ = lean_box_usize(v_hi_195_);
v___x_209_ = lean_alloc_ctor(0, 2, 0);
v___x_210_ = lp_NumLean_NumLean_Meta_ForAll_forAllInRcoNativeMProd2Loop___at___00Benchmarks_ShortRowBenchmark_rowFastB_spec__1___redArg(v_xs_192_, v___x_209_, v_lo_194_, v_acc_201_, v_ys0_193_);
v_fst_211_ = lean_ctor_get(v___x_210_, 0);
lean_inc(v_fst_211_);
v_snd_212_ = lean_ctor_get(v___x_210_, 1);
lean_inc(v_snd_212_);
v___x_213_ = lean_unbox_float(v_fst_211_);
```

The `for_all` loop of (d) carries the state as a boxed pair through every iteration (a
`lean_unbox_float` and a `lean_box_float` per cell):

```c
LEAN_EXPORT lean_object* lp_NumLean_NumLean_foldRcoNativeLoop___at___00Benchmarks_ShortRowBenchmark_rowAllB_spec__0___redArg(lean_object* v_xs_296_, lean_object* v_xs_297_, size_t v_i_298_, lean_object* v_acc_299_){
v_upper_300_ = lean_ctor_get(v_xs_297_, 1);
v___x_301_ = lean_unbox_usize(v_upper_300_);
v___x_302_ = lean_usize_dec_lt(v_i_298_, v___x_301_);
...
v_fst_303_ = lean_ctor_get(v_acc_299_, 0);
v_snd_304_ = lean_ctor_get(v_acc_299_, 1);
v___x_313_ = lean_unbox_float(v_fst_303_);
v_acc_314_ = lean_float_add(v___x_313_, v_x_312_);
v___x_320_ = lean_box_float(v_acc_314_);
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 2, 0);
```

The reference loop has no object, no `lean_ctor_get`, no box and no allocation:

```c
LEAN_EXPORT double lp_NumLean_Benchmarks_ShortRowBenchmark_refLoop___redArg(lean_object* v_xs_541_, size_t v_upper_542_, size_t v_i_543_, double v_acc_544_){
v___x_545_ = lean_usize_dec_lt(v_i_543_, v_upper_542_);
v___x_550_ = ({ double v_; __builtin_memcpy(&v_, lean_sarray_cptr(v_xs_541_) + (v___x_549_), 8); v_; });
v___x_551_ = lean_float_add(v_acc_544_, v___x_550_);
```

`lean_apply_*` appears in the generated file only in the generic `sweep*` functions (never
called) and in the `timePair` closures (once per pass); the passes call `rowFast` etc. directly
through the specialised `sweep*___at___…` loops.

#### After (s2, s3)

`lake build shortRowBenchmark` on the code after s2 and s3, the bench source unchanged (binary md5
`a11333a2…`, `.lake/build/ir/Benchmarks/ShortRowBenchmark.c` md5 `5cfc9bca…`); the same command, no
arguments (16 trials, `w = 8 16 128`), the same gate (load1 < 6, CPUs 10 and 11 both ≤ 5% busy over
3 s), `/usr/bin/time`. After 1: load1 2.04, CPU 10 5%, CPU 11 0%, wall 2.71 s, user 2.68 s; after 2:
load1 2.92, CPU 10 4%, CPU 11 0%, wall 2.83 s, user 2.80 s (wall = user in both). Both gates opened at
the first probe. The "ratio after" columns are the variant over its own reference of the same round;
"after/before" is `ratio after / ratio before` of the same round (each row normalised by its paired
reference, so the clock differences between rounds drop out). The checksums of the variants and
their references agree in both rounds, as before.

Reading the "after" columns:

- **(a), (c), (e) at `w = 8` and `16`.** (a) and (c) are at their reference (ratio 0.98–1.00): 1.34–1.44
  ns/cell, the `fadd` latency of the single accumulator, down from 6.4 / 5.5 (a) and 6.6 / 5.0 (c)
  at `w = 8` and from 3.4 / 3.1 and 3.6 / 3.3 at `w = 16` (after/before 0.21–0.23 and 0.40–0.43). At
  `w = 128` all three are within 5% of the reference (0.95–1.05; before 1.05–1.08).
- **Cost per cell against LeanAMR's ~2 ns/cell gap.** The gap is the variant minus its reference. For
  `for_all_fast` over `USize` with one accumulator (a) the gap is −0.03 / 0.00 ns/cell at `w = 8` (before
  5.0 / 4.2) and 0.00 / 0.00 at `w = 16` (before 1.9 / 1.8): the whole ~2 ns/cell of LeanAMR's 8–16 cell
  rows is gone. The cost per cell itself is 1.40 / 1.34 at `w = 8` and 1.34 / 1.34 at `w = 16`, below
  the ~2 ns/cell gap. `for_all` (c) is the same: gap 0.00 at both widths.
- **(e), the `UInt64` loop.** 1.38 × the reference at `w = 8` (gap 0.55 / 0.51 ns/cell) and 1.19 ×
  at `w = 16` (0.25 / 0.25); 1.02 at `w = 128`. More than 10% above the reference, so the cause, from the
  C: the per-iteration loop is as tight as (a)'s (`lean_uint64_dec_lt`, `lean_uint64_to_usize` is a
  no-op cast, no object), the difference is per row, at the call site. `rowFast64` has an extra
  `lean_obj_once` and `lean_nat_dec_lt` on the buffer size: `uget` at `i.toUSize` needs a proof that
  the `UInt64` index fits, which the row check turns into a second `Nat` comparison against 2⁶⁴ (the
  quoted lines), on top of the `lean_uint64_to_nat`/`lean_nat_dec_le` that (a) also does. That is
  ~0.5 / ~0.25 ns/cell × 8 / 16 cells = ~4 ns per row, constant in `w`, matching the table (0.03 ns/cell at `w = 128`). No
  range, no box, no allocation is involved.
- **(b), (f).** 2.1–2.3 × the reference at `w = 8`, 1.6–1.8 × at `w = 16`, 1.12–1.18 × at `w = 128`
  (before 3.3–3.6, 2.4 and 1.35: after/before 0.60–0.67, 0.66–0.76, 0.83–0.88). The `MProd` loop
  still returns its final state as a fresh pair with a boxed `Float` (`lean_box_float` and
  `lean_alloc_ctor` at the loop *exit*, not the entry) and `rowFastB` takes it apart again with two
  `lean_ctor_get`, `lean_inc`s and a `lean_unbox_float`; the reference returns only the buffer.
  That is a cost per row, not per cell: the gap is 4.1–4.9 ns/cell at `w = 8`, 1.8–2.5 at `w = 16`
  and 0.3–0.4 at `w = 128`, i.e. ~35–40 ns per row in each case. It is not a range allocation and not
  a per-iteration cost; it is the result pair of the `MProd` path, which s2 did not change.
- **(d), `for_all` with the state `acc + ys`.** 6.5–7.2 × the reference at every `w` (before 7.5–8.7;
  after/before 0.80–0.96). Unchanged in kind: the loop keeps the state as a boxed `MProd` and
  does a `lean_unbox_float`, a `lean_box_float` and a pair reuse on every iteration (quoted below), a
  per-cell cost that the bound parameter does not touch (gap 14–20 ns/cell at every `w`).

C of the loops after the change (`.lake/build/ir/Benchmarks/ShortRowBenchmark.c` of the build above;
lines quoted verbatim, checked against the file by a script). The `for_all_fast` loop of (a): `upper`
is a `size_t` parameter, there is no `lean_ctor_get` and the test is a register compare:

```c
LEAN_EXPORT double lp_NumLean_NumLean_Meta_ForAll_forAllInRcoNativeLoop___at___00Benchmarks_ShortRowBenchmark_rowFast_spec__0___redArg(lean_object* v_xs_63_, size_t v_upper_64_, size_t v_i_65_, double v_acc_66_){
v___x_67_ = lean_usize_dec_lt(v_i_65_, v_upper_64_);
v_acc_73_ = lean_float_add(v_acc_66_, v___x_72_);
```

its call site (`rowFast`) passes `v_hi_86_` directly: no `lean_box_usize`, no `lean_alloc_ctor`, no range:

```c
LEAN_EXPORT double lp_NumLean_Benchmarks_ShortRowBenchmark_rowFast(lean_object* v_xs_84_, size_t v_lo_85_, size_t v_hi_86_, double v_acc0_87_){
v___x_93_ = lp_NumLean_NumLean_Meta_ForAll_forAllInRcoNativeLoop___at___00Benchmarks_ShortRowBenchmark_rowFast_spec__0___redArg(v_xs_84_, v_hi_86_, v_lo_85_, v_acc0_87_);
```

`for_all` (c), loop and call site (the same):

```c
LEAN_EXPORT double lp_NumLean_NumLean_foldRcoNativeLoop___at___00Benchmarks_ShortRowBenchmark_rowAll_spec__0___redArg(lean_object* v_xs_231_, size_t v_upper_232_, size_t v_i_233_, double v_acc_234_){
v___x_235_ = lean_usize_dec_lt(v_i_233_, v_upper_232_);
v_acc_241_ = lean_float_add(v_acc_234_, v___x_240_);
```

```c
LEAN_EXPORT double lp_NumLean_Benchmarks_ShortRowBenchmark_rowAll(lean_object* v_xs_252_, size_t v_lo_253_, size_t v_hi_254_, double v_acc0_255_){
v___x_261_ = lp_NumLean_NumLean_foldRcoNativeLoop___at___00Benchmarks_ShortRowBenchmark_rowAll_spec__0___redArg(v_xs_252_, v_hi_254_, v_lo_253_, v_acc0_255_);
```

(e), the `UInt64` loop with an unboxed `uint64_t` bound, and the call site with the extra size check
that costs the per-row time (`lean_obj_once` / `lean_nat_dec_lt`):

```c
LEAN_EXPORT double lp_NumLean_NumLean_Meta_ForAll_forAllInRcoNativeLoop___at___00Benchmarks_ShortRowBenchmark_rowFast64_spec__0___redArg(lean_object* v_xs_381_, uint64_t v_upper_382_, uint64_t v_i_383_, double v_acc_384_){
v___x_385_ = lean_uint64_dec_lt(v_i_383_, v_upper_382_);
v_acc_392_ = lean_float_add(v_acc_384_, v___x_391_);
```

```c
LEAN_EXPORT double lp_NumLean_Benchmarks_ShortRowBenchmark_rowFast64(lean_object* v_xs_406_, uint64_t v_lo_407_, uint64_t v_hi_408_, double v_acc0_409_){
v___x_410_ = lean_uint64_to_nat(v_hi_408_);
v___x_415_ = lean_obj_once(&lp_NumLean_Benchmarks_ShortRowBenchmark_rowFast64___closed__0, &lp_NumLean_Benchmarks_ShortRowBenchmark_rowFast64___closed__0_once, _init_lp_NumLean_Benchmarks_ShortRowBenchmark_rowFast64___closed__0);
v___x_416_ = lean_nat_dec_lt(v___x_413_, v___x_415_);
v___x_417_ = lp_NumLean_NumLean_Meta_ForAll_forAllInRcoNativeLoop___at___00Benchmarks_ShortRowBenchmark_rowFast64_spec__0___redArg(v_xs_406_, v_hi_408_, v_lo_407_, v_acc0_409_);
```

(b), the `MProd` loop: `upper` is a `size_t` and the test is a register compare; the allocation
(`lean_box_float`, `lean_alloc_ctor`) is the result pair at the exit of the loop, and the caller
unpacks it:

```c
LEAN_EXPORT lean_object* lp_NumLean_NumLean_Meta_ForAll_forAllInRcoNativeMProd2Loop___at___00Benchmarks_ShortRowBenchmark_rowFastB_spec__1___redArg(lean_object* v_xs_150_, size_t v_upper_151_, size_t v_i_152_, double v_b_153_, lean_object* v_g_154_){
v___x_161_ = lean_usize_dec_lt(v_i_152_, v_upper_151_);
v___x_162_ = lean_box_float(v_b_153_);
v___x_163_ = lean_alloc_ctor(0, 2, 0);
```

```c
LEAN_EXPORT lean_object* lp_NumLean_Benchmarks_ShortRowBenchmark_rowFastB(lean_object* v_xs_184_, lean_object* v_ys0_185_, size_t v_lo_186_, size_t v_hi_187_){
v___x_199_ = lp_NumLean_NumLean_Meta_ForAll_forAllInRcoNativeMProd2Loop___at___00Benchmarks_ShortRowBenchmark_rowFastB_spec__1___redArg(v_xs_184_, v_hi_187_, v_lo_186_, v_acc_193_, v_ys0_185_);
v_fst_200_ = lean_ctor_get(v___x_199_, 0);
v___x_202_ = lean_unbox_float(v_fst_200_);
```

(d), the `for_all` loop of the `MProd` state: the bound is unboxed, the state is still a boxed pair
per iteration:

```c
LEAN_EXPORT lean_object* lp_NumLean_NumLean_foldRcoNativeLoop___at___00Benchmarks_ShortRowBenchmark_rowAllB_spec__0___redArg(lean_object* v_xs_291_, size_t v_upper_292_, size_t v_i_293_, lean_object* v_acc_294_){
v___x_295_ = lean_usize_dec_lt(v_i_293_, v_upper_292_);
v_fst_296_ = lean_ctor_get(v_acc_294_, 0);
v___x_306_ = lean_unbox_float(v_fst_296_);
v___x_313_ = lean_box_float(v_acc_307_);
v_reuseFailAlloc_317_ = lean_alloc_ctor(0, 2, 0);
```

None of the loops contains `lean_ctor_get` of a range (the `lean_ctor_get`s above are on the state
pair), and `lean_box_usize` / `lean_box_uint64` occur in the file only in the generic `sweepSum`, `sweepSum64`, `sweepBuf` and `sweepBuf64` (the never-called, unspecialised versions: they box `lo`, `hi` to call the row closure by `lean_apply_4`); the `rowFast`, `rowAll`, `rowFast64`, `rowFastB` and `rowAllB` call sites contain no `lean_alloc_ctor` for a range: the only allocation at a loop entry or exit is the result pair of the `MProd` path. The non-`redArg` wrappers still list `xs` and `hupper` (`lean_object*`), but nothing calls them. No code was changed in this step.


### Phase 2 bench: contiguous copySlice

`Benchmarks/CopySliceBenchmark.lean` (`lake build copySliceBenchmark`), the code as it is before the
`memcpy` path (commit 9067ada plus the bench). `TensorType.copySlice` of `Float^[n]`
(`Buffer Float`) at `N ∈ {8, 64, 1024, 65536, 10⁶}` elements (`8N` bytes); source and destination are
tensors of `N + 272` elements (the strided source of `2N + 16`). Rows: `contiguous 1D` is
`Layout.contiguous1D` at source offset 3 and destination offset 5, shape `h(N)`; `contiguous 2D` is
whole rows of the row-major shape `h(N/8, 8)` (a contiguous block through a rank-2 map,
`FinHTupleMap.contiguous1D … |>.comp rowMajorMap`), same offsets; `strided (src stride 2)` is
`strided1D 3 2` into the contiguous destination (the general path, which must stay unchanged);
`contiguous 1D, dst 261` and `contiguous 2D, dst 261` are the same copies with the destination at
offset 261 (explained below); the reference is core `ByteArray.copySlice` of the same `8N` bytes
between two raw byte arrays at the same byte offsets (the `memcpy` floor). The destination is
threaded through the repetitions (`dst := copySlice src srcMap dst dstMap …`), so the copy is in
place, and two entries of the final destination go into the checksum. Each trial times `reps ≈
4·10⁶ / N` (at least 4) repetitions of the row and of the reference alternately (the order flipping
per trial, the `timePair` scheme of `ForAllBenchmark`); 16 trials (the default), best of the trials,
ns per element and ns per call (`ns/call = ns/el · N`). "b1"/"b2" are the two rounds before, "a1"/"a2"
the two rounds after (empty).

Command (i7-1280P, P-core thread 11), no arguments (default 16 trials, `rows = 1 8 128 8192 125000`,
`N = 8 · rows`; arguments `[trials [rows …]]`):
`LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/copySliceBenchmark`.
Both rounds ran the same binary (md5 `31207c55…`) built from the final bench source
(`lake build copySliceBenchmark`, then `lake build NumLeanAll Tests`; the C quoted below is that
build's `.lake/build/ir/Benchmarks/CopySliceBenchmark.c`, md5 `fb125f91…`). Machine state: each
run started only when load1 < 6 and CPUs 10 and 11 were both ≤ 5% busy over 3 s (`/proc/stat`),
timed with `/usr/bin/time`: before 1: load1 3.29, CPU 10 5%, CPU 11 0%, wall 20.03 s, user 19.98 s;
before 2: load1 1.29, CPU 10 5%, CPU 11 0%, wall 18.88 s, user 18.84 s (wall = user: no suspend; the
gate opened at the 305th and the 49th three-second probe, CPU 10 being 12–30% busy with other
workflows in between, CPU 11 0–5%).

| row | N | ns/el b1 | b2 | a1 | a2 | ns/call b1 | b2 | a1 | a2 | ref ns/el b1 | b2 | a1 | a2 | ref ns/call b1 | b2 | a1 | a2 | ratio b1 | b2 | a1 | a2 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| contiguous 1D | 8 | 22.21 | 27.31 | 29.91 | 31.20 | 177.71 | 218.49 | 239.29 | 249.62 | 1.11 | 1.42 | 1.34 | 1.35 | 8.87 | 11.39 | 10.68 | 10.78 | 20.02 | 19.18 | 22.40 | 23.15 |
| contiguous 2D | 8 | 53.54 | 50.15 | 53.77 | 55.82 | 428.29 | 401.23 | 430.16 | 446.54 | 1.11 | 1.07 | 1.08 | 1.13 | 8.91 | 8.54 | 8.63 | 9.07 | 48.06 | 46.99 | 49.83 | 49.22 |
| strided (src stride 2) | 8 | 29.61 | 23.68 | 25.53 | 25.43 | 236.87 | 189.43 | 204.23 | 203.44 | 1.42 | 1.13 | 1.09 | 1.09 | 11.40 | 9.06 | 8.74 | 8.70 | 20.78 | 20.92 | 23.37 | 23.40 |
| contiguous 1D, dst 261 | 8 | 28.93 | 23.29 | 24.78 | 24.94 | 231.42 | 186.35 | 198.21 | 199.49 | 1.43 | 1.09 | 1.08 | 1.08 | 11.40 | 8.74 | 8.67 | 8.62 | 20.30 | 21.32 | 22.86 | 23.15 |
| contiguous 2D, dst 261 | 8 | 64.22 | 54.17 | 54.29 | 54.73 | 513.73 | 433.39 | 434.29 | 437.85 | 1.34 | 1.10 | 1.08 | 1.18 | 10.69 | 8.80 | 8.67 | 9.43 | 48.07 | 49.26 | 50.09 | 46.42 |
| contiguous 1D | 64 | 4.86 | 4.82 | 4.05 | 3.19 | 311.18 | 308.19 | 259.50 | 204.43 | 0.30 | 0.29 | 0.29 | 0.25 | 19.46 | 18.35 | 18.78 | 15.68 | 15.99 | 16.79 | 13.82 | 13.04 |
| contiguous 2D | 64 | 10.26 | 10.01 | 8.55 | 6.79 | 656.47 | 640.43 | 547.47 | 434.51 | 0.29 | 0.29 | 0.28 | 0.24 | 18.78 | 18.77 | 18.22 | 15.34 | 34.95 | 34.11 | 30.05 | 28.32 |
| strided (src stride 2) | 64 | 4.84 | 4.85 | 5.10 | 4.18 | 309.86 | 310.21 | 326.09 | 267.31 | 0.29 | 0.29 | 0.28 | 0.24 | 18.80 | 18.77 | 17.69 | 15.33 | 16.49 | 16.52 | 18.43 | 17.43 |
| contiguous 1D, dst 261 | 64 | 4.92 | 4.91 | 3.88 | 3.23 | 315.19 | 314.25 | 248.54 | 206.47 | 0.30 | 0.29 | 0.28 | 0.24 | 19.01 | 18.77 | 18.15 | 15.38 | 16.58 | 16.74 | 13.69 | 13.42 |
| contiguous 2D, dst 261 | 64 | 10.48 | 10.56 | 8.51 | 8.53 | 670.95 | 675.91 | 544.50 | 546.22 | 0.29 | 0.29 | 0.29 | 0.32 | 18.82 | 18.79 | 18.78 | 20.24 | 35.66 | 35.98 | 28.99 | 26.99 |
| contiguous 1D | 1024 | 1.11 | 1.10 | 0.37 | 0.39 | 1134.22 | 1123.26 | 378.87 | 396.42 | 0.17 | 0.17 | 0.17 | 0.19 | 171.64 | 171.89 | 171.72 | 195.83 | 6.61 | 6.53 | 2.21 | 2.02 |
| contiguous 2D | 1024 | 2.44 | 2.42 | 0.67 | 0.68 | 2496.81 | 2474.77 | 684.68 | 700.48 | 0.17 | 0.17 | 0.17 | 0.19 | 171.81 | 170.83 | 171.78 | 195.93 | 14.53 | 14.49 | 3.99 | 3.58 |
| strided (src stride 2) | 1024 | 1.11 | 1.08 | 1.13 | 1.11 | 1133.81 | 1105.23 | 1155.53 | 1141.35 | 0.17 | 0.17 | 0.17 | 0.18 | 171.82 | 171.02 | 171.54 | 183.73 | 6.60 | 6.46 | 6.74 | 6.21 |
| contiguous 1D, dst 261 | 1024 | 1.12 | 1.08 | 0.36 | 0.38 | 1146.35 | 1106.78 | 370.46 | 387.28 | 0.16 | 0.15 | 0.16 | 0.18 | 167.73 | 157.69 | 167.80 | 188.94 | 6.83 | 7.02 | 2.21 | 2.05 |
| contiguous 2D, dst 261 | 1024 | 2.43 | 2.32 | 0.65 | 0.66 | 2492.93 | 2379.90 | 669.14 | 678.92 | 0.16 | 0.16 | 0.16 | 0.18 | 167.79 | 166.87 | 160.17 | 189.19 | 14.86 | 14.26 | 4.18 | 3.59 |
| contiguous 1D | 65536 | 0.89 | 0.81 | 0.38 | 0.41 | 58611.56 | 53139.97 | 24885.70 | 26755.48 | 0.40 | 0.38 | 0.38 | 0.40 | 26513.49 | 24933.39 | 24712.64 | 26505.80 | 2.21 | 2.13 | 1.01 | 1.01 |
| contiguous 2D | 65536 | 2.12 | 1.94 | 0.38 | 0.41 | 139248.38 | 127314.98 | 25179.93 | 26987.51 | 0.43 | 0.40 | 0.38 | 0.40 | 28170.36 | 26259.48 | 24690.72 | 26503.39 | 4.94 | 4.85 | 1.02 | 1.02 |
| strided (src stride 2) | 65536 | 1.14 | 1.07 | 1.07 | 1.10 | 74914.11 | 70075.36 | 70043.49 | 71781.72 | 0.42 | 0.40 | 0.40 | 0.40 | 27238.34 | 26252.05 | 26336.23 | 26475.82 | 2.75 | 2.67 | 2.66 | 2.71 |
| contiguous 1D, dst 261 | 65536 | 0.91 | 0.84 | 0.45 | 0.44 | 59491.23 | 54963.84 | 29528.74 | 29162.61 | 0.42 | 0.39 | 0.39 | 0.39 | 27275.03 | 25447.61 | 25469.54 | 25545.00 | 2.18 | 2.16 | 1.16 | 1.14 |
| contiguous 2D, dst 261 | 65536 | 1.95 | 1.88 | 0.38 | 0.40 | 127705.92 | 123021.28 | 24681.84 | 26139.00 | 0.39 | 0.39 | 0.38 | 0.39 | 25476.41 | 25430.80 | 24873.43 | 25533.20 | 5.01 | 4.84 | 0.99 | 1.02 |
| contiguous 1D | 1000000 | 6.48 | 6.01 | 1.67 | 1.68 | 6480508.75 | 6013615.25 | 1671342.25 | 1679607.00 | 1.80 | 1.68 | 1.64 | 1.68 | 1803501.25 | 1675615.75 | 1644478.50 | 1676310.50 | 3.59 | 3.59 | 1.02 | 1.00 |
| contiguous 2D | 1000000 | 6.58 | 6.07 | 1.64 | 1.68 | 6576352.25 | 6068640.25 | 1643147.00 | 1675352.75 | 1.78 | 1.68 | 1.61 | 1.64 | 1777046.25 | 1676438.00 | 1606663.25 | 1635360.50 | 3.70 | 3.62 | 1.02 | 1.02 |
| strided (src stride 2) | 1000000 | 1.71 | 1.63 | 1.29 | 1.37 | 1709320.00 | 1626877.75 | 1288925.25 | 1371046.50 | 0.99 | 0.92 | 0.84 | 0.87 | 993385.50 | 917312.50 | 840508.25 | 867859.50 | 1.72 | 1.77 | 1.53 | 1.58 |
| contiguous 1D, dst 261 | 1000000 | 1.10 | 0.95 | 0.87 | 0.85 | 1101466.00 | 954311.75 | 869617.75 | 854036.25 | 0.97 | 0.97 | 0.84 | 0.88 | 972061.75 | 965392.50 | 836631.00 | 879489.75 | 1.13 | 0.99 | 1.04 | 0.97 |
| contiguous 2D, dst 261 | 1000000 | 2.16 | 1.98 | 0.90 | 0.90 | 2164084.75 | 1978631.75 | 899385.50 | 901669.50 | 1.04 | 0.84 | 0.84 | 0.84 | 1037287.75 | 836492.00 | 840231.75 | 841515.00 | 2.09 | 2.37 | 1.07 | 1.07 |

"Normalised after/before" (`ratio a / ratio b` of the same round, i.e. each row over the `ByteArray.copySlice` reference row of its own round; below 1 = closer to the memcpy floor; the last two columns are the raw ns/el a / b):

| row | N | a1/b1 | a2/b2 | ns/el a1/b1 | a2/b2 |
|---|---|---|---|---|---|
| contiguous 1D | 8 | 1.12 | 1.21 | 1.35 | 1.14 |
| contiguous 2D | 8 | 1.04 | 1.05 | 1.00 | 1.11 |
| strided (src stride 2) | 8 | 1.12 | 1.12 | 0.86 | 1.07 |
| contiguous 1D, dst 261 | 8 | 1.13 | 1.09 | 0.86 | 1.07 |
| contiguous 2D, dst 261 | 8 | 1.04 | 0.94 | 0.85 | 1.01 |
| contiguous 1D | 64 | 0.86 | 0.78 | 0.83 | 0.66 |
| contiguous 2D | 64 | 0.86 | 0.83 | 0.83 | 0.68 |
| strided (src stride 2) | 64 | 1.12 | 1.06 | 1.05 | 0.86 |
| contiguous 1D, dst 261 | 64 | 0.83 | 0.80 | 0.79 | 0.66 |
| contiguous 2D, dst 261 | 64 | 0.81 | 0.75 | 0.81 | 0.81 |
| contiguous 1D | 1024 | 0.33 | 0.31 | 0.33 | 0.35 |
| contiguous 2D | 1024 | 0.27 | 0.25 | 0.27 | 0.28 |
| strided (src stride 2) | 1024 | 1.02 | 0.96 | 1.02 | 1.03 |
| contiguous 1D, dst 261 | 1024 | 0.32 | 0.29 | 0.32 | 0.35 |
| contiguous 2D, dst 261 | 1024 | 0.28 | 0.25 | 0.27 | 0.28 |
| contiguous 1D | 65536 | 0.46 | 0.47 | 0.43 | 0.51 |
| contiguous 2D | 65536 | 0.21 | 0.21 | 0.18 | 0.21 |
| strided (src stride 2) | 65536 | 0.97 | 1.01 | 0.94 | 1.03 |
| contiguous 1D, dst 261 | 65536 | 0.53 | 0.53 | 0.49 | 0.52 |
| contiguous 2D, dst 261 | 65536 | 0.20 | 0.21 | 0.19 | 0.21 |
| contiguous 1D | 1000000 | 0.28 | 0.28 | 0.26 | 0.28 |
| contiguous 2D | 1000000 | 0.28 | 0.28 | 0.25 | 0.28 |
| strided (src stride 2) | 1000000 | 0.89 | 0.89 | 0.75 | 0.84 |
| contiguous 1D, dst 261 | 1000000 | 0.92 | 0.98 | 0.79 | 0.89 |
| contiguous 2D, dst 261 | 1000000 | 0.51 | 0.45 | 0.42 | 0.45 |

Reading the "before" columns (the two rounds agree within 14% per cell, within 25% at `N = 8` where
the clock moved; the reference moved by the same amount, so the ratios agree better):
* The per-call cost is a fixed part plus the element loop. At `N = 8` a call (1D and strided rows) is 178–237 ns for
  8 elements (the reference: 9–11 ns), at `N = 64` 308–311 ns, at `N = 1024` 1105–1146 ns, at
  `N = 65536` 53–59 µs: the element loop costs about 0.8–0.9 ns per element (one inline load, one
  `lean_is_exclusive` test and one inline store, a loop-carried chain through `dst`), the fixed part
  about 170–250 ns (the `loopShape`/`loopStrides` vectors of the layouts, see the C). The ratio to
  the `memcpy` floor is 19–21 at `N = 8`, 16–17 at 64, 6.5–6.6 at 1024 and 2.1–2.2 at 65536.
* `contiguous 1D` and `strided (src stride 2)` are the same specialised loop and run at the same
  speed (1.08–1.14 ns/el at 1024 and 65536; the strided one reads every other element of a
  `2N + 16` source). `contiguous 2D` is the same loop called once per row of 8 elements: 2.3–2.4
  ns/el at 1024 and 1.9–2.1 at 65536, i.e. about 9–11 ns extra per row (one `copySliceRec`
  call and one iteration of the outer `foldRcoNativeLoop` per row).
* At `N = 10⁶` (8 MB source and destination) the offsets 3 → 5 run at 6.0–6.6 ns/el, while the same
  copy with the destination at offset 261 runs at 0.95–1.10 ns/el, the `memcpy` floor of that row
  (ratio 0.99–1.13). Only the destination offset differs between these two rows: it is 4K aliasing
  of the loads against the in-flight stores: both buffers are page aligned, so with offsets 3 and 5
  the load of element `j` has the same low 12 address bits as the store of element `j - 2`, and
  moving the destination by 2 KiB removes the stall. The reference `ByteArray.copySlice` at the byte
  offsets 24 → 40 is affected too (1.7–1.8 ns/el against 0.84–1.04 at 24 → 2088 and for the strided row). The strided row
  (source stride 2) is not (1.6–1.7 ns/el). Whether a 3 → 5 row is in the slow state depends on where
  the allocator puts the two buffers relative to each other: in a scratch run with the rows in
  another order, the first contiguous 1D row ran at 1.1 ns/el and the same row repeated right after
  it at 6.2 ns/el. In both recorded rounds the 3 → 5 rows were slow at `N = 10⁶` (at 65536 and below
  the working set is in the caches and they agree with the 261 rows). After the `memcpy` path,
  compare the `dst 261` rows and the 3 → 5 rows separately.

C of the loops *before* the `memcpy` path (`.lake/build/ir/Benchmarks/CopySliceBenchmark.c` of the build above; the
lines are quoted verbatim, `...` marks omitted lines of the same function). All five `copySlice`
rows run one specialised `copySliceRec` (the rank-1 case and the per-row recursion of the rank-2
case) whose last axis is the `copyStrided` element loop, one inline 8-byte read of the source and
one inline 8-byte write of the destination per element (the write is the exclusive-or-copy block of
`ArrayType.uset`; nothing is a `memcpy` of more than 8 bytes):

```c
LEAN_EXPORT lean_object* lp_NumLean_NumLean_ArrayType_copyStrided___at___00NumLean_ArrayType_copySliceRec___at___00Benchmarks_CopySliceBenchmark_runRows_spec__2_spec__3(lean_object* v_src_747_, size_t v_srcIdx_748_, size_t v_srcStride_749_, lean_object* v_dst_750_, size_t v_dstIdx_751_, size_t v_dstStride_752_, size_t v_count_753_){
v___x_755_ = lean_usize_dec_eq(v_count_753_, v___x_754_);
v___x_759_ = ({ double v_; __builtin_memcpy(&v_, lean_sarray_cptr(v_src_747_) + (v___x_758_), 8); v_; });
v___x_761_ = ({ lean_object* b_ = (v_dst_750_); size_t o_ = (v___x_760_); double v_ = (v___x_759_); if (!lean_is_exclusive(b_)) b_ = lean_copy_byte_array(b_); __builtin_memcpy(lean_sarray_cptr(b_) + o_, &v_, 8); b_; });
goto _start;
```

`copySliceRec` calls it for the last axis (a rank-1 map), and for a rank-2 map loops over the first
axis with `foldRcoNativeLoop` (the `for_all` of `copySliceRec`) and calls itself per row:

```c
LEAN_EXPORT lean_object* lp_NumLean_NumLean_ArrayType_copySliceRec___at___00Benchmarks_CopySliceBenchmark_runRows_spec__2(lean_object* v_r_781_, lean_object* v_dim_782_, lean_object* v_shape_783_, lean_object* v_src_784_, size_t v_srcOff_785_, lean_object* v_srcStrides_786_, lean_object* v_dst_787_, size_t v_dstOff_788_, lean_object* v_dstStrides_789_){
...
v___x_798_ = lean_nat_dec_lt(v___x_791_, v_r_781_);
v___x_799_ = lean_nat_dec_lt(v_dim_782_, v_r_781_);
v_dst_806_ = lp_NumLean_NumLean_ArrayType_copyStrided___at___00NumLean_ArrayType_copySliceRec___at___00Benchmarks_CopySliceBenchmark_runRows_spec__2_spec__3(v_src_784_, v_srcOff_785_, v___y_801_, v_dst_787_, v_dstOff_788_, v___y_802_, v___x_805_);
...
v___x_797_ = lp_NumLean_NumLean_foldRcoNativeLoop___at___00NumLean_ArrayType_copySliceRec___at___00Benchmarks_CopySliceBenchmark_runRows_spec__2_spec__4___redArg(v___y_793_, v_srcOff_785_, v___y_795_, v_dstOff_788_, v_r_781_, v___x_791_, v_shape_783_, v_src_784_, v_srcStrides_786_, v_dstStrides_789_, v___y_794_, v___x_796_, v_dst_787_);
```

```c
LEAN_EXPORT lean_object* lp_NumLean_NumLean_foldRcoNativeLoop___at___00NumLean_ArrayType_copySliceRec___at___00Benchmarks_CopySliceBenchmark_runRows_spec__2_spec__4___redArg(size_t v___y_845_, size_t v_srcOff_846_, size_t v___y_847_, size_t v_dstOff_848_, lean_object* v_r_849_, lean_object* v___x_850_, lean_object* v_shape_851_, lean_object* v_src_852_, lean_object* v_srcStrides_853_, lean_object* v_dstStrides_854_, size_t v_upper_855_, size_t v_i_856_, lean_object* v_acc_857_){
v___x_858_ = lean_usize_dec_lt(v_i_856_, v_upper_855_);
v_dst_865_ = lp_NumLean_NumLean_ArrayType_copySliceRec___at___00Benchmarks_CopySliceBenchmark_runRows_spec__2(v_r_849_, v___x_850_, v_shape_851_, v_src_852_, v___x_862_, v_srcStrides_853_, v_acc_857_, v___x_864_, v_dstStrides_854_);
goto _start;
```

The call site of the 1D row builds the `USize` shape and stride vectors on every call (three
`HTuple.toVector`, `loopShape`, two `loopStrides`), the fixed per-call cost above:

```c
LEAN_EXPORT lean_object* lp_NumLean___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Benchmarks_CopySliceBenchmark_runRows_spec__4_spec__8___redArg(lean_object* v_srcMap1_1336_, lean_object* v_n_1337_, lean_object* v_dstMap1_1338_, lean_object* v_src_1339_, lean_object* v_range_1340_, lean_object* v_b_1341_, lean_object* v_i_1342_){
...
v___x_1359_ = lp_NumLean_NumLean_HTuple_toVector___redArg(v___x_1358_);
v_shape_1364_ = lp_NumLean_NumLean_Tensor_loopShape(v___x_1361_, v___x_1363_);
v___x_1365_ = lp_NumLean_NumLean_HTuple_toVector___redArg(v_stride_1350_);
v_srcStrides_1369_ = lp_NumLean_NumLean_Tensor_loopStrides(v___x_1361_, v___x_1368_);
v___x_1371_ = lp_NumLean_NumLean_HTuple_toVector___redArg(v_stride_1352_);
v_dstStrides_1374_ = lp_NumLean_NumLean_Tensor_loopStrides(v___x_1361_, v___x_1373_);
v___x_1378_ = lp_NumLean_NumLean_ArrayType_copySliceRec___at___00Benchmarks_CopySliceBenchmark_runRows_spec__2(v___y_1376_, v___x_1377_, v_shape_1364_, v_src_1339_, v_srcOff_1367_, v_srcStrides_1369_, v_b_1341_, v_dstOff_1370_, v_dstStrides_1374_);
```

(The repetition loop of `timePair` is inlined into these specialised loops, so `stepA` costs no
`lean_apply`.)

#### After (s6, s7, s8)

`lake build copySliceBenchmark` on the code after s6–s8 (inline `Bytes.copyRange`, `ArrayType.copyRange`,
the contiguous branch of `copySliceImpl`), the bench source unchanged. Binary md5 `fb74b50a…`
(unchanged after both rounds), `.lake/build/ir/Benchmarks/CopySliceBenchmark.c` md5 `0db0fc34…`. Same
command (no arguments: 16 trials, `rows = 1 8 128 8192 125000`), same gate (load1 < 6, CPUs 10 and 11
both ≤ 5% busy over 3 s), `/usr/bin/time`: after 1: load1 3.08, CPU 10 5%, CPU 11 0%, wall 18.07 s,
user 18.04 s; after 2: load1 3.09, CPU 10 4%, CPU 11 0%, wall 17.85 s, user 17.81 s (wall = user in
both; the gate opened at the first probe both times). The checksums are identical in both after rounds and equal across the contiguous rows of each N (the strided row has its own, as before). The table above has the four columns of each group, b = before, a =
after; the normalised after/before ratios follow it.

Reading the "after" columns:

* **Contiguous rows are at the `ByteArray.copySlice` reference where the copy dominates.** At
  `N = 65536` the 1D and 2D rows are 1.00–1.02 × the reference (0.38–0.41 ns/el against 0.38–0.40; before
  2.1–2.2 and 4.9–5.0), at `N = 10⁶` 1.00–1.02 × (1.64–1.68 ns/el; before 3.6, with the 3 → 5 offsets in
  the 4K-aliasing state), and the `dst 261` rows 0.97–1.07 (the 1D `dst 261` row at 65536 is 1.14–1.16: 29 µs
  against 25 µs, a repeatable alignment effect of that row, not a loop). `contiguous 2D` now costs the same as
  1D: it is one `memcpy`, not one `copySliceRec` call per 8-element row (before 4.9 × the reference at
  65536). Normalised after/before: 0.2–0.5 at 65536, 0.28 at 10⁶ for the 3 → 5 rows.
* **The 4K aliasing of the 3 → 5 rows at `N = 10⁶` is now in the reference too.** In these rounds the
  reference `ByteArray.copySlice` at 24 → 40 ran at 1.64–1.68 ns/el (before 1.7–1.8 in the aliasing state and 0.84–1.04 at
  24 → 2088); the `memcpy` row follows it (1.67 ns/el), so the rows are at the floor of their offsets; the
  `dst 261` rows are at 0.85–0.90 against the reference's 0.84–0.88. The before/after ratio of the 3 → 5 rows (0.28) therefore
  mostly measures that the element loop was slower than `memcpy` in the aliasing state (6.0–6.5 ns/el);
  compare the `dst 261` rows (0.92–0.98 for 1D, 0.45–0.51 for 2D).
* **Small and medium `N` are far from the reference, for a fixed cost that `memcpy` does not
  change.** `contiguous 1D` is 22–23 × the reference at `N = 8` (239–250 ns per call against 11), 13–14 ×
  at 64 (205–260 ns against 16–19) and 2.0–2.2 × at 1024 (370–400 ns against 170–195). Per call
  the fixed part is 200–250 ns, the same as before (170–250 ns); the element loop (0.8–0.9 ns/el)
  is gone (`contiguous 1D` at 1024: 1134 → 379 ns), the layout work is not. It is
  in the C of the call site: `HTuple.toVector` ×3, `loopShape`, `loopStrides` ×2 build the `USize` shape and stride
  vectors, then `loopCount` and two `loopContiguous` calls (each allocates nothing but walks the vectors) run before the one
  `memcpy` (quoted below). `contiguous 2D` costs 430–446 ns at `N = 8` (one more axis in every
  vector). Removing that cost is outside this step (no code change here) and the note's gap for
  small copies; the exit criterion asks for the contiguous large-copy path to be one `memcpy`.
* **The strided row (stride 2) did not get slower in the element loop.** Normalised after/before: 0.96–1.03 at 1024 and
  65536 (1.07–1.11 ns/el before and after, reference unchanged) and 0.89 at `N = 10⁶` (1.29–1.37 ns/el
  against 1.63–1.71 before: that is the reference of its own round moving as well, 0.84–0.87 against
  0.92–0.99). At `N = 8` and 64 the ratio is 1.06–1.12 × the before ratio (ns/call 204 / 203 at `N = 8` against
  237 / 189 before, 326 / 267 at 64 against 310 / 310), inside the ±12% round-to-round spread of those fixed-cost rows, and a few ns
  of it can be the extra `loopCount` and one `loopContiguous` call (the source strides fail the test, the destination
  is not examined) that the strided path now runs before the unchanged loop. It still runs `copyStrided`.

C of the code after the change (`.lake/build/ir/Benchmarks/CopySliceBenchmark.c` of the build above;
lines quoted verbatim, checked against the file by a script). The contiguous branch of the specialised
`copySliceRec`/`copySliceImpl` call site: the count test, the two `loopContiguous` tests, the three
byte-offset multiplications (scalar `lean_nat_mul`, inlined by `lean.h`) and the one inline
`memcpy` of `Bytes.copyRange` (with `lean_copy_byte_array` only if the destination is shared); there is no loop:

```c
v_count_1012_ = lp_NumLean_NumLean_Tensor_loopCount___redArg(v_shape_995_);
v___x_1014_ = lean_usize_dec_eq(v_count_1012_, v___x_993_);
v___x_1015_ = lp_NumLean_NumLean_Tensor_loopContiguous(v___y_1011_, v_shape_995_, v_srcStrides_1000_);
v___x_1016_ = lp_NumLean_NumLean_Tensor_loopContiguous(v___y_1011_, v_shape_995_, v_dstStrides_1005_);
v___x_1020_ = lean_nat_mul(v___x_1017_, v___x_979_);
v___x_1021_ = lean_nat_mul(v___x_1018_, v___x_979_);
v___x_1022_ = lean_nat_mul(v___x_1019_, v___x_979_);
v___x_1023_ = ({ lean_object* b_ = (v_b_968_); if (!lean_is_exclusive(b_)) b_ = lean_copy_byte_array(b_); __builtin_memcpy(lean_sarray_cptr(b_) + lean_unbox(v___x_1021_), lean_sarray_cptr(v_src_966_) + lean_unbox(v___x_1020_), lean_unbox(v___x_1022_)); b_; });
```

The strided path is the unchanged specialised `copyStrided` element loop (one inline 8-byte read and one inline
8-byte exclusive-or-copy write per element), called from `copySliceRec` for the last axis:

```c
v_res_778_ = lp_NumLean_NumLean_ArrayType_copyStrided___at___00NumLean_ArrayType_copySliceRec___at___00Benchmarks_CopySliceBenchmark_runRows_spec__2_spec__3(v_src_766_, v_srcIdx_boxed_773_, v_srcStride_boxed_774_, v_dst_769_, v_dstIdx_boxed_775_, v_dstStride_boxed_776_, v_count_boxed_777_);
LEAN_EXPORT lean_object* lp_NumLean_NumLean_ArrayType_copyStrided___at___00NumLean_ArrayType_copySliceRec___at___00Benchmarks_CopySliceBenchmark_runRows_spec__2_spec__3(lean_object* v_src_747_, size_t v_srcIdx_748_, size_t v_srcStride_749_, lean_object* v_dst_750_, size_t v_dstIdx_751_, size_t v_dstStride_752_, size_t v_count_753_){
v___x_755_ = lean_usize_dec_eq(v_count_753_, v___x_754_);
v___x_759_ = ({ double v_; __builtin_memcpy(&v_, lean_sarray_cptr(v_src_747_) + (v___x_758_), 8); v_; });
v___x_761_ = ({ lean_object* b_ = (v_dst_750_); size_t o_ = (v___x_760_); double v_ = (v___x_759_); if (!lean_is_exclusive(b_)) b_ = lean_copy_byte_array(b_); __builtin_memcpy(lean_sarray_cptr(b_) + o_, &v_, 8); b_; });
goto _start;
```

The other `__builtin_memcpy`s of the file (13 in all) are the inline 8-byte ones of `copyStrided`/`uset` and the `Bytes.copyRange` blocks of the contiguous branches of the specialised call sites.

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
`get!_ofArray` (and `get_ofArray` now `@[simp]`); the plain-def decision procedures
`Bucketed.decideCertificate`, `Bucketed.decideLinearCertificate`, `decideKeysInRange`,
`LookupMap.decideValid`, `decideOffsetsValid` (the instances `certificateDecidable`,
`linearCertificateDecidable`, `keysInRangeDecidable`, `validDecidable`, `offsetsValidDecidable` keep
their names and statements and name them), and `Tensor.offsetNat` (`@[noinline]`, simp lemma
`offsetNat_eq`), through which `Ragged.start`/`finish` read. `get_ofArray` was made `@[simp]` because
otherwise `getD_of_lt` fired first and `simp` left `get` on literals. The benchmarks
`bucketBenchmark` and `reserveBenchmark` are `lean_exe` targets in the lakefile.

Rule 5 choice: no index of this phase uses `UInt32`. Bucket keys are bounded only by an arbitrary
`nBuckets`, and offsets and permutation entries by an arbitrary `n`; nothing proves they are below
2³², so they are `UInt64`.
