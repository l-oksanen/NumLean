# Storage: `ArrayType`, `Buffer K` over `ByteArray`, static flat representations (2026-10-19)

Owner decisions of 2026-10-19 (Tomáš). This note is the brief for every step; read it fully before
touching code, together with `NumLean/Interfaces/README.md` and the design rules of
`ai/notes/hierarchy_cleanup_plan.md` and `ai/notes/vector_space_ops_plan.md`, which still hold.
Never `lake update`, never `lake clean`, never build Mathlib (it is cached).

## Why

- `VectorType As A` is indexed by size (`As : Nat → Type`). Size stability is visible in every
  signature, but the size lives in types: `Tensor X I` stores `Ks (nI * nX)`, and at `X = K`,
  `I = Fin n` that is `Ks (n * 1)`, which is not definitionally `Ks n` for a variable `n`.
- Every scalar has its own storage stack (`FloatArray`/`Float64Vector`, `Float32Array`,
  `Complex64Vector`, `Complex32Vector`, `ByteVector`), each with its own `VectorType`,
  `HasFlatRepr` and C kernels. Arrays of `UInt16/32/64`, `Int*` or mixed records need yet another
  stack each. `Complex32` has no tensor stack at all.
- Element access has no `USize` path (`uget`/`uset` are commented out in `VectorType`).

The goal is one byte-level storage, `Buffer K`, an unsized `ArrayType` with its laws included, and
`Tensor` as the only sized array (a vector of length `n` is `K^[n] = Tensor K (Fin n)`).

## Probe results (2026-10-19, Lean v4.34.1, `-O3`; scratch code, not in the repo)

- **`@[extern c inline "…"]` exists and works.** The C emitter pastes the pattern at the call site
  (`#1`, `#2`, … are the arguments), so typed element access on a `ByteArray` costs no function
  call. Example that compiled and ran:
  `@[extern c inline "({ double d_; __builtin_memcpy(&d_, lean_sarray_cptr(#1) + (#2)*8, 8); d_; })"]`.
- **Speed.** Element-wise axpy loop written in Lean, 4096 floats × 20000 repetitions:
  `FloatArray.uget/uset` 60 ms; `ByteArray` + inline `memcpy` 60 ms; `ByteArray` + inline
  `double*` 64 ms; `ByteArray` + address-derived 32-byte alignment shift 78 ms (+30%); a custom
  external object 80–90 ms. Sum loops were identical for all variants.
- **Interpreter.** Lean emits the `___boxed` wrapper for an inline extern itself, so `#eval` works
  once the module's shared library is loaded, which `precompileModules := true` already does.
- **A user structure cannot be extern-represented.** `attribute [extern …] S.mk / S.data` is
  accepted but ignored by code generation: `s.data` compiled to a raw projection, and `⟨#[…]⟩` and
  `Inhabited` compiled to a static `Array` literal. Only the builtin `ByteArray`/`FloatArray` are
  special-cased (`LCNF.builtinRuntimeTypes`, `ToMono`).
- **Alignment.** `ByteArray` and `FloatArray` are the same `lean_sarray_object`; data starts at
  offset 24 of an 8-byte-aligned object, so data is 8-byte aligned and never more, for both.
- **Float bits are provable.** In v4.34.1, `Float` is logically `Float.Model` (a `UInt64` whose NaN
  patterns are the canonical NaN); `Float.toBits` and `Float.ofBits` are real definitions (externs
  only at runtime). So `Float.ofBits (Float.toBits x) = x` holds in the logic. Core has no lemma
  for it; the missing piece is that `ofBits` (unpack then pack) is the identity on a valid pattern.

## Design rules (fixed)

1. **`ArrayType` includes its laws.** Storage laws (read-after-write, frame, size, push/pop/append,
   extensionality) are about moving bits, not arithmetic, and must hold for every element type,
   `Float` included. No Ops/Lawful split for storage. (The arithmetic hierarchy keeps its split,
   and NumLean still proves nothing about floating-point arithmetic.)
2. **`ArrayType` is unsized.** `ArrayType (Ks : Type) (K : outParam Type)` with `size`; indices
   carry bound proofs (`get xs i (h : i < size xs)`, `uget xs (i : USize) (h : i.toNat < size xs)`,
   with `uget xs i h = get xs i.toNat h`). Sizes are Props, never type indices. Size-stable APIs are
   stated on `Tensor`, where the size is in the type.
3. **`Buffer K` is a quotient of `ByteArray`.** The relation is "same number of elements and the
   same decoded elements". Padding bytes and non-canonical NaN patterns are invisible, so
   extensionality and `ofArray ∘ toArray = id` hold for every `K`. Quotients are erased at runtime,
   so a `Buffer K` is a `ByteArray`. There is no `Buffer K → ByteArray` in the logic; a
   reinterpreting view is an explicitly `unsafe` function documented with core's NaN caveat
   (runtime keeps NaN payloads, the logic canonicalizes them).
4. **Element encodings are static.** `class ByteRepr (X : Type) (n : outParam Nat)` (name may be
   adjusted) with `read : (bs : ByteArray) → (off : Nat) → off + n ≤ bs.size → X` and
   `write : (bs : ByteArray) → Nat → X → … → ByteArray`, with laws: read-after-write returns the
   value, write leaves other bytes and the size unchanged. Laws only in the read-after-write
   direction; never `write (read bs) = bs`. Require `0 < n` for `Buffer` (no zero-sized
   elements). Per-value sizes (e.g. `Nat`) are out of scope; do not design anything that rules
   them out later (they would be a separate class for sequential storage and serialization).
5. **Layout is C-style.** Each type has a size and an alignment; product fields sit at multiples of
   their alignment, padding is explicit as `Uninitialized k` (`def Uninitialized (k : Nat) := Unit`,
   `k` bytes, reads `()`, writes nothing), and the struct size is padded to a multiple of its
   largest alignment. Padding bytes may be left uninitialized at runtime (the quotient hides them).
   Element bytes may not: an allocation's logical content must equal what the runtime produces
   modulo the relation, so there is no "uninitialized elements" allocation.
6. **Fast paths are `@[extern c inline]`.** For `Float`, `Float32`, `UInt8/16/32/64`,
   `Int8/16/32/64`: typed `uget`/`uset` on the buffer as inline C (`memcpy` at a computed offset;
   the write path checks `lean_is_exclusive` and calls `lean_copy_byte_array` otherwise). Logical
   bodies are `Quot.lift`s of `ByteRepr.read`/`write`. Composite types (products, `Complex*`) read
   through their components' fast paths. No alignment shift in element access.
7. **Alignment beyond 8 bytes is the kernels' job.** C kernels must not assume more than 8-byte
   alignment: peel to alignment or use unaligned SIMD loads. Absolute 16/32/64-byte alignment would
   need a core runtime change (aligned scalar-array allocation); record it, do not work around it
   (no external objects, no shifted layouts).
8. **No axioms.** The `Float`/`Float32` round trips are proved from `Float.Model`/`Float32.Model`.
   If the pack/unpack lemma turns out to be infeasible, stop for a decision instead of adding an
   axiom or `sorry`.
9. **No speed regression.** Every removed `FloatArray`-based path is replaced by one that is not
   slower, measured by the compiled benchmarks in `Benchmarks/` (5% tolerance, numbers recorded in
   this note). (Documented exceptions, owner decision 2026-10-21: see "Exceptions to rule 9" under
   Phase 2 results.)

## Phase 1: Bit-level foundations, `ByteRepr`, `Buffer K` [done]

- `Float.ofBits (Float.toBits x) = x` and the `Float32` analogue, proved from the core models
  (the key lemma: unpacking then packing a valid pattern is the identity). Put them where the
  scalar files live (e.g. `Data/Scalars/Float64/Bits.lean`, `Data/Scalars/Float32/Bits.lean`),
  written so that they could be upstreamed to core. This may be the hardest proof of the plan; see
  rule 8.
- `ByteRepr` (rule 4) with instances for `UInt8/16/32/64`, `Int8/16/32/64`, `Float`, `Float32`,
  `Complex64`, `Complex32`, `Uninitialized k`, and products with C-style layout (rule 5). Little
  endian is the native order on every supported platform; the laws do not mention it.
- `Buffer K` as the quotient (rule 3), with `size`, `get`/`uget`, `set`/`uset`, `push`, `pop`,
  `replicate`, `append`, `swap`, `emptyWithCapacity`, the spec views `toArray : Buffer K → Array K`
  and `ofArray`, and the laws. Inline externs for the scalar fast paths (rule 6).
- Tests (`Tests/Buffer.lean`, imported by `Tests.lean`): `#eval` round trips for every scalar type,
  products with padding (`Float × Int8` is 16 bytes), copy-on-write on a shared buffer, NaN and
  ±0 stored and read back.
- Benchmark (`Benchmarks/`, compiled exe): element loops (sum, axpy) on `Buffer Float` against
  `FloatArray.uget/uset`, `n = 4096` and `n = 10^7`. Rule 9 applies.

Settled in Phase 1:

- `ByteRepr X n` (`NumLean/Interfaces/ByteRepr.lean`, no Mathlib) has `align : Nat` as a class
  field; the product layout reads it (`alignOf X`).
- `read_congr_offset` is a law (it replaced the plain `read_congr` field; `ByteRepr.read_congr` remains
  as a theorem): a read depends only on its `n` bytes, wherever they are
  (`(∀ j < n, bs[off + j]? = bs'[off' + j]?) → read bs off = read bs' off'`). Its same-offset case
  `read_congr` gives `read_write_of_disjoint` (the written value may have another type `W`, as
  needed for products) and the frame laws of `Buffer`; the offset independence is what makes
  byte concatenation a correct `Buffer.append` (s8; with only `read_congr`, an instance storing
  `x xor (off % 2)` is lawful but breaks `toArray_append`).
- `Buffer.push`/`pop`/`append` work on the representative cut to whole elements
  (`Bytes.shrink`, in place when exclusive and a no-op when the size is already exact);
  `Bytes.pushZeros` grows in place or into capacity `2 * size + k`, so `push` is amortised `O(1)`.
- `uread`/`uwrite` are class fields at a **`USize` byte offset** (owner, 2026-10-20; first they
  were element-indexed, which left composites on the slow `Nat` path): defaults `read`/`write` at
  `off.toNat`, equations `uread_eq`/`uwrite_eq` (`rfl` for the defaults). Scalars override them with
  inline C; products, `Complex64` and `Complex32` compose their components' `uread`/`uwrite` at
  `off` and `off + roundUp …` (`+ 8`/`+ 4`). The element index lives only in
  `ByteRepr.ureadElem`/`uwriteElem` (byte offset `i * n`), which `Buffer.uget`/`uset`/`replicate`
  use; `ureadElem_eq`/`uwriteElem_eq` are `rfl` against `read`/`write` at `i.toNat * n`.
- `USize` offset arithmetic (`off + c`, `i * n`) cannot be proved not to wrap, since the logic
  has no bound on `ByteArray.size`. As in core's `Array.forIn'Unsafe` it lives in `unsafe`
  `implemented_by` bodies with `lcProof` (sound at run time: arrays are smaller than `USize.size`);
  the logical definitions use `Nat` offsets. No axioms in the logic.
- Everything on the access path is `@[inline]`: all `ByteRepr` instances (incl. products),
  `roundUp`, `prodSize`. `roundUp` has a `@[csimp]` form without `%` (`roundUpImpl`), because the
  compiler's constant folder handles `+ - * /` of literals but not `%`; with it, layout offsets are
  literals in the C.
- `n = 0` is allowed in `ByteRepr`; `Buffer` requires `[NeZero n]`. `prodSize` is a plain def with
  `instance [NeZero nX] : NeZero (prodSize nX aX nY aY)`.
- Products are C structs: `fst` at `0`, `snd` at `roundUp nX (alignOf Y)`, alignment
  `max aX aY`, size padded to it (`ByteRepr.prodSize`). `X × Y × Z = X × (Y × Z)` is a nested
  struct, so `Float × Int8 × Int8` is 16 bytes with the inner pair of size 2.
  `roundUp a b = a + (b - a % b) % b` so that `roundUp a 0 = a`.
- The inline-C scalar access lives in `NumLean/Data/ByteRepr/Native.lean`, which imports only `Init`
  and is a `lean_lib ... where precompileModules := true` (a precompiled module may not import a
  `NumLean` module: Lake cycle through `NumLean:shared`). Its `___boxed` wrappers are what the
  interpreter calls in `#eval`/`#guard`. Per `T` in `UInt16/32/64`, `Float32`, `Float` there are
  `readT`/`writeT` (byte offset `Nat`, `lean_unbox`) and `ureadT`/`uwriteT` (`USize` byte offset),
  with logical bodies from the little-endian codec `readLE`/`writeLE`, so `uread_eq`/`uwrite_eq` are
  `rfl`; `size_writeT`/`size_uwriteT` are proved. `UInt8` uses core's `ByteArray` access; `Int*`
  reuse the unsigned functions.
- Padding is never written or read; `Uninitialized k` (`ByteRepr (Uninitialized k) k`, align 1)
  models it.
- Float bits are done, with no axioms: `Float.ofBits_toBits`, `Float32.ofBits_toBits` (`@[simp]`) and
  `toBits_injective` in `Data/Scalars/Float64/Bits.lean` and `Float32/Bits.lean`. These import only
  `Init` and are in core style. The key lemma `Float.Model.UnpackedFloat.pack_unpack` is generic in
  the `Format`; the `Float32` file reuses it.
- Instances: `UInt8/16/32/64`, `Int8/16/32/64` (through the unsigned ones), `Float`, `Float32` (all
  with `align` = size), `Complex64` (16 bytes, align 8: `re` at `off`, `im` at `off + 8`) and
  `Complex32` (8 bytes, align 4), in `Data/ByteRepr/Scalars.lean` (aggregator `Data/ByteRepr.lean`).
  `Int*` override `uread`/`uwrite` through the unsigned ones.
- Native helpers in `Data/ByteRepr/Native.lean` (laws in `Lemmas.lean`): `Bytes.zeros`,
  `Bytes.shrink` (logically `extract 0 m`), `Bytes.pushZeros` (logically `bs ++ zeros k`), all
  `@[extern c inline]` and exclusive-aware.
- `Buffer K` (`Data/Buffer/Basic.lean`, `Ops.lean`; aggregator `Data/Buffer.lean`, no Mathlib) is
  `Quot (Buffer.Rel K)`, `Rel a b := a.size / n = b.size / n ∧ ∀ i below both, read at i * n agree`.
  `get`/`uget`/`set`/`uset` are `@[inline]` and go through the combinator `Buffer.liftIdx` (a
  `Quot.hrecOn`); `push`/`pop`/`append`/`replicate`/`swap` follow. `ofByteArray` (`Quot.mk`) is the
  logical constructor; `unsafeToByteArray` is the only reinterpreting view (`unsafe`, documented).
  `toArray`/`ofArray` are the spec views; `ofArray` allocates with `Bytes.zeros`, never through
  `Array UInt8`. `replicate` for `m ≥ USize.size` falls back to `ofArray (Array.replicate m x)`
  (unreachable in practice).
- Laws proved: `size_*`, `get_set_eq/ne`, `get_push_lt/eq`, `get_append_left/right`, `get_replicate`,
  `get_pop`, `toArray_set/swap/push/pop/append/replicate`, `uget_eq_get`, `uset_eq_set`,
  `toArray_ofArray`, `ofArray_toArray`, `ext`, `toArray_injective`, `Buffer.ind`. `#print axioms`
  shows only `propext`, `Classical.choice`, `Quot.sound`.
- Compiled code checked from the generated C: `uget`/`uset` on `Buffer Float` are the bare inline
  memcpy (with the `lean_is_exclusive` check for writes), with no allocation, closure or `lean_nat_*`;
  `push` must take its offset from the original `bs.size` (computing `t.size` after `pushZeros`
  forces an `inc_ref` and a copy). Methodology for later phases: compile a scratch file with
  `lake env lean -c` and read the C.
- Rechecked 2026-10-20 after the byte-offset change, element loops on `Buffer Float`,
  `Buffer Complex64`, `Buffer Complex32`, `Buffer (Float × Int8)`, `Buffer (Int8 × Int16 × Int32)`:
  offsets are `USize` shifts/multiplies by literals (`i << 4`, `i * 12`) plus literal field
  offsets (`+ 8`; `+ 4`, `+ 8` for the triple), reads and writes are the inline memcpys
  (`lean_byte_array_uget/uset` for one-byte fields), no `lean_nat_*`, no boxing, no closures
  (`lean_apply_*`), no `Prod`/`Complex` allocation. Before the `@[inline]` instances and the
  `roundUp` `csimp`, products went through `lean_apply_3` on the instance structure with boxed
  results and per-element `Nat` layout arithmetic.
- Tests are in `Tests/ByteRepr.lean` and `Tests/Buffer.lean` (both imported by `Tests.lean`); test-only
  `Inhabited Complex64/Complex32` instances are `local instance`.

Status: all items above are done (the gate passed; `lake build NumLeanAll Tests bufferBenchmark`
succeeds, benchmark numbers below). Nothing existing is removed yet.

Exit criterion: everything above builds without `sorry` or axioms, tests pass, benchmark numbers
recorded here. Nothing existing is removed yet.

### Phase 1 benchmark: `Buffer Float` against `FloatArray` (rule 9)

`Benchmarks/BufferBenchmark.lean`, `lake exe bufferBenchmark`. The same loop for both storages
(`USize` index, `uget`/`uset`, exclusive output, data built outside the timed region); sum, and
axpy `y[i] := 0.5 * x[i] + y[i]` with `y` threaded through the repetitions. Date 2026-10-20, Lean
v4.34.1, default `lake` build, 12th Gen Intel Core i7-1280P (18 threads, laptop, not
pinned). Median of 7 runs of the executable, ms per run (`n = 4096`: 20000 repetitions;
`n = 10^7`: 10 repetitions):

| loop | n | Buffer | FloatArray | Buffer / FloatArray |
|------|---|--------|------------|---------------------|
| sum  | 4096 | 0.005888 | 0.005793 | 1.016 |
| axpy | 4096 | 0.004561 | 0.004502 | 1.013 |
| sum  | 10^7 | 15.058 | 14.838 | 1.015 |
| axpy | 10^7 | 16.568 | 16.837 | 0.984 |

The ratios of the minima are 1.026, 0.999, 1.011, 0.997; the spread between runs is about ±3%.
Buffer is within the 5% tolerance everywhere. The generated C (`.lake/build/ir/Benchmarks/BufferBenchmark.c`)
of the Buffer loops is a `goto` loop with `lean_usize_dec_lt`, the inline `__builtin_memcpy` read
(`lean_sarray_cptr(xs) + i * 8`), `lean_float_add`/`lean_float_mul` and, in axpy, the inline
`lean_is_exclusive` check plus memcpy write; no calls, allocations, closures or `lean_nat_*` per
element.

### Uninitialised memory and in-place construction (owner, 2026-10-20)

Allocate-then-overwrite was forced to zero-fill first. `NumLean/Data/Buffer/InPlace.lean`:

- `Buffer (Uninitialized n)` is determined by its size (`uninit_ext`). `toUninit : Buffer K →
  Buffer (Uninitialized n)` gives up the elements and keeps the memory (free); `uninit m` allocates
  without writing (`Bytes.allocUninit`, `unsafe opaque`, used only in `implemented_by` bodies).
- `ofUFnInPlace`/`ofFnInPlace (xs : Buffer (Uninitialized n)) (f) (h : xs.size = m)` fill in the
  memory of `xs` when exclusive, else in fresh uninitialised memory (`Bytes.unshareUninit`: the old
  bytes are never copied); `ofUFn`, `ofFn`, `replicateInPlace`, `replicate` on top (the old
  zero-fill `replicate` is gone).
- `mapUIdxInPlace`/`mapIdxInPlace`/`mapInPlace`/`zipWithInPlace`: element `K → L` of the same byte
  size, written at the bytes it was read from, in place when exclusive; when shared they read the
  old buffer and write a fresh uninitialised one (no copy first). `map`/`zipWith` allocate (any
  sizes).
- Logical definitions are verified loops (`ofUFn.loop`, `mapUIdx.loop`, `@[specialize]`) over the
  representing bytes; laws `size_*`, `get_*`, `toArray_ofFn`, `replicateInPlace_eq`. The `unsafe`
  implementations only choose the starting memory and call the loop directly (sound by
  `ofFnBytes_congr`/`mapIdxBytes_congr`: the result does not depend on the overwritten bytes), so no
  size check and no closure for the unreachable `m ≥ USize.size` spec fallback is compiled.
- `ByteRepr.nUSize` (field, default `n.toUSize`, no law) is the element size for the run-time
  offset arithmetic: in a specialised loop `n` is a run-time `Nat` argument, the field of the
  inlined instance is a literal. `ByteRepr.readElem`/`writeElem` (`Nat` index) and composite
  `read`/`write` convert to `USize` once and use the `USize` path; `Buffer.get`/`set` use them.
- Generated C checked: `get`/`set`/`read` are one `lean_usize_of_nat` then `USize` arithmetic; all
  loops are `goto` loops with literal shifts/offsets and inline memcpys; the dispatcher of an
  in-place op is `size >> k`, one `lean_is_exclusive`, the loop.
- Benchmarks (2026-10-20, machine loaded): `replicate` 9.3 ms vs 16.2 ms zero-fill-then-write at
  `n = 10^7` (3.1 vs 4.1 µs at 4096); `ofUFn` copy 22 ms, `ofFn` 30 ms, `push` loop 160 ms;
  allocating `zipWith` axpy 21 ms; `zipWithInPlace` axpy = hand-written `uget`/`uset` loop (4.1 vs
  5.2 µs at 4096, equal at `10^7`).
- **Fast literals (owner, 2026-10-20, done by hand on core):** `NumLean/Data/Scalars/FastLiterals.lean`
  (Init only, precompiled): `Float`/`Float32` literals and `Nat` conversions are `@[extern c inline]`
  at run time (core's exact fast path, core's code otherwise; bit-identical, `Tests/FastLiterals.lean`),
  through high-priority instances (instance-transparency equal to core's) and `@[csimp]` lemmas; with
  literal arguments the C compiler folds them to constants. `Complex64`/`Complex32` get high-priority
  `OfScientific` instances (`⟨literal, 0⟩`). `FieldOps` has an `OfScientific K` parent (priority 1100,
  default = Mathlib's `NNRatCast.toOfScientific`, law `LawfulFieldOps.ofScientific_def`), so generic
  code uses the type's own literals; at ℝ/ℂ it is Mathlib's definitionally (`norm_num`, `ring`,
  `linarith` unaffected). New `FieldOps` instances keep the default unless the type has its own
  literals; scalar instances set `ofScientific := OfScientific.ofScientific`.
- **Core pitfall (upstream candidate):** in Lean v4.34.1 `Float.ofScientific` (float literals)
  and `Float.ofNat`/`Nat.toFloat` are implemented in Lean through `Float.Model`, about 100 ns per
  call, and a literal that specialisation substitutes into a loop is recomputed at every element
  (seen as `l_Float_ofScientific` in the loop body: 1.1 s instead of 21 ms for an axpy with a
  literal `0.5`). Kernels must take such constants as run-time arguments or hoist them; use
  `UInt64.toFloat`, not `Nat.toFloat`, in loops.

Real axpy on `Buffer Complex64` (2026-10-20) against the same loop on a `FloatArray` with `re, im`
interleaved (the `Complex64Vector` layout), two runs while other workflow builds were running:
`n = 2048` × 20000: 88/90 ms (Buffer) vs 87/93 ms (FloatArray); `n = 5·10^6` × 10: 152/147 ms vs
157/149 ms. Equal within noise; `Float` numbers unchanged by the byte-offset change (axpy 4096:
81/88 vs 82/80 ms; 10^7: 161/170 vs 160/172 ms).

## Phase 2: Storage switch: `ArrayType`, `Tensor`, algebra and kernels on `Buffer`, removal

Workflow-step-build: changed

Owner decision 2026-10-20: the former Phases 2 and 3 are one phase. Changing the storage under
`Tensor` breaks the algebra layer until it is restated, and keeping the library building between
the two would need throwaway bridges (a sized view `{xs : Ks // size xs = n}` with a derived
`VectorType`, temporary `ArrayType` instances on `FloatArray`). This phase is a disruptive
refactor instead: the library may be broken between its steps (each step builds only the modules
it changes); the phase ends with `lake build NumLeanAll Tests` and the benchmarks building.

10. **No transitional code.** No sized view of `ArrayType`, no `VectorType` instance derived from
    `ArrayType`, no `ArrayType` instance on `FloatArray`/`Float64Vector`/`Complex64Vector`, no
    compatibility aliases. Old code is ported or deleted, never bridged.

`NumLean/Experimental/` is removed (owner, 2026-10-20: maintaining it slows the refactor down;
kept on branch `archive/experimental`, commit `6c1677f`), with `NumLeanExperimental.lean` and the
tests that only exercised it (C compiler, KernelExpr, HList/HVector, BTuple, DyadicInterval). Further
readings (owner, 2026-10-20): `Int32Array`/`Int64Array`/`USizeArray` (`Data/ScalarArrays.lean`) stay
(not on the removal list); of `c/scalar_arrays.c` only the Float/Float32 functions go; the unused
`c/float_array_tensor_ops.c` (with its `_test.c`) and the empty `c/float32_array.c` are deleted, not
ported; benchmarks may keep core `FloatArray` as their comparison baseline.
`ForAllBenchmark` and `FloatArrayTensorBenchmark` were already broken before this phase (stale
names from an earlier rename: `TensorIndex`, `Shape`, `HTuple.Range.valid_zero_shape_iff_inBounds`;
they are not in the workflow's build targets); this phase fixes or ports them, since the exit
criterion requires every benchmark executable to build.

Use the in-place and uninitialised operations of `NumLean/Data/Buffer/InPlace.lean` (Phase 1
notes) for tensor construction and element-wise ops: never zero-fill and then overwrite, never build
by `push` where the size is known. Float constants in kernels are run-time arguments (core pitfall
in the Phase 1 notes).

Work in dependency order (suggested; the planner refines it):

1. `ArrayType Ks K` (rules 1–2) replacing `VectorType`, with the laws stated against the spec view
   `toArray`/`ofArray` (left and right inverse, so extensionality holds). Instances: `Buffer K` for
   every `ByteRepr K`, and `Array K` (the spec storage used at `ℝ`/`ℂ`).
2. `HasFlatRepr X Ks nX` (static `nX`) over `ArrayType`: `get`/`set`/`push`/`replicate` with offset
   bounds against `size`. Port `Prod`, `Sigma`, `Equiv` and `Deriving`.
3. `Tensor X I` stores `data : Ks` and `size_data : size data = nI * nX`. `K^[n]` is
   `Tensor K (Fin n)`. Add `Tensor.uget`/`uset` taking a flat `USize` index with
   `i.toNat < size`. Port the tensor modules (View, Reshape, Gather, Scatter, NDArray, Ragged,
   Bucket, HasFlatRepr) and prove the indexing lemmas (`get`/`set`/ext) for every storage.
4. Default storages (`HasDefaultFlatRepr`): `Buffer Float` for `Float`, `Buffer Float32`,
   `Buffer Complex64`, `Buffer Complex32`, `Buffer UInt8`, and new ones for the other integer
   types; `Array ℝ`/`Array ℂ` where they are today.
5. `TensorType`, `TensorRingOps`, `TensorScatterAddOps` and `RealModelOps` stated on `Tensor`
   (`K^[n]` with layouts), so size stability stays in the signatures; each instance proves the
   size equation in its definition. One generic instance for every `ArrayType Ks K` (logically
   `for_all` loops, `implemented_by` `USize`-stride loops over `uget`/`uset`, lawful at
   `Array ℝ`/`Array ℂ`); `Complex32` gets its tensor stack from it.
6. Port the C kernels (`c/float_array_tensor_ops.c`, `c/complex64_tensor_ops.c`,
   `c/float32_array.c`, `c/scalar_arrays.c`) to take the buffer's `ByteArray`
   (`lean_sarray_cptr`, rule 7) and use them for the `Float`/`Float32`/`Complex64` instances where
   they are used today (dot, gemv, gemm, the real action on `Complex64` tensors).
7. The vector-space instances (real-on-complex `SMul`/`Axpy`/`Inner` for `Complex64`, and the
   deferred `Complex32` tensor instances) on the new storage; add the `Complex32` tensor ones.
8. Remove `VectorType`, `Float64Array`/`Float64Vector`, `Float32Array`/`Float32Vector`,
   `Complex64Vector`, `Complex32Vector`, `ByteVector` and their `lean_lib` targets in
   `lakefile.lean`. Benchmarks (`FloatArrayTensorBenchmark`, `Complex64GemvBenchmark`) move to the
   new storage; rule 9 applies to each (numbers recorded here).
9. Tests updated: every test module that used the removed types runs on the new storage.

Exit criterion: `lake build NumLeanAll Tests` and every benchmark executable build; tests pass;
no `FloatArray`, `VectorType` or per-scalar vector type left outside the `unsafe` views and the
benchmark baselines; no
transitional code (rule 10); benchmark numbers recorded, none more than 5% slower.

### Settled in Phase 2

**`ArrayType Ks K`** (`NumLean/Interfaces/ArrayType.lean`, no Mathlib, `K` an `outParam`; tests in
`Tests/ArrayType.lean`). Unsized, laws included; every law is against `toArray`. Fields (operation,
law):

- `toArray`, `ofArray`: `toArray_ofArray`, `ofArray_toArray` (bijection; `ext_toArray`).
- `size`: `size_eq : size xs = (toArray xs).size`.
- `get xs i (h : i < size xs)`: `get_eq` (`= (toArray xs)[i]`); `uget xs (i : USize) (h : i.toNat < size xs)`:
  `uget_eq : uget xs i h = get xs i.toNat h`.
- `set xs i x h`: `toArray_set`; `uset xs i x h`: `uset_eq : uset xs i x h = set xs i.toNat x h`.
- `push`: `toArray_push`; `pop` (nothing if empty): `toArray_pop`; `append`: `toArray_append`;
  `swap xs i j hi hj`: `toArray_swap`.
- `replicate m x`: `toArray_replicate`; `emptyWithCapacity c`: `toArray_emptyWithCapacity` (`= #[]`);
  `ofFn m (f : Fin m → K)`: `toArray_ofFn : toArray (ofFn m f) = Array.ofFn f`.
- `ofFnBlocks n w {α : Type} (f : Fin n → α) (g : α → Fin w → K)` (two-stage, owner decision
  s4: `α` is a binder of the field in universe 0, no extra class universe): laws
  `toArray_ofFnBlocks_size` (size `n * w`) and `getElem_toArray_ofFnBlocks` (element `i * w + j`
  is `g (f i) j`). Contract: an implementation evaluates the block value `f i` once per block and
  the component extraction `g` once per element, and allocates without a fill (`HasFlatRepr` uses
  `f` = the element function, `g` = the component extraction). The data field has a default
  (`ofFn (n * w) (ArrayType.flatten f g)`, with `/` and `%`); a default for the two law fields is not
  possible (the default tactic of a field cannot name the other fields in an instance), so an
  instance that keeps the default proves them with
  `ArrayType.toArray_size_ofFnBlocks_default`/`getElem_toArray_ofFnBlocks_default` from its
  `toArray_ofFn` (see the `Array K` instance).

Derived (namespace `ArrayType`): `toArray_injective`/`ofArray_injective`/`..._surjective`,
`ArrayType.ind`, `size_*` for every operation (simp), `get_eq_getElem`, `getElem_toArray` (simp,
turns `(toArray xs)[i]` into `get`), `ext` (equal sizes, equal `get`s), `ext_toArray`,
`get_set_eq/ne/set`, `uget_uset_eq/ne`, `get_push/_lt/_eq`, `get_pop`, `get_append_left/right`,
`get_swap/_left/_right/_ne`, `get_replicate`, `get_ofFn`, `get_ofArray`, `get_ofFnBlocks`,
`get_of_eq`, `get_eq_of_toArray` (read through an equation for `toArray`; use it instead of
rewriting `toArray xs` inside `(toArray xs)[i]`, which is a dependent rewrite). Simp: the
`toArray_*` fields, `uget_eq`, `uset_eq` (so `uget`/`uset` normalise to `get`/`set`), the `size_*`
lemmas, and the `*_eq` reads. Instances: `Array K` (`toArray = ofArray = id`,
`uget`/`uset` are `Array.uget`/`Array.uset`) and `Buffer K` (below). Axioms of the main lemmas:
`propext`, `Quot.sound` (the `Array` instance and `flatten_block_index` also `Classical.choice`).

**`Buffer.ofFnBlocks m w f g`** (`NumLean/Data/Buffer/InPlace.lean`, step s4): the `Buffer`
implementation of `ArrayType.ofFnBlocks`, with `ofFnBlocksInPlace (xs : Buffer (Uninitialized n))
f g (h : xs.size = m * w)` (fills the memory of `xs` when exclusive, like `ofFnInPlace`). The
logical definition is a verified nested loop over the bytes: `ofFnBlocks.loop` over blocks (`USize`
block index `i` and first element `k = i * w`, stopping at `k < m * w`, so `w = 0` or `m = 0` never
enters the loop and `w.toUSize` is only used when `w ≤ m * w`) binds `let x := f i` and calls
`ofFnBlocks.inner g x`, which writes `g x j` at element `k + j` with `uwriteElem`. Spec fallback
`ofArray (Array.ofFn (flatten f g))` only for `m * w ≥ USize.size`; `ofFnBlocksBytes_congr`
justifies the `unsafe` body (`Bytes.unshareUninit`, loop called directly). Laws:
`size_ofFnBlocks`, `get_ofFnBlocks` (at `i * w + j`, `= g (f i) j`), `toArray_ofFnBlocks`
(`= Array.ofFn (ArrayType.flatten f g)`), and the same for `ofFnBlocksInPlace`. Axioms: `propext`,
`Classical.choice`, `Quot.sound`.

C check (owner standard 3; 2026-10-20, `lake env lean --root=… -c` on a scratch file outside the
repo, `Buffer Float`): `Buffer.ofFnBlocks m 2 (fun i => expensive (s * i.val.toFloat)) fun x j =>
if j.val = 0 then x else -x` and `Buffer.ofFnBlocks m 3 (fun _ => a) fun x _ => x`. Both loops are
specialised `goto` loops; the outer one calls the inner one directly once per block. **The block
value is computed once per block**: `expensive` is called in the outer loop and passed as an
unboxed `double` to the inner loop (the two-stage signature fixes the per-element evaluation of the
s4 first attempt, where the compiler eta-expanded `fun i => let s := …; fun j => …`). Per block:
two `lean_usize_add` (`i + 1`, `k + w`) plus what `f` does (here `lean_usize_to_nat` for
`i.val`). Per element: `j + 1`, `base + j`, `<< 3` and the inline `memcpy` write (with its
exclusivity check); no `lean_nat_*`, boxing, `lean_apply_*` or allocation. A body that inspects
`j.val` adds a scalar `lean_usize_to_nat` and `lean_nat_dec_eq` per element (the `Fin w`
interface; `fun x _ => x` has none). Setup: two `lean_nat_mul` for the byte count, one
`lean_usize_of_nat`, the uninitialised allocation and `unshareUninit`. The loops pass the unused
`Nat` arguments `n` and `w` through (no reference counting per iteration).

**`ArrayType (Buffer K) K`** (`NumLean/Data/Buffer/ArrayType.lean`, step s5, imported by the
aggregator `NumLean.Data.Buffer`; Mathlib-free). `@[inline] instance [ByteRepr K n] [NeZero n]`:
every method is the `Buffer` function itself (`toArray`, `ofArray`, `size`, `get`, `uget`, `set`,
`uset`, `push`, `pop`, `append`, `swap`, `emptyWithCapacity`, and from `InPlace.lean` the
uninitialised `replicate`, `ofFn`, `ofFnBlocks`); every law field is an existing `Buffer` lemma
(`toArray_set`, `uset_eq_set`, `toArray_ofFnBlocks`, …), so no new proofs were needed except the two
`ofFnBlocks` law fields (one `simp` each, from `toArray_ofFnBlocks`/`get_ofFnBlocks`). Tests: `trace`
in `Tests/ArrayType.lean` runs every class operation generically and is `#guard`ed at `Buffer Float`,
`Buffer Int8` and `Buffer (Float × Int8)`, plus a `USize` `uget` sum loop at `Buffer Float`/`Array Float`.

C check (owner standard 3; 2026-10-20, `lake env lean --root=/tmp/s5check -c` on a scratch file
outside the repo): a sum loop and an axpy loop written generically against `ArrayType.uget`/`uset`
(`@[specialize] unsafe def`, `USize` index, `lcProof` bounds), instantiated at `Buffer Float` and
`Buffer Complex64`. The generic (unspecialised) versions go through the dictionary
(`lean_apply_*`, `lean_box_usize`), as expected; the **specialised ones are bare `goto` loops**:
- `Buffer Float` sum: `lean_usize_dec_lt`, `lean_usize_add` for `i + 1`, `lean_usize_shift_left i 3`
  and an inline `__builtin_memcpy(&v, lean_sarray_cptr(xs) + off, 8)` read, `lean_float_add`; the
  accumulator is an unboxed `double`.
- `Buffer Float` axpy: two inline memcpy reads at the same offset, `lean_float_mul`/`add`, and one
  inline memcpy write with the exclusivity check (`lean_is_exclusive`, else `lean_copy_byte_array`).
- `Buffer Complex64`: the same with offsets `i << 4` and `+ 8`: two memcpy reads per element and two
  memcpy writes for axpy (each with the exclusivity check, which is a no-op after the first).
- In none of the four: `lean_apply_*`, `lean_nat_*`, boxing, or allocation from the buffer access.
  The only allocation is in my scratch `Complex64` *sum accumulator* (a heap `@[unbox]` structure,
  reused in place with `lean_is_exclusive`); the buffer path itself allocates nothing.

**`Buffer.getD`/`Buffer.get!`** (`NumLean/Data/Buffer/Basic.lean`, section "Checked access at a
`Nat` index", step s31.3): the counterparts of `FloatArray.getD`/`get!`.
- `getD (xs : Buffer K) (i : Nat) (d : K) : K := if h : i < xs.size then xs.get i h else d` and
  `get! [Inhabited K] xs i := xs.getD i default`; laws `getD_of_lt`, `getD_of_le` (both `@[simp]`)
  and `get!_eq_getD` (`rfl`). Out of bounds both return the default without a panic, like core's
  `lean_float_array_get`. Tests in `Tests/Buffer.lean`: in bounds, out of bounds, index `2 ^ 70`,
  `UInt16`, `Float × Int8`, `get!`.
- Run time (`implemented_by`): `getDImpl`/`getBangImpl`, `@[noinline, specialize] unsafe`, compute
  `if Bytes.ltSizeDiv bs i nUSize then ureadElem bs (Bytes.unboxIndex i) lcProof else d` on
  `bs := unsafeToByteArray xs` (`get!`: `default` only in the else branch). New in
  `NumLean/Data/ByteRepr/Native.lean`: `Bytes.unboxIndex i` (`lean_unbox`) and `Bytes.ltSizeDiv bs i n`
  (`n != 0 && lean_is_scalar(i) && lean_unbox(i) < lean_sarray_size(bs) / n`, no `__builtin_expect`).
  `@[noinline]` is deliberate: it keeps the bounds branch out of the Lean IR of the caller (an
  inlined branch in a `for` loop over a tuple of accumulators cost the loop the reuse of its state
  cells, an allocation per element, `c28dd63`). Lean only stops inlining: clang still inlines the
  specialisation, which is in the caller's C file (the linked `forAllBenchmark` has no call to it).
- C check (2026-10-21, scratch file outside the repository, `lake env lean -c`; the rank-3
  tail-recursive `UInt64` loop over `Buffer Float` with `getD`, the same with `get!`, and a rank-3
  `for` loop): the loop calls the specialised `getDImpl`, whose body is one `lean_is_scalar` test, a
  compare against `lean_sarray_size(bs) / 8` (a shift), `lean_unbox` and the inline `memcpy` read;
  per element no `lean_nat_*`, boxing, `lean_apply_*` or allocation besides the benchmark's own
  `flat.toNat` (`lean_uint64_to_nat`, also in the `FloatArray` loop). The `for` loop keeps the
  reset/reuse of its state cells. In the linked benchmark the machine code of every `getD` loop is
  the one of its `FloatArray` counterpart (`lean_float_array_get`) except for the bound: `mov
  size; shr $3; cmp` instead of one `cmp size, i` (the `ByteArray` stores its size in bytes).
- Cost of that bound: 6–7% in the tightest loop (see the s31.3 table under Phase 2 results, row
  `tail recursive 0...h(n,n,n) UInt64`, ~1.5 ns per element). A C microbenchmark (outside the
  repository) built from the exact Lean-generated C of the two loops reproduces it (1.05–1.07; an
  identical copy of the `FloatArray` loop: 0.99–1.00), and no form of the bound removes it:
  multiplying (`i < SIZE_MAX / n && i * n + n <= size`, or the unguarded `i * n + n <= size`),
  `__builtin_expect` (same machine code) and `get!` (no `0.0` materialised) all measure 1.05–1.07.
  The loop is limited by front-end throughput and the extra ALU op is there in every form. The
  residual is accepted as a documented exception to rule 9 (owner, 2026-10-21; see "Exceptions to
  rule 9" under Phase 2 results).

**`Tensor X I` on `ArrayType`** (`NumLean/Data/Tensor/Basic.lean`, step s8). `structure Tensor X I
{Ks K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]` has
`data : Ks` and `size_data : ArrayType.size data = nI * nX` (a Prop; `K^[n]` is `Tensor K (Fin n)`
with `size = n * 1`). API:
- Unchanged names, restated: `offset`, `size`, `shape`, `rank`, `get`, both `GetElem`/`SetElem`
  instances, `getElem_eq_get`, `getElem_mk` (now takes the size proof), `getComp`
  (`ArrayType.get`), `getComp_getElem_eq_get`, `set` (size kept by `HasFlatRepr.size_set`),
  `getElem_set_eq/ne`, `LawfulSetElem`, `ext`, `extComp`, `replicate`, `getElem_replicate`,
  `Inhabited`, `ofVector`, `get_ofVector`, `ToString`. New helpers: `offset_add_width_le_nI_mul`,
  `offset_add_width_le_size`, `index_lt_size`.
- `ofFn f := ⟨HasFlatRepr.ofFn nI (fun k => f (fromFin k)), _⟩`: no `[Inhabited X]`, no fill and
  overwrite; `getElem_ofFn`. `ofVector` no longer needs `[Inhabited X]` (`getElem_ofVector`).
- Spec view: `toVector xs := Vector.ofFn fun k => xs[(fromFin k : I)]`, `getElem_toVector`,
  `toVector_ofVector`, `ofVector_toVector`, `toVector_injective`.
- Flat views (need `[HasDefaultFlatRepr K Ks]`): `flat : Tensor X I → Tensor K (Fin (nI * nX))` and
  `ofFlat` share `data` (only the size proof changes; both `@[inline]`); `data_flat`, `data_ofFlat`,
  `flat_ofFlat`, `ofFlat_flat` (all `rfl`); `getElem_flat : (flat xs)[k] = ArrayType.get xs.data k _`.
- Flat access: `@[inline] Tensor.uget xs (i : USize) (h : i.toNat < nI * nX) : K` and `Tensor.uset xs
  i x h : Tensor X I` (through `ArrayType.uget`/`uset`), with `uget_eq`, `data_uset`,
  `uget_uset_eq/ne`, `uget_eq_getElem_flat` and `flat_uset : flat (xs.uset i x h) = set (flat xs)
  ⟨i.toNat, h⟩ x`.
- In statements `xs[i]` needs the index type spelled out when `I` is not fixed by the tensor (the
  `UntypedIndex` instance makes `I'` ambiguous): write `(ofVector (I := I) xs)[i]`, `xs[(fromFin k : I)]`.

C check (owner standard 3; 2026-10-20, `lake env lean --root=/tmp/s8check -c` on a scratch file
outside the repo with a local `instance : HasDefaultFlatRepr Float (Buffer Float) := {}`), loops at
`Tensor Float (Fin n)`:
- `uget` sum loop and `uset`/`uget` scale loop (`USize` index, `unsafe` with `lcProof`): bare `goto`
  loops: `lean_usize_dec_lt`, `lean_usize_add`, `lean_usize_shift_left i 3`, one inline
  `__builtin_memcpy` read (and write with the `lean_is_exclusive` check), unboxed `double` accumulator
  and scalar. No `lean_nat_*`, boxing, `lean_apply_*` or allocation per element.
- The element forms `xs[(⟨i, _⟩ : Fin n)]` and `xs.set ⟨i, _⟩ (a * xs.get ⟨i, _⟩)` with a `Nat` loop
  index: the element offset `toFin i * nX` is folded to `lean_usize_of_nat i` and a shift (`nX = 1`),
  then the same inline memcpy read/write; the only `lean_nat_*` are the `Nat` loop counter's own
  `lean_nat_dec_lt`/`lean_nat_add`. A kernel that wants no `Nat` at all uses `uget`/`uset`.

**`TensorType Ks`** (`NumLean/Interfaces/TensorType.lean`, step s9). `class TensorType (Ks : Type)
{K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks]`; the last binder makes `Tensor K (Fin n)`
(`K^[n]`) live in `Ks`. Methods take and return `Tensor K (Fin n)`, so sizes stay in the signatures:
- `copyGather {m n width} (src : Tensor K (Fin (n * width))) (srcMap : Tensor.LookupMap m n) :
  Tensor K (Fin (m * width))`: **no destination argument** (the spec ignored it); the output is
  allocated without a fill. `Vector.copyGather src map` (`NumLean/Data/Vector/TensorType/CopyGather.lean`)
  and `Vector.getElem_copyGather` lost their `dst` too; the `VectorType.copyGather*` loops are deleted.
- `copySlice src srcMap dst dstMap hdst`, `copySliceSelf data srcMap dstMap hdst h`,
  `swapSliceSelf data map map' hmap hmap' h`: same layout arguments as before.
- Laws against the `Vector` specs through `Tensor.toVector`: `toVector_copyGather :
  (copyGather src srcMap).toVector = Vector.copyGather src.toVector srcMap`, and
  `toVector_copySlice/_copySliceSelf/_swapSliceSelf` the same way.
- Derived `@[simp]` read lemmas on `Nat` indices `xs[idx]'h` (through `UntypedIndex (Fin n) Nat`):
  `TensorType.getElem_copyGather` (at `block * width + component`), `getElem_copySlice`,
  `getElem_copySliceSelf`, `getElem_swapSliceSelf` (replacing the `VectorType.get` forms
  `get_*`). Helper in `Tensor/Basic.lean`: `Tensor.getElem_nat_eq_getElem_toVector`.
- The `TensorType (Vector α)` instance is deleted.

Generic instance (`NumLean/Data/ArrayType/TensorType.lean`): `instance [ArrayType Ks K]
[HasDefaultFlatRepr K Ks] : TensorType Ks`, lawful for every storage (`Buffer Float` included).
`ArrayType.copyGather` is `ArrayType.ofFnBlocks m width srcMap.get (fun b j => ArrayType.get
src.data (b * width + j) _)` (block value = source block, no fill); `ArrayType.copySlice`,
`copySliceSelf` and `swapSliceSelf` are logically the `Vector` `for_all` specs run through
`Tensor.toVector`/`Tensor.ofVector`, so their laws are `Tensor.toVector_ofVector`. Helper
`Tensor.getElem_eq_arrayType_get` (entry `i` of a scalar tensor is `ArrayType.get data i`). Axioms
of the laws: `propext`, `Classical.choice`, `Quot.sound`.

Run-time bodies (step s10, `NumLean/Data/ArrayType/Impl/TensorType.lean`): every method has an
`@[implemented_by]` `unsafe` loop over `ArrayType.uget`/`uset` (the logical definitions and laws are
unchanged). `copySliceImpl`/`copySliceSelfImpl`/`swapSliceSelfImpl` port the `Float64Vector`
kernels generically: `USize` offsets and strides from `loopShape`/`loopStrides`, the axes before
the last loop with `for_all` and recurse (`copySliceRec`, `copySliceSelfRec`, `swapSliceSelfRec`,
`@[specialize]`), the last axis is a count-down `USize` loop advancing both offsets by their strides
(`copyStrided`, `copyStridedSelf`, `swapStrided`, `@[specialize]`). `copyGatherImpl` is one
`ArrayType.ofFnBlocks` on uninitialised memory: block value `srcMap.table.uget i * width`
(`USize`), components `ArrayType.uget src.data (base + j)`. The result tensor is built by
`tensorOfData` (a separate `unsafe` function with `size_data := lcProof`; a `lcProof` whose type
mentions the `unsafe` loops is abstracted into an auxiliary theorem that the kernel rejects with
"deep recursion").

C check (owner standard 3; 2026-10-20, `lake env lean --root=/tmp/s10c -c` on a scratch file outside
the repo with local `HasDefaultFlatRepr Float (Buffer Float)` and `HasDefaultFlatRepr Complex64
(Buffer Complex64)`; `TensorType.copySlice`, `copyGather`, `swapSliceSelf`, `copySliceSelf` called
through the generic instance). Everything is specialised to the storage (no `lean_apply_*` in the
file):
- `copySlice` at `Buffer Float`: the last-axis loop is a bare `goto` loop: `lean_usize_dec_eq` on
  the count, two `lean_usize_add` (offsets), two `<< 3`, one inline `memcpy` read and one inline
  `memcpy` write (with the `lean_is_exclusive` check), unboxed `double`, `lean_usize_sub` on the
  count. At `Buffer Complex64` the same with `<< 4` and two 8-byte reads and writes (re, im). No
  `lean_nat_*`, boxing, `lean_apply_*` or allocation per element. `swapSliceSelf`/`copySliceSelf`
  likewise (two reads, two writes per pair for the swap).
- Per row (outer axes, through `for_all` over a `USize` range): `lean_usize_mul`/`add` for the row
  offsets, and per call of an outer axis one range object (`lean_alloc_ctor(0, 2, 0)`) and the
  `Nat` axis tests `dim + 1 < r` (`lean_nat_add`/`dec_lt`), `shape[dim]!` reads; per call: the
  `loopShape`/`loopStrides` vectors (`Array.mapMUnsafe`). Same as the old `Float64Vector` kernels.
- `copyGather` at `Buffer Float`/`Buffer Complex64`: the nested `ofFnBlocks` loops of s4. Per block:
  `lean_usize_array_uget` of the table and one `lean_usize_mul`. Per element: the inline `memcpy`
  read from `src` and write to the fresh buffer, plus a scalar `lean_usize_to_nat`/`lean_usize_of_nat`
  pair: the `Fin width` component index of the `ofFnBlocks` interface is converted back to `USize`
  (`j.val.toUSize`; no heap allocation, small values are tagged scalars). Removing it would need a
  `USize`-indexed variant of `ArrayType.ofFnBlocks` (an API change, not done). Setup: one
  uninitialised allocation (`lean_alloc_sarray`, no fill).

**Nested tensors, `Reshape`, `NDArray`** (steps s11; `NumLean/Data/Tensor/HasFlatRepr.lean`,
`Reshape.lean`, `NDArray.lean`).
- `instance : HasDefaultFlatRepr (Tensor X I) Ks` and `instHasFlatReprTensor : HasFlatRepr (Tensor X I)
  Ks (nI * nX)` for `Ks : Type` (universe 0, because `ArrayType.ofFnBlocks` takes the block type
  `Tensor X I : Type`). No `[Inhabited K]`, no `[TensorType Ks]`. `getComp xs i = ArrayType.get
  xs.data i`; `get ks off` is one `ArrayType.ofFn (nI * nX) (fun k => ArrayType.get ks (off + k))`;
  `push` is `ArrayType.append ks x.data`; `replicate` and `ofFn` are `ArrayType.ofFnBlocks n (nI * nX)
  f Tensor.blockComp` (the sub-tensor is evaluated once, nothing is filled); `set` is
  `Tensor.writeBlock x.data ks off (nI * nX)`. All laws proved (`toVector`/`fromVector` are
  `toArray`/`ofArray` of the storage).
- `Tensor.writeBlock src ks off j` (logical: fold of `ArrayType.set` that skips out-of-range
  positions, with `size_writeBlock`, `get_writeBlock_of_not_mem`, `get_writeBlock_of_mem`) is
  `@[implemented_by writeBlockImpl]`, an `unsafe` `@[specialize]` `USize` loop over `ArrayType.uget`/
  `uset` (`lcProof` bounds, as the `TensorType` loops of s10).
- `Reshape`: `reindex`, `reshape`, `curry`, `uncurry` reuse `data` (new size proof only; `data_reindex`,
  `data_curry`, `data_uncurry` are `rfl`); no `TensorType`/`Inhabited` binders. `NDArray` stores
  `data : Ks` and `size_data : size data = shape.numel * nX`; `mk?` checks the size, `toNDArray`/
  `toTensor?` need no casts (`size_data_of_shape_eq` carries the shape equation).
- Checked by `#guard`s in a temporary test (nested `Tensor (Tensor Float (Fin 2)) (Fin 3)` at
  `Buffer Float`: `ofFn`, `get`, `set`, `replicate`, `push`, `reindex`, `uncurry`; removed afterwards).

C check (owner standard 3; 2026-10-20, `lake env lean --root=/tmp/s11check -c`, `Buffer Float`):
- `Tensor.writeBlock` (through `Tensor.set` of a `Tensor (Tensor Float (Fin 4)) (Fin 8)`): a bare
  `goto` loop: `lean_usize_dec_lt`, `lean_usize_add`, two `lean_usize_shift_left`, one inline memcpy
  read, one inline memcpy write with the exclusivity check, `lean_usize_add` for the counter. No
  `lean_nat_*`, boxing, `lean_apply_*` or allocation per element. The row offset `i * nX` is one
  `lean_nat_mul` + `lean_usize_of_nat` per call.
- `Tensor.get` of a row (`ArrayType.ofFn` = `Buffer.ofUFn.loop`): inline memcpy read and write per
  element, but the read index `off + k` is Nat arithmetic on scalars (`lean_usize_to_nat`,
  `lean_nat_add`, `lean_usize_of_nat`) per element, because `ArrayType.ofFn` hands the element
  function a `Fin` index. No heap allocation. Removing it needs a `USize`-indexed `ofUFn` in
  `ArrayType` (an API change; not made, same remark as `copyGather` in s10).
- `Tensor.ofFn` of nested tensors: the outer `ofFnBlocks` loop calls the element function once per
  block (`lean_apply_1` of the user's `f`, which is the function itself).

**`TensorRingOps`/`LawfulTensorRingOps` on `Tensor`** (`NumLean/Interfaces/TensorAlgebra.lean`, step
s12). `class TensorRingOps (Ks : Type) (K : Type) [RingOps K] [Star K] [ArrayType Ks K]
[HasDefaultFlatRepr K Ks]` (names and parameter order unchanged, `@[hierarchy_graph algebra_ops]`).
`tensorSum`, `tensorAxpy`, `tensorAxpySelf`, `tensorScal`, `tensorDot`, `tensorMul`, `tensorGemv`,
`tensorGer`, `tensorGemm` have the same implicit sizes, `Layout` arguments and injectivity/
disjointness hypotheses, but take and return `Tensor K (Fin n)` instead of `Ks n`
(e.g. `tensorAxpy a (xs : Tensor K (Fin n)) xmap (ys : Tensor K (Fin m)) ymap hymap : Tensor K (Fin m)`;
`tensorSum`/`tensorDot` return `K`). `LawfulTensorRingOps` (same names as before) states each law
through `Tensor.toVector`: `(tensorAxpy a xs xmap ys ymap h).toVector = Vector.tensorAxpy a
xs.toVector xmap ys.toVector ymap h`, `tensorSum xs xmap = Vector.tensorSum xs.toVector xmap`,
`tensorDot xs xmap ys ymap = Vector.tensorDot xs.toVector xmap ys.toVector ymap`, likewise for
`AxpySelf`, `Scal`, `Mul`, `Gemv`, `Ger`, `Gemm`. The derived lemmas keep their names and are
`getElem` lemmas on `Tensor K (Fin n)` with `Nat` indices: `get_tensorAxpy`, `get_tensorAxpySelf`,
`get_tensorScal`, `get_tensorMul`, `get_tensorGer`, the `_id` variants, `get_tensorGer_rowMajor`,
`tensorSum_eq_sum(')`, `tensorDot_eq_sum(')`, `get_tensorGemv(')`, `get_tensorGemm(')`,
`tensorSum_id`, `tensorDot_id`, `get_tensorGemv_rowMajor`, `get_tensorGemm_rowMajor`; the read side is
`(op ...)[idx]'hidx`, proved through `Tensor.getElem_nat_eq_getElem_toVector` and the `Vector`
lemmas. The `TensorRingOps (Vector K) K` / `LawfulTensorRingOps (Vector K) K` instances and the
`VectorType` import are gone. The instances for `Float`, `Float32`, `Complex64` and the generic
`ArrayType` one come in later steps.

**Generic `TensorRingOps`** (`NumLean/Data/ArrayType/TensorAlgebra.lean`, step s13).
`instance (priority := low) instTensorRingOpsOfArrayType {Ks K} [ArrayType Ks K] [HasDefaultFlatRepr K
Ks] [RingOps K] [Star K] : TensorRingOps Ks K`. **Priority `low`**, so that storage-specific
instances (the `Complex64` native kernels, the later `Float`/`Float32` ones at default priority) are
chosen over it. The nine operations are `ArrayType.tensorSum` … `ArrayType.tensorGemm`: the `Vector`
specifications (`Vector.tensorAxpy`, …) run through `Tensor.toVector`/`Tensor.ofVector`, with the
refinement equations `ArrayType.tensorSum_eq`, `toVector_tensorAxpy`, `toVector_tensorAxpySelf`,
`toVector_tensorScal`, `tensorDot_eq`, `toVector_tensorMul`, `toVector_tensorGemv`,
`toVector_tensorGer`, `toVector_tensorGemm` (each `rfl` or `Tensor.toVector_ofVector`). Only the
operations that need it take `[Star K]` (`tensorDot`); the accumulator `0` of the reductions is
evaluated once per call. `instLawfulTensorRingOpsArray : LawfulTensorRingOps (Array K) K` for
`[HasDefaultFlatRepr K (Array K)] [RingOps K] [Star K]` is the only lawful instance: `Buffer`
storages have none (checked: `LawfulTensorRingOps (Buffer K) K` does not synthesise, while
`TensorRingOps (Buffer K) K` does).

Run-time bodies (step s14, `NumLean/Data/ArrayType/Impl/TensorAlgebra.lean`): all nine operations
have an `@[implemented_by]` `unsafe` loop over `ArrayType.uget`/`uset` (`tensorSumImpl` …
`tensorGemmImpl`), porting the former `Float64Vector` kernels generically. `USize` offsets and
strides from `loopShape`/`loopStrides`, `lcProof` bounds; the axes before the last loop with
`for_all` and recurse (`sumRec`, `dotRec`, `mulAddRec`, `axpyRec`, `axpySelfRec`, `scalRec`,
`mulRec`, `gemvRowsRec`, `gerRowsRec`/`gerColsRec`, `gemmRowsRec`/`gemmColsRec`), the last axis is
a count-down loop advancing the offsets by their strides (`…Strided`). Outer axes first, as the
`for_all` loops, so reductions add in the specification's order; each element is combined exactly
as in the `Vector` spec (`yᵢ + a * xᵢ`, `acc + star xᵢ * yᵢ`, `acc + A * x` without `star` for the
inner sums of gemv/gemm, `alpha * acc + beta * yᵢ`, `Aᵢⱼ + (alpha * xᵢ) * yⱼ`). Constants are
arguments: the accumulator `0` is passed in by the wrappers (`tensorSum`, `tensorDot`) or once per
call as `zero` (gemv/gemm inner sums), `alpha * xᵢ` of ger once per row. `tensorAxpySelf` reads
its sources from the buffer being updated (`axpySelfStrided`; disjointness makes that the original
values), so the buffer stays exclusive; the old `Float64Vector` version passed the payload as a
second argument, which forced a copy on the first write. Every loop `@[specialize]`, every
wrapper `@[inline]`; the result tensor via `tensorOfData` (s10).

C check (owner standard 3; 2026-10-20, `lake env lean --root=/tmp/s14c -c` on a scratch file outside
the repo with local `HasDefaultFlatRepr Float (Buffer Float)`/`HasDefaultFlatRepr Complex64 (Buffer
Complex64)`, calls through `instTensorRingOpsOfArrayType`). No `lean_apply_*` in the file; every
loop specialised:
- `tensorAxpy` at `Buffer Float`: bare `goto` loop: `lean_usize_dec_eq` on the count, two `<< 3`,
  two inline `memcpy` reads, `lean_float_mul`/`lean_float_add` on unboxed `double` (`a` unboxed),
  one inline `memcpy` write (with the `lean_is_exclusive` check), two `lean_usize_add`,
  `lean_usize_sub`. At `Buffer Complex64`: `<< 4`, four 8-byte reads, the complex product written
  out as four `lean_float_mul` and `sub`/`add` on `double`s, two 8-byte writes; `a` stays a boxed
  `Complex64` read by `lean_ctor_get_float` per element (no allocation). No `lean_nat_*`, boxing or
  allocation per element in either.
- `tensorDot` at `Buffer Float`: returns `double`; per element two `lean_usize_add`, two `<< 3`, two
  inline `memcpy` reads, `lean_float_mul`, `lean_float_add` (`star` on `Float` compiles away).
- `tensorGemv` at `Buffer Float`: the inner sum (`mulAddStrided`) is the same loop as the dot;
  the row loop (`gemvRowsStrided`) calls it once per row and does `alpha * acc + beta * y` on
  `double`s with one inline read and write per row. Per row, not per element: the `Nat` axis tests of
  `mulAddRec` (`dim + 1 < r`, `shape[dim]!`). Per call: the `loopShape`/`loopStrides` vectors.
These match the shape of the former `Float64Vector` kernels (which multiplied `i * stride` per
element; the new loops add the stride instead).

Usability note: `TensorRingOps.tensorAxpy …` at a concrete storage does not elaborate as written (the
class's `[RingOps K] [Star K]` parameters are implicit `{}` binders of the projections and stay
unassigned while the instance is searched); the scratch file passed them as `inferInstance`. The
derived tensor operations of later steps should go through binders `[TensorRingOps Ks K]` or
supply them.

**`TensorScatterAddOps` on `Tensor`** (steps s15; `NumLean/Interfaces/TensorScatter.lean`,
`NumLean/Data/ArrayType/TensorScatter.lean`). `class TensorScatterAddOps (Ks : Type) (K : Type) [Add K]
[ArrayType Ks K] [HasDefaultFlatRepr K Ks]` with `tensorScatterAdd {m n r shape} (src : Tensor K (Fin
n)) srcMap (dst : Tensor K (Fin m)) dstMap : Tensor K (Fin m)` (no injectivity of `dstMap`);
`LawfulTensorScatterAddOps` states `(tensorScatterAdd src srcMap dst dstMap).toVector =
Vector.tensorScatterAdd src.toVector srcMap dst.toVector dstMap`, and `TensorScatterAddOps.
toVector_tensorScatterAdd` restates it for a lawful instance. The `Vector` instances are deleted.
Generic `instance (priority := low) instTensorScatterAddOpsOfArrayType` (same priority reasoning as
`TensorRingOps`): the logical `ArrayType.tensorScatterAdd` is `ofVector (Vector.tensorScatterAdd …)`,
`@[implemented_by tensorScatterAddImpl]` with the `unsafe` `@[specialize]` loops `scatterRec` (outer
axes, `for_all`) and `scatterStrided` (last axis, count-down, `ArrayType.uget`/`uset`), a port of the
`Float64Vector` kernel. `instLawfulTensorScatterAddOpsArray` is the only lawful instance (`Array K`),
float storages stay without one (the accumulation order is observable).

C check (owner standard 3; 2026-10-20, `lake env lean --root=/tmp/s15check -c`, `Buffer Float`, the
method called under `[TensorScatterAddOps Ks K]` binders): `scatterStrided` is a bare `goto` loop:
`lean_usize_dec_eq` on the count, two `lean_usize_shift_left` by 3, two inline memcpy reads (dst, src),
`lean_float_add` on unboxed doubles, one inline memcpy write with the exclusivity check,
`lean_usize_add`/`sub` for the offsets and counter. No `lean_nat_*`, boxing, `lean_apply_*` or
allocation per element (the `Nat` axis tests and the range object are per axis pass). As with
`TensorRingOps`, calling `TensorScatterAddOps.tensorScatterAdd` directly at a concrete storage does not
elaborate (the `[Add K]` binder of the method is not filled in); call it under instance binders.

**Views** (step s16; `NumLean/Data/Tensor/View.lean`; `SliceNotation.lean` elaborates unchanged).
`View`, `InjectiveView`, `BijectiveView` take `[ArrayType Ks K]`. The data movement and arithmetic
(`InjectiveView.set`/`fill`/`+`/`-`/`neg`/`•`, `View.dot`/`sum`, `vecMatMulAdd`/`matVecMulAdd`/
`matMulAdd`) run the scalar kernels (`TensorType.copySlice`, `TensorRingOps.*`) on `Tensor.flat` of
the data with the `nX`-expanded linearised layouts as before, and rebuild the tensor with
`Tensor.ofFlat` (no copy); the section variables need `[HasDefaultFlatRepr R Rs]` for the scalar
type. `fill` builds its source with `(Tensor.replicate x).flat`; `vecMatMul`/`matVecMul`/`matMul`
start from `Tensor.ofFlat (Tensor.replicate 0)` (the zero accumulator is the gemv/gemm input, one
write per element). **`View.extract`** no longer does `replicate default` + `copySlice`: it is one
`Tensor.ofFn` over the flat components, each read from `x.data.flat` through the linearised layout
at the multi-index of the flat position (`fromFin`, `Layout` evaluation), then `Tensor.ofFlat`. So
nothing is filled and overwritten and `extract` needs no `[Inhabited]`/`[TensorType]`; the price is
the layout evaluation (div/mod per axis) per element instead of the strided `USize` loop of
`copySlice`. A fast version would need a gather-by-layout constructor in `TensorType` (new method
and law); not added. Checked on `Buffer Float` (temporary test, removed): identity and transposed
views extract to the expected flat contents.

**Gather, scatter, ragged, bucket** (step s17). `Tensor.gather xs map := ofFlat (TensorType.copyGather
(width := nX) xs.flat map)`: the result is allocated by the kernel (no destination, no `[Inhabited K]`);
`gather_access` is proved from `TensorType.getElem_copyGather` and `Tensor.getElem_eq_arrayType_get`
(so `Gather.lean` imports `NumLean.Data.ArrayType.TensorType`). Binders: `[ArrayType Ks K]
[HasDefaultFlatRepr K Ks] [TensorType Ks]`. `Tensor.scatterAdd` is the restated
`TensorScatterAddOps.tensorScatterAdd` on `Tensor K (Fin n)` directly (the layout casts to `n * 1` are
gone). `Ragged` and `Bucket` only change binders (`Ks : Type`, `[ArrayType Ks K]`); `Bucket` drops
`[Inhabited K]`.

**Tensor arithmetic** (step s18; `NumLean/Data/Tensor/Algebra/Ops.lean`, `VMul.lean`). Binders:
`{Ks : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks]` (the scalar default repr is needed for
`Tensor.flat`/`ofFlat`; `TensorRingOps Ks K` needs `Ks : Type`). `instZero`/`instOne` are
`ArrayType.replicate (nI * nX) 0/1` with `size_data := ArrayType.size_replicate ..` (`zero_def`,
`one_def` are `rfl`). `+`, `-`, `•`, `Axpy`, `Neg`, `AddMonoidOps`/`AddGroupOps`, `RNorm` and the
normed ops keep their definitions: the kernels run on `x.flat` with `Layout.id h(nI * nX)` and the
result is `Tensor.ofFlat` of the kernel output (no copy; `flat`/`ofFlat` are free at run time since a
`Tensor` is its `data`). The operand order of `+`/`-` (`tensorAxpy 1 y.flat _ x.flat _`) is kept, so the
left operand is updated in place when exclusive; `add_def`, `sub_def`, `smul_def`, `axpy_def`,
`neg_def`, `rnorm_def` are `rfl`. VMul: `dot x y := tensorDot x.flat map y.flat map` with the single
`Inner` instance and `dot_def`; `vecMatMul`/`matVecMul`/`matMul` take `Tensor R _` operands, start
from `Tensor.replicate 0` for the output (read by `beta = 0`, so it must hold finite values) and
return `ofFlat (tensorGemv/tensorGemm …)`; the `VMul` instances are unchanged.

**Tensor equivalences and `AdjointSpace`** (step s20; `NumLean/Data/Tensor/Algebra/Equiv.lean`,
`AdjointSpace.lean`). Binders `{Ks : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks]`. `finvecEquiv`
(inverse `Tensor.ofFn`, no `Inhabited X`), `finvecEquiv_zero/add/neg/sub/smul`, the public
`getElem_matVecMul_fin`/`getElem_vecMatMul_fin`/`getElem_matMul_fin` and `finvecEquiv_vecMatMul/
matVecMul/matMul` keep their names and statements; their proofs are those of the private `…_fin`
lemmas of `Lawful.lean` (s19), i.e. through the flat views (`getElem_ofFlat_scalar`,
`getElem_eq_getElem_flat_scalar`, `get_tensorGemv`/`get_tensorGemm'`) with the layout helper
lemmas copied as private lemmas of `Equiv.lean`. `requiv_rnorm_eq_norm₂` is unchanged apart from
binders. The aggregators `NumLean.Data.Tensor.Algebra` and `NumLean.Data.Tensor` (including `Notation`
and `Ops`) build.

**`RealModelOps`, `ℝ` and `ℂ` on `Array`** (step s21). `class RealModelOps (R : Type) (Rs : outParam
Type) extends ROps R, ArrayType Rs R, HasDefaultFlatRepr R Rs, TensorType Rs, TensorRingOps Rs R,
Axpy R R`. `HasDefaultFlatRepr R Rs` is now a parent (it has no fields): `TensorType Rs` needs it to be
stated, and the old stand-alone `instance [RealModelOps R Rs] : HasDefaultFlatRepr R Rs` is replaced by
the parent projection, so `Rs` is still the default storage of `R`. `LawfulRealModelOps` extends
`LawfulROps R, LawfulTensorRingOps Rs R` (unchanged shape), `LawfulDataRealModelOps`/`LawfulRealModel`
likewise; the examples at the end of `Interfaces/RealModel.lean` (`AddGroupOps`, `SMul`,
`NormedAddCommGroup`, `NormedSpace` of `R^[10]`) elaborate unchanged. `HasDefaultFlatRepr ℝ (Array ℝ)`
(`Data/Scalars/Real.lean`), `instRealModelOpsReal : RealModelOps ℝ (Array ℝ)` and
`instLawfulRealModelReal` (`Real/RealModel.lean`, from the generic `TensorType`/`TensorRingOps`
instances and `instLawfulTensorRingOpsArray`), `instHasDefaultFlatReprComplex : HasDefaultFlatRepr ℂ
(Array ℂ)` (`Real/ComplexModel.lean`). Examples in `Real/RealModel.lean`: `NormedAddCommGroup` and
`InnerProductSpace` of `Tensor ℝ (Fin 3)` and `Tensor ℂ (Fin 3)`.

**`Float` and `Float32` on `Buffer`** (step s22). `instance : HasDefaultFlatRepr Float (Buffer Float)`
(`Float64/HasFlatRepr.lean`), `instance : RealModelOps Float64 (Buffer Float)` with `toAxpy :=
inferInstance` (`Float64/RealModel.lean`), `instance : HasDefaultFlatRepr Float32 (Buffer Float32)`
(`Float32/HasFlatRepr.lean`). `TensorType`, `TensorRingOps` and `TensorScatterAddOps` are the generic
`ArrayType` instances; the two `HasFlatRepr` files import `NumLean/Data/ArrayType/TensorType`,
`TensorAlgebra` and `TensorScatter`, so the aggregators `Float64`/`Float32` provide them. There is no
lawful instance at `Buffer` storages (as before). Deleted: `Float64/{Float64Array,Float64Vector,VectorType,
TensorType,TensorAlgebra}.lean`, `Float64/Impl/{TensorType,TensorAlgebra}.lean`,
`Float32/{Float32Array,Float32Vector,VectorType}.lean`; `c/float_array_tensor_ops.c`, its `_test.c`
and the empty `c/float32_array.c`; in `c/scalar_arrays.c` the `float32` instance of
`DEFINE_SCALAR_ARRAY` and `lean_float32_array_{replicate,replicate2,pop,append}`,
`numlean_float_array_{replicate,replicate2,pop,append}` and `lean_float_array_reserve` (the
Int32/Int64/USize functions stay). `lakefile.lean` (the `Float32Array`/`Float64Array` `lean_lib`s) and
`NumLean.lean` are left to the library step; `libNumLeanNative` and `Complex64.NativeKernels` build
with the reduced C.

End-to-end C check (owner standard 3; 2026-10-20, `lake env lean --root=/tmp/s22check -c`, scratch file
with `Tensor Float (Fin n)`: `x + y`, `a • x`, `inner Float x y`, `x[i]`, `Tensor.ofFn`; no local
instance, the real `HasDefaultFlatRepr Float (Buffer Float)` and generic instances):
- `x + y` (`axpyStrided`): bare `goto` loop: `lean_usize_dec_eq` on the count, two shifts by 3, two inline
  memcpy reads, `lean_float_mul`/`add`, one inline memcpy write with the exclusivity check, `USize`
  add/sub of the offsets and counter.
- `a • x` (`scalStrided`): the same with one read, one multiply, one write.
- `inner Float x y` (`dotStrided`): returns an unboxed `double` accumulator; per element two reads, a
  multiply and an add (`star` compiled away).
- `x[i]`: `lean_usize_of_nat i`, shift by 3, one inline memcpy read (the offset `toFin i * nX` folded).
- `Tensor.ofFn`: `Buffer.ofUFn.loop` specialised: per element `lean_usize_to_nat`/`Nat`-to-`Float` of
  the user's body (`i.val.toFloat`) and an inline memcpy write; no allocation.
- No `lean_apply_*` anywhere in the specialised code, no boxing or allocation per element. The
  `lean_nat_*` that remain are the per-axis `dim < r` tests of the `…Rec` functions (per axis pass).
- `Complex64` native kernels (`c/complex64_tensor_ops.c`, `Complex64/NativeKernels.lean`, now
  namespace `NumLean.Complex64.Native`) take the `ByteArray` of a `Buffer Complex64`: borrowed
  inputs read through `(double *) lean_sarray_cptr`, outputs of `gemv`/`gemm`/`realScal`/`realAxpy`
  reused when `lean_is_exclusive` and copied with `lean_copy_byte_array` otherwise. `realScal`,
  `realAxpy` and `realDot` take the element count `n : USize` (in complex elements, `2n` doubles)
  and never read `lean_sarray_size`. Descriptors, evaluation orders and the four-lane `realDot`
  scheme are unchanged. Compiles with `-Wall -Wextra` without warnings. The Lean wrappers follow.
  - Real-action wrappers (step s31.4, `Complex64/RealAction.lean`): `realScalNative`,
    `realAxpyNative` and `realDotNative` are `@[inline]`, and the element count is
    `elemCount bs := bs.usize / ByteRepr.nUSize (X := Complex64)` of the storage's bytes (`=
    Buffer.size = nI * nX`; trailing bytes are dropped by the division) instead of
    `(nI * nX).toUSize`, which cost one `lean_nat_mul` and one `lean_usize_of_nat` per call. C check
    (2026-10-21, scratch file outside the repository, `lake env lean -c`; `a • x`, `Axpy.axpy a x y`
    and `inner Float x y` at `Complex64^[n]`, and `a • x` at `Tensor Complex64 (Fin m × Fin n)`):
    each compiles to `lean_sarray_size`, `lean_usize_shift_right` by 4 and the kernel call, with no
    `lean_nat_*`, no `lean_copy_*` and no `lean_apply_*` in the file.
  - Loop alignment (step s31.4, `c/complex64_tensor_ops.c`): `numlean_complex64_real_scal`,
    `real_axpy` and `real_dot` carry `NUMLEAN_ALIGN_LOOPS`, i.e.
    `__attribute__((optimize("align-loops=64")))` under GCC (empty for other compilers), so their
    inner loops start at a 64-byte boundary (in the s31.4 library: `0x6900`–`0x6917`,
    `0x69c0`–`0x69dd`, `0x6b00`–`0x6b32`, each within 64 bytes). Reason, measured in the reverted
    first s31.4 attempt (`1b4378d`): its 31-byte `real_axpy` loop straddled a 64-byte boundary
    (`0x60b0`–`0x60cf`; the baseline's at `0x9050`–`0x906e` did not), and a C microbenchmark that
    loads both builds of `libNumLeanNative.so` into one process and calls their kernels alternately
    on the same objects measured the 16-element axpy at 27.2–27.9 ns against the baseline's 19.0 ns
    (1.39–1.48), and 1.11–1.15 at 1024 elements; aligned 0.95 and 0.995 (on a Golden Cove P-core a
    short loop that straddles a 64-byte boundary costs extra cycles per iteration). The attribute is
    per function: the file-wide `#pragma GCC optimize` of `c28dd63` changed the code of every
    kernel and slowed the GEMM.
  - GEMM packs the panels of B (step s31.4, owner decision 2026-10-21, option C):
    `numlean_complex64_tensor_gemm` takes the columns of B four at a time (a panel), copies each
    panel into a contiguous scratch buffer (`pack4_rec`: per `k`, in the row-major order of `ks`, the
    four complex entries, 64 bytes; `_Alignas(64)` on the stack up to 64 `k`, `aligned_alloc(64, …)`
    beyond, `lean_internal_panic_out_of_memory` if that fails), and then runs the loop over the rows
    `is` against the packed panel (`dot4p_rec`, which is `dot4_rec` reading the panel
    sequentially). The panel loop is now outermost, so the B offsets and the C column offsets are
    computed once per panel. Every output element is still the sum over `ks` in row-major order from
    `0 + 0i` with the same terms and accumulators, so the results are bitwise those of the unpacked
    kernel; only the order in which the output elements are computed changes. The last `nJ mod 4`
    columns stay unpacked (`dot_rec`). `Tests/Complex64NativeKernels.lean` keeps the bit-exact
    comparison (max diff 0 against the `Vector` reference and the generic loops) and has two new
    cases with 70 `k` (`3x70x9` with a column-major B, and a rank-2 `ks` of `7x10`), so the
    allocated panel is tested too. Diagnosis that led to it (first s31.4 attempt `1b4378d`, scratch
    programs outside the repository): the kernel read B down its columns, one 4 KB row apart, so it
    was bound by the TLB unless B was on 2 MB pages. Lean allocates the 1 MB operands from a
    mimalloc arena (one 1 GB mapping with `MADV_HUGEPAGE`; the machine's THP mode is `madvise`),
    and where the exact-size `Buffer` allocations fall relative to 2 MB boundaries decides which of
    them get huge pages at first touch (the baseline's `FloatArray`s had doubled capacities, 2 MB
    allocations). An `LD_PRELOAD` probe of the kernel in both benchmark executables: A, B and C
    page-aligned with the payload at 24 mod 4096 on both sides, C exclusive (no copy). With the
    operands' 2 MB regions collapsed into huge pages (`madvise(MADV_COLLAPSE)`) both sides took
    16.80–16.85 ms (baseline 16.79–16.86 ms); the collapse added 2 MB of huge pages on the Phase 2
    side (`AnonHugePages` of the arena 12288 → 14336 kB), i.e. one 2 MB region of the operands had
    been on 4 KB pages. With THP disabled for the process (`prctl(PR_SET_THP_DISABLE)`) both were
    on 4 KB pages and within 2% (22.11 / 22.02 ms, 23.56 / 23.10 ms); without either 18.78 against
    17.16 ms. The fix takes the page backing out of the kernel instead of changing `Buffer`'s
    allocation (whose policy is unchanged). Check (2026-10-21, the dlopen microbenchmark above,
    `taskset -c 11`, the same 1 MB objects, best of 5): GEMM 256 17.301 / 17.002 ms and 17.089 /
    16.326 ms (baseline kernel / packed, 0.983 and 0.955); with THP disabled 19.322 / 16.360 ms
    (0.847): the packed kernel takes the same time on 4 KB pages as on huge pages. The packed inner
    loop is SSE2-vectorised by GCC like the old one (8 `mulpd`, 8 `addpd`/`subpd` per `k`). The
    executables' numbers are in the s31.4 table of the Phase 2 results.
- `Complex32` tensors (`Complex32/HasFlatRepr.lean`, `Complex32/RealAction.lean`):
  `HasDefaultFlatRepr Complex32 (Buffer Complex32)`; `TensorType`, `TensorRingOps` and
  `TensorScatterAddOps` are the generic instances. The real action of `Float32` on every tensor in
  `Buffer Complex32`, generic in `X`, `I` (`[HasDefaultFlatRepr X (Buffer Complex32)]
  [HasFlatRepr X (Buffer Complex32) nX]`), with no C kernel: `SMul Float32` is `Buffer.mapInPlace`,
  `Axpy Float32` is `Buffer.zipWithInPlace` written at `y` (both in place when exclusive), and
  `Inner Float32` is `realDot32`, logically a `Fin.foldl` over `Buffer.get` and at run time
  (`implemented_by`) the `unsafe` `@[specialize]` loop `realDot32Loop` over a `USize` counter and
  `Buffer.uget`, accumulating `acc + (re x * re y + im x * im y)` element by element from `0` in index
  order. C check (scratch file `lake env lean --root=… -c`, `scal`/`axpy`/`dotC` at
  `Tensor Complex32 (Fin n)`, plus the library's own `RealAction.c`): the `a • x` and `axpy`
  element loops are specialised `goto` loops: `lean_usize_dec_lt`, `lean_usize_add`, a shift by 3,
  four 4-byte inline `memcpy` reads (two for `x`, two for `y`) and two 4-byte `memcpy` writes (with
  the `lean_is_exclusive` check) on unboxed `float`s, `lean_float32_mul`/`add`; `a` is an unboxed
  `float` argument. `realDot32Loop` has two `memcpy` reads per operand, four `float32` flops and a
  `float` accumulator. No `lean_nat_*`, boxing, `lean_apply_*` or allocation per element; per call
  one `lean_nat_mul` (`nI * nX`) and, when `x` is shared, the single result allocation. `Complex32^[3]`
  elaborates with `+`, `•` (`Complex32` and `Float32`), `Axpy Float32` and `inner Float32` (an
  `example` in `RealAction.lean`). `Complex32Vector` and `Complex32/VectorType` are deleted.

### Phase 2 baseline (before the storage switch)

Reference numbers of rule 9 for the end of this phase: the library at commit `2cec23b`
(`FloatArray`-based `Float64Vector`/`Complex64Vector`/`Float32Array` stacks under `Tensor`, before
any step of the storage switch; `ForAllBenchmark` and `FloatArrayTensorBenchmark` are the fixed
versions of step s1). Date 2026-10-20.

- **Machine:** 12th Gen Intel Core i7-1280P (18 threads), Linux 7.0.0-38, laptop, not pinned, not
  idle: other workflow builds were running (load average 3.7–6.0 during the runs), so absolute
  values are noisy; the comparison after the switch must be run the same way, or the old and new
  numbers re-measured in one session.
- **Toolchain:** Lean v4.34.1, default `lake` build (`lake build <exe>`), executables run from
  `.lake/build/bin` with `LD_LIBRARY_PATH=.lake/build/lib` (one at a time, sequentially).
- **Method:** each of the seven executables ran 5 times; the log of every run is parsed (rows are
  matched by their label) and the table gives, per row, the **median over the 5 runs** of the value
  the executable prints, the **minimum over the 5 runs**, and the spread `max/min` over the runs.
  The unit is per repetition (`bufferBenchmark`, `forAllBenchmark`, `floatArrayTensorBenchmark`,
  `complex64GemvBenchmark`, `tensorOpsBenchmark`) or per access/operation (`prodIndexBenchmark`,
  `scalarCompareBenchmark`). Values printed by the executables are already rounded
  (`complex64GemvBenchmark` prints 2 significant digits for some rows). In `tensorOpsBenchmark` the
  executable itself takes 7 trials per row and prints the median and minimum over them; the table's
  median is the median over runs of those trial medians, the minimum the least trial minimum.
  `tensorOpsBenchmark` rows are timed as loops of `reps` repetitions threaded through their output
  (`n = 4096`: 20000 repetitions; `n = 10^6`: 20; `matVecMul` 256: 400; `matMul` 128: 5), inputs built
  outside the timed region, scalar constants from a run-time value; its source uses only
  `Float^[n]`, `Float32^[n]`, `Complex64^[n]`, `Tensor.ofFn`, `x[i]`, `x[i] := v`, `x + y`, `a • x`,
  `Axpy.axpy`, `inner Float`, `Tensor.matVecMul`, `Tensor.matMul`, so the identical file is run
  after the switch. `Complex64GemvBenchmark`, `FloatArrayTensorBenchmark`, `ForAllBenchmark` use
  internal names (`Complex64Vector`, `FloatArray`, ...) and are ported in this phase (loop shapes
  and workloads unchanged), `BufferBenchmark` keeps core `FloatArray` as its baseline.
- **Pass criterion:** a row of the new storage may be at most 5% above the median here, judged
  against the spread column (rows with a spread above 1.2 are noisy; compare minima or re-run).
- **Remarks.** In `tensorOpsBenchmark` the element loops on `Tensor` are slow today: `sum x[i]` is
  3.4 ns per element at `Float^[10^6]`, against 1.6 ns for the `FloatArray`/`Buffer` loops of
  `bufferBenchmark` (`sum` at 10^7: 1.6 ns), and `Tensor.ofFn` costs 35 ns per element (a
  `replicate` followed by `set` per element). The element-wise `x + y`, `a • x`, `Axpy.axpy`,
  `inner` on `Float^[n]` cost ~1.1–1.6 ns per element at `10^6`. These are
  the rows where the switch may gain (`ofFn` by in-place construction, the element loops by `uget`/`uset`).

#### `bufferBenchmark`

| row | median of runs | min of runs | spread (max/min) |
|---|---|---|---|
| sum Buffer n=4096 | 6.025 µs | 5.818 µs | 1.18 |
| sum FloatArray n=4096 | 5.875 µs | 5.673 µs | 1.25 |
| axpy Buffer n=4096 | 5.502 µs | 5.351 µs | 1.08 |
| axpy FloatArray n=4096 | 5.657 µs | 5.075 µs | 1.14 |
| sum Buffer n=10000000 | 16.4 ms | 15.98 ms | 1.06 |
| sum FloatArray n=10000000 | 16.34 ms | 15.58 ms | 1.07 |
| axpy Buffer n=10000000 | 20.32 ms | 19.33 ms | 1.14 |
| axpy FloatArray n=10000000 | 19.96 ms | 18.98 ms | 1.14 |
| axpyC Buffer n=2048 | 4.486 µs | 4.125 µs | 1.23 |
| axpyC FloatArray n=2048 | 4.343 µs | 3.971 µs | 1.24 |
| axpyC Buffer n=5000000 | 18.75 ms | 18.39 ms | 1.10 |
| axpyC FloatArray n=5000000 | 19.14 ms | 18.52 ms | 1.10 |
| replicate (uninit) n=4096 | 3.142 µs | 3.004 µs | 1.15 |
| replicate (zeroed) n=4096 | 4.483 µs | 4.078 µs | 1.22 |
| ofFn (copy of src) n=4096 | 11.96 µs | 11.78 µs | 1.04 |
| ofUFn (copy of src) n=4096 | 8.876 µs | 8.47 µs | 1.10 |
| push (copy of src) n=4096 | 27.14 µs | 26.21 µs | 1.09 |
| zipWith (allocating) n=4096 | 6.294 µs | 5.996 µs | 1.39 |
| axpy zipWithInPlace n=4096 | 4.253 µs | 4.178 µs | 1.25 |
| axpy uget/uset n=4096 | 5.721 µs | 5.521 µs | 1.18 |
| replicate (uninit) n=10000000 | 10.98 ms | 10.54 ms | 1.31 |
| replicate (zeroed) n=10000000 | 18.59 ms | 17.38 ms | 1.13 |
| ofFn (copy of src) n=10000000 | 32.13 ms | 30.92 ms | 1.09 |
| ofUFn (copy of src) n=10000000 | 23.76 ms | 22.11 ms | 1.19 |
| push (copy of src) n=10000000 | 163.1 ms | 156.5 ms | 1.09 |
| zipWith (allocating) n=10000000 | 23.82 ms | 21.67 ms | 1.17 |
| axpy zipWithInPlace n=10000000 | 32.37 ms | 30.5 ms | 1.09 |
| axpy uget/uset n=10000000 | 33.31 ms | 32.53 ms | 1.08 |
#### `complex64GemvBenchmark`

| row | median of runs | min of runs | spread (max/min) |
|---|---|---|---|
| GEMV 1x1 / Lean impl | 580.8 ns | 525.2 ns | 1.11 |
| GEMV 1x1 / native | 260.5 ns | 209.4 ns | 1.26 |
| GEMV 10x10 / Lean impl | 1.6 µs | 1.4 µs | 1.21 |
| GEMV 10x10 / native | 482.9 ns | 385.6 ns | 1.30 |
| GEMV 32x32 / Lean impl | 7.2 µs | 6.1 µs | 1.20 |
| GEMV 32x32 / native | 2 µs | 1.8 µs | 1.17 |
| GEMV 256x256 / Lean impl | 253 µs | 227.9 µs | 1.18 |
| GEMV 256x256 / native | 101.4 µs | 97.3 µs | 1.08 |
| GEMM 10x10 / Lean impl | 11.9 µs | 11.2 µs | 1.07 |
| GEMM 10x10 / native | 2.7 µs | 2.5 µs | 1.12 |
| GEMM 32x32 / Lean impl | 212 µs | 203.1 µs | 1.09 |
| GEMM 32x32 / native | 58.5 µs | 48.2 µs | 1.28 |
| GEMM 256x256 / Lean impl | 66.9 ms | 60.4 ms | 1.18 |
| GEMM 256x256 / native | 26.7 ms | 22.5 ms | 1.21 |
| scal n = 16 / complex route | 243.1 ns | 221.3 ns | 1.17 |
| scal n = 16 / native | 62.2 ns | 60.3 ns | 1.13 |
| axpy n = 16 / complex route | 319.6 ns | 286.4 ns | 1.16 |
| axpy n = 16 / native | 40.3 ns | 31.9 ns | 1.33 |
| inner n = 16 / complex route | 266.6 ns | 231.6 ns | 1.21 |
| inner n = 16 / native | 38.9 ns | 38 ns | 1.11 |
| scal n = 1024 / complex route | 2.7 µs | 2.6 µs | 1.08 |
| scal n = 1024 / native | 1.6 µs | 1.4 µs | 1.21 |
| axpy n = 1024 / complex route | 3.3 µs | 3.1 µs | 1.19 |
| axpy n = 1024 / native | 1.5 µs | 1.3 µs | 1.15 |
| inner n = 1024 / complex route | 2.7 µs | 2.5 µs | 1.08 |
| inner n = 1024 / native | 795.7 ns | 706 ns | 1.13 |
| scal n = 65536 / complex route | 155.1 µs | 145.1 µs | 1.09 |
| scal n = 65536 / native | 98.2 µs | 89.9 µs | 1.13 |
| axpy n = 65536 / complex route | 200.6 µs | 182.3 µs | 1.11 |
| axpy n = 65536 / native | 149.2 µs | 148.9 µs | 1.05 |
| inner n = 65536 / complex route | 158.3 µs | 154.8 µs | 1.18 |
| inner n = 65536 / native | 106.5 µs | 92.3 µs | 1.31 |
#### `prodIndexBenchmark`

| row | median of runs | min of runs | spread (max/min) |
|---|---|---|---|
| flat FloatArray i*n+j | 6.442 ns | 6.01 ns | 1.17 |
| Tensor x[(i, j)] | 5.887 ns | 5.717 ns | 1.26 |
| Tensor x[(i, j)] Nat idx | 5.967 ns | 5.65 ns | 1.12 |
| flat (i*b+j)*c+k | 15.36 ns | 14.93 ns | 1.07 |
| Tensor x[(i, j, k)] nested | 17.1 ns | 15.89 ns | 1.15 |
| flat via finProdFinEquiv | 82.89 ns | 81.52 ns | 1.06 |
#### `scalarCompareBenchmark`

| row | median of runs | min of runs | spread (max/min) |
|---|---|---|---|
| x ≤ t Float | 16.48 ns | 15.34 ns | 1.14 |
| x ≤ t generic R | 16.39 ns | 15.61 ns | 1.07 |
| x < t ∨ == Float | 16.25 ns | 15.97 ns | 1.14 |
| x < t ∨ == generic R | 16.77 ns | 16.26 ns | 1.03 |
| arith Float | 46.83 ns | 44.31 ns | 1.08 |
| arith generic R | 47.3 ns | 44.96 ns | 1.10 |
| argMax FloatArray | 5.625 ns | 5.548 ns | 1.05 |
| argMax Tensor R | 7.529 ns | 7.453 ns | 1.02 |
#### `forAllBenchmark`

| row | median of runs | min of runs | spread (max/min) |
|---|---|---|---|
| tail recursive 0...n Nat n=1000000 | 6.656 ms | 6.328 ms | 1.08 |
| direct for 0...n Nat n=1000000 | 81.27 ms | 75.22 ms | 1.11 |
| for_all 0...n Nat n=1000000 | 81.66 ms | 77.83 ms | 1.13 |
| tail recursive 0...n UInt64 n=1000000 | 2.906 ms | 2.828 ms | 1.04 |
| direct for 0...n UInt64 n=1000000 | 82.08 ms | 77.33 ms | 1.16 |
| for_all 0...n UInt64 n=1000000 | 82 ms | 78.47 ms | 1.08 |
| tail recursive 0...h(n,n,n) Nat n=100 | 12.73 ms | 12.16 ms | 1.09 |
| direct nested 0...h(n,n,n) Nat n=100 | 86.19 ms | 79.06 ms | 1.15 |
| for_all 0...h(n,n,n) Nat n=100 | 203.7 ms | 192.7 ms | 1.12 |
| tail recursive 0...h(n,n,n) UInt64 n=100 | 2.953 ms | 2.922 ms | 1.05 |
| direct nested 0...h(n,n,n) UInt64 n=100 | 84.78 ms | 82.61 ms | 1.05 |
| for_all 0...h(n,n,n) UInt64 n=100 | 217.5 ms | 212.3 ms | 1.07 |
#### `floatArrayTensorBenchmark`

| row | median of runs | min of runs | spread (max/min) |
|---|---|---|---|
| matmul direct nested loops | 66.5 ms | 66 ms | 1.20 |
| matmul HTuple range | 67 ms | 66 ms | 1.03 |
| dense inner3 direct nested loops | 2.016 ms | 2 ms | 1.02 |
| dense inner3 direct UInt64 uget loops | 281.2 µs | 281.2 µs | 1.06 |
| dense inner3 HTuple range | 4.438 ms | 4.359 ms | 1.04 |
| dense inner3 HTuple enum range | 4.844 ms | 4.797 ms | 1.05 |
| dense inner3 HTuple UInt64 uget range | 2.891 ms | 2.828 ms | 1.72 |
| dense inner3 HTuple UInt64 foldRange uget | 281.2 µs | 281.2 µs | 1.11 |
| dense inner3 HTuple UInt64 for_all uget | 29.27 ms | 28.72 ms | 1.16 |
| dense inner3 HTuple UInt64 foldStepRange uget | 2.891 ms | 2.844 ms | 1.08 |
| dense inner3 HTuple UInt64 shape direct uget | 296.9 µs | 281.2 µs | 1.33 |
| dense inner3 Vector range | 47.11 ms | 46.09 ms | 1.11 |
| dense inner3 Vector enum range | 47.83 ms | 46.84 ms | 1.55 |
#### `tensorOpsBenchmark`

| row | median of runs | min of runs | spread (max/min) |
|---|---|---|---|
| Float Tensor.ofFn n=4096 | 142.2 µs | 126.6 µs | 1.16 |
| Float sum x[i] n=4096 | 15.42 µs | 13.65 µs | 1.13 |
| Float set x[i] := v n=4096 | 17.01 µs | 14.56 µs | 1.12 |
| Float x + y n=4096 | 5.708 µs | 4.955 µs | 1.36 |
| Float a • x n=4096 | 4.317 µs | 3.84 µs | 1.14 |
| Float Axpy.axpy a x y n=4096 | 6.154 µs | 5.377 µs | 1.16 |
| Float inner Float x y n=4096 | 6.28 µs | 5.836 µs | 1.09 |
| Float32 sum x[i] n=4096 | 23.83 µs | 22.9 µs | 1.08 |
| Float32 set x[i] := v n=4096 | 29.94 µs | 25.51 µs | 1.10 |
| Complex64 sum x[i] n=4096 | 20.77 µs | 19.59 µs | 1.12 |
| Complex64 set x[i] := v n=4096 | 28.63 µs | 24.8 µs | 1.23 |
| Complex64 x + y n=4096 | 12.24 µs | 10.3 µs | 1.32 |
| Complex64 c • x n=4096 | 11.38 µs | 8.775 µs | 1.59 |
| Float Tensor.ofFn n=1000000 | 34.99 ms | 29.99 ms | 1.55 |
| Float sum x[i] n=1000000 | 3.432 ms | 3.147 ms | 1.54 |
| Float set x[i] := v n=1000000 | 4.217 ms | 3.625 ms | 1.61 |
| Float x + y n=1000000 | 1.524 ms | 1.27 ms | 1.60 |
| Float a • x n=1000000 | 1.06 ms | 976.9 µs | 1.26 |
| Float Axpy.axpy a x y n=1000000 | 1.561 ms | 1.27 ms | 1.30 |
| Float inner Float x y n=1000000 | 1.463 ms | 1.292 ms | 1.16 |
| Float32 sum x[i] n=1000000 | 5.887 ms | 4.955 ms | 1.19 |
| Float32 set x[i] := v n=1000000 | 7.223 ms | 6.344 ms | 1.06 |
| Complex64 sum x[i] n=1000000 | 5.234 ms | 4.706 ms | 1.14 |
| Complex64 set x[i] := v n=1000000 | 7.071 ms | 6.601 ms | 1.13 |
| Complex64 x + y n=1000000 | 3.386 ms | 3.147 ms | 1.08 |
| Complex64 c • x n=1000000 | 2.551 ms | 2.443 ms | 1.05 |
| Float matVecMul n=256 | 83.28 µs | 78.66 µs | 1.08 |
| Float matMul n=128 | 3.862 ms | 3.494 ms | 1.09 |

### Phase 2 results (after the storage switch)

Rule 9 comparison of the switched library with the baseline above. Date 2026-10-20.

- **Machine and toolchain:** as for the baseline: 12th Gen Intel Core i7-1280P laptop, Linux
  7.0.0-38, Lean v4.34.1, default `lake` builds, other workflow builds running.
- **Why the recorded baseline is not compared directly.** The i7-1280P is a hybrid CPU: CPUs 0–11
  are the threads of the six P-cores, 12–19 are E-cores (the workflow's affinity is 0–17). An
  unpinned run lands on either kind, and runs of identical code differed by up to a factor 2
  between runs (the spreads of 1.2–1.6 above). A 5% criterion needs old and new measured in one
  session, which the baseline subsection allows.
- **Output resolution (s31.1).** Two benchmarks printed too coarsely for 5%:
  `Benchmarks/Complex64GemvBenchmark.lean` printed 2 significant digits (`1.3 µs`, steps of 8%),
  `Benchmarks/FloatArrayTensorBenchmark.lean` timed with `IO.monoMsNow` (rows of 125–300 µs in
  62.5 µs steps). Now `fmt` prints ns with one decimal below `1e3 ns`, µs with three decimals below
  `1e6 ns` and ms with three decimals above, and `timeRun` takes its start and stop times from
  `IO.monoNanosNow` (per-run time still in ms, now at ns resolution; the `IO.monoMsNow` salt and
  tokens, the loops and the checksums are unchanged). Row labels are unchanged.
- **Baseline executables.** Rebuilt in a scratch copy outside the repository from the sources of
  commit `7c810dd` (the library of `2cec23b` plus the s2 benchmark), extracted with `git archive`,
  with `.lake/packages` linked to the shared package directory (no Mathlib rebuild). The copy
  differs from `7c810dd` only by the same two output patches, applied identically to its
  `Complex64GemvBenchmark.lean` and `FloatArrayTensorBenchmark.lean` (checked with `diff -rq`).
- **Method.** Per round and executable, the baseline (B) and the Phase 2 (N) executable run back
  to back, the order alternating between rounds. Both are pinned to the same P-core thread with
  `taskset -c 10`, each with `LD_LIBRARY_PATH` set to its own `.lake/build/lib`. Each pair starts
  once the 1-minute load average is below 6, waiting at most 5 minutes. At least 5 rounds of all
  seven executables. Rows are parsed by label as for the baseline.
- **Columns:** recorded baseline (the median in the tables above); baseline median this session;
  Phase 2 median; **paired ratio** = median over the rounds `r` of `N_r / B_r` (slow phases of the
  machine cancel); **ratio of minima** = minimum of N over minimum of B (in `tensorOpsBenchmark`
  the minima of the per-trial minima); spread `max/min` over the rounds, B / N. Rows that exist only
  after the switch (the `[Buffer Float]` rows of `forAllBenchmark` and `floatArrayTensorBenchmark`)
  have no baseline row: for them the same-run ratio to their `FloatArray` row, as the median over
  the rounds of `Buffer_r / FloatArray_r` and as the ratio of their minima.
- **Criterion.** A row of a replaced path is a regression when both its paired ratio and its ratio
  of minima exceed 1.05, confirmed by 3 extra rounds of its executable. For rows that exist only
  after the switch the same test applies to their same-run ratios. Reference rows are rows of
  code this phase did not change (core `FloatArray` loops, scalar code, the `FloatArray` rows of
  `bufferBenchmark`); the range of their ratios is the noise band of the method.

**Run (s31.2), 2026-10-20 23:42 to 2026-10-21 01:20, HEAD = s31.1 (`3689e24`).** Both sides were
up to date (`lake build` of the seven executables in the worktree, `lake build --no-build` in the
copy); the copy differed from `7c810dd` only by the two output patches. Deviations from the method
above, all forced by the machine during the run:

- **CPU 11 instead of 10** (the other thread of the same P-core). In a first 5-round run pinned to
  CPU 10 (discarded), the reference rows varied 0.5–2.5 between rounds at a low load average: the
  scheduler put other workflows' processes on CPU 10 (4–36% busy while nothing of this run was
  running), while the odd threads stayed idle. The gate was tightened accordingly: each pair waits
  until both threads of the core were below 15% busy over 3 s and the load average is below 6
  (at most 10 minutes). Every run's wall, user and system time was recorded (`/usr/bin/time`);
  runs longer than 2 s had a CPU share of at least 0.945 (the lowest: `scalarCompareBenchmark`,
  2.6 s, start-up included), so none was preempted for long.
- **A suspend:** the laptop suspended at 23:44:40 for about 44 minutes during the Phase 2 run of
  `forAllBenchmark` in round 1 (journal); that pair is excluded, so `forAllBenchmark` has 7 rounds.
- **Throttling:** after the resume (AC power, battery charging at 56%, `balanced` profile,
  `powersave` governor) the machine throttled, and other workflows' builds came and went (load
  average up to 17 during rounds 6–7). The second run of a pair and long runs were slower: the
  `prodIndexBenchmark` reference rows of rounds 1–3 were 1.1–1.2 when the Phase 2 executable ran
  second and 0.8–0.9 when it ran first. Rounds 6–8, the 3 extra rounds of the criterion, continue the
  alternation with a 5 s pause before every run, so the 8 rounds are balanced (4 baseline-first,
  4 Phase 2-first; `forAllBenchmark` 3 and 4). They ran for all seven executables.

The tables follow, one per executable; they pool all valid rounds (8; `forAllBenchmark` 7).

#### `bufferBenchmark` (8 paired rounds)

| row | recorded baseline | baseline, this session | Phase 2 | paired ratio | ratio of minima | spread B / N | same run vs `FloatArray` (paired; minima) |
|---|---|---|---|---|---|---|---|
| sum Buffer n=4096 | 6.025 µs | 2.817 µs | 3.627 µs | 1.100 | 1.053 | 5.19 / 2.53 | 0.990; 1.015 |
| sum FloatArray n=4096 *(reference)* | 5.875 µs | 2.825 µs | 3.581 µs | 1.072 | 1.147 | 4.95 / 2.85 | – |
| axpy Buffer n=4096 | 5.502 µs | 2.639 µs | 3.414 µs | 1.061 | 1.148 | 6.60 / 3.71 | 0.978; 0.981 |
| axpy FloatArray n=4096 *(reference)* | 5.657 µs | 2.715 µs | 3.471 µs | 1.055 | 1.140 | 6.08 / 3.10 | – |
| sum Buffer n=10000000 | 16.4 ms | 8.645 ms | 9.238 ms | 1.026 | 1.020 | 4.32 / 2.09 | 1.019; 1.013 |
| sum FloatArray n=10000000 *(reference)* | 16.34 ms | 8.682 ms | 9.29 ms | 1.021 | 1.056 | 4.53 / 2.03 | – |
| axpy Buffer n=10000000 | 20.32 ms | 11.55 ms | 11.9 ms | 1.007 | 0.979 | 3.77 / 1.83 | 0.972; 0.984 |
| axpy FloatArray n=10000000 *(reference)* | 19.96 ms | 12.02 ms | 12.74 ms | 1.001 | 0.998 | 3.70 / 1.91 | – |
| axpyC Buffer n=2048 | 4.486 µs | 2.584 µs | 2.641 µs | 1.022 | 1.311 | 5.16 / 2.57 | 1.043; 1.038 |
| axpyC FloatArray n=2048 *(reference)* | 4.343 µs | 2.4 µs | 2.531 µs | 1.018 | 1.244 | 4.54 / 2.67 | – |
| axpyC Buffer n=5000000 | 18.75 ms | 11.6 ms | 11.25 ms | 0.975 | 0.939 | 2.76 / 1.92 | 0.970; 0.961 |
| axpyC FloatArray n=5000000 *(reference)* | 19.14 ms | 11.84 ms | 11.48 ms | 0.961 | 1.005 | 2.54 / 2.01 | – |
| replicate (uninit) n=4096 *(Phase 1 code)* | 3.142 µs | 1.858 µs | 1.799 µs | 0.940 | 1.188 | 3.69 / 2.72 | – |
| replicate (zeroed) n=4096 *(Phase 1 code)* | 4.483 µs | 2.52 µs | 2.439 µs | 1.015 | 1.182 | 3.01 / 2.71 | – |
| ofFn (copy of src) n=4096 *(Phase 1 code)* | 11.96 µs | 7.04 µs | 6.689 µs | 1.003 | 1.155 | 3.12 / 2.84 | – |
| ofUFn (copy of src) n=4096 *(Phase 1 code)* | 8.876 µs | 5.074 µs | 4.972 µs | 1.033 | 1.177 | 3.18 / 3.12 | – |
| push (copy of src) n=4096 *(Phase 1 code)* | 27.14 µs | 14.58 µs | 14.48 µs | 1.033 | 1.155 | 3.11 / 2.89 | – |
| zipWith (allocating) n=4096 *(Phase 1 code)* | 6.294 µs | 3.462 µs | 3.507 µs | 1.037 | 1.134 | 3.41 / 4.48 | – |
| axpy zipWithInPlace n=4096 *(Phase 1 code)* | 4.253 µs | 2.348 µs | 2.391 µs | 1.042 | 1.151 | 3.65 / 4.93 | – |
| axpy uget/uset n=4096 *(Phase 1 code)* | 5.721 µs | 3.013 µs | 3.05 µs | 1.033 | 1.168 | 3.63 / 4.57 | – |
| replicate (uninit) n=10000000 *(Phase 1 code)* | 10.98 ms | 7.011 ms | 7.063 ms | 1.037 | 1.061 | 2.24 / 2.88 | – |
| replicate (zeroed) n=10000000 *(Phase 1 code)* | 18.59 ms | 11.72 ms | 11.65 ms | 1.010 | 1.065 | 2.12 / 2.65 | – |
| ofFn (copy of src) n=10000000 *(Phase 1 code)* | 32.13 ms | 18.59 ms | 18.42 ms | 1.057 | 1.146 | 3.41 / 5.38 | – |
| ofUFn (copy of src) n=10000000 *(Phase 1 code)* | 23.76 ms | 14.28 ms | 13.82 ms | 1.042 | 1.151 | 3.37 / 5.81 | – |
| push (copy of src) n=10000000 *(Phase 1 code)* | 163.1 ms | 99.07 ms | 91.5 ms | 0.992 | 1.188 | 8.34 / 6.43 | – |
| zipWith (allocating) n=10000000 *(Phase 1 code)* | 23.82 ms | 13.8 ms | 14.21 ms | 1.049 | 1.019 | 12.75 / 3.70 | – |
| axpy zipWithInPlace n=10000000 *(Phase 1 code)* | 32.37 ms | 21.06 ms | 21.41 ms | 1.047 | 1.108 | 9.20 / 3.18 | – |
| axpy uget/uset n=10000000 *(Phase 1 code)* | 33.31 ms | 22.13 ms | 21.86 ms | 1.018 | 1.126 | 11.44 / 3.42 | – |

#### `complex64GemvBenchmark` (8 paired rounds)

This table is from s31.2; it is superseded by the s31.4 table after it.

| row | recorded baseline | baseline, this session | Phase 2 | paired ratio | ratio of minima | spread B / N | same run vs `FloatArray` (paired; minima) |
|---|---|---|---|---|---|---|---|
| GEMV 1x1 / Lean impl | 580.8 ns | 347.9 ns | 174.1 ns | 0.492 | 0.549 | 3.61 / 2.06 | – |
| GEMV 1x1 / native | 260.5 ns | 160.1 ns | 131.9 ns | 0.798 | 0.874 | 3.40 / 2.07 | – |
| GEMV 10x10 / Lean impl | 1.6 µs | 1.013 µs | 514.7 ns | 0.507 | 0.570 | 2.93 / 2.02 | – |
| GEMV 10x10 / native | 482.9 ns | 312.4 ns | 270.1 ns | 0.920 | 1.184 | 2.59 / 1.66 | – |
| GEMV 32x32 / Lean impl | 7.2 µs | 4.712 µs | 2.912 µs | 0.743 | 0.869 | 2.42 / 1.63 | – |
| GEMV 32x32 / native | 2 µs | 1.309 µs | 1.097 µs | 0.986 | 1.161 | 2.27 / 1.64 | – |
| GEMV 256x256 / Lean impl | 253 µs | 162.6 µs | 119.3 µs | 0.818 | 1.006 | 2.00 / 1.64 | – |
| GEMV 256x256 / native | 101.4 µs | 68.83 µs | 53.83 µs | 0.919 | 1.173 | 2.00 / 1.63 | – |
| GEMM 10x10 / Lean impl | 11.9 µs | 7.686 µs | 3.889 µs | 0.597 | 0.722 | 1.91 / 1.60 | – |
| GEMM 10x10 / native | 2.7 µs | 1.805 µs | 1.519 µs | 0.978 | 1.031 | 1.83 / 1.67 | – |
| GEMM 32x32 / Lean impl | 212 µs | 137.6 µs | 85.98 µs | 0.736 | 0.785 | 1.77 / 1.74 | – |
| GEMM 32x32 / native | 58.5 µs | 35.08 µs | 33.05 µs | 0.974 | 1.011 | 1.95 / 1.79 | – |
| GEMM 256x256 / Lean impl | 66.9 ms | 37.84 ms | 34.81 ms | 0.918 | 0.927 | 1.70 / 1.98 | – |
| GEMM 256x256 / native | 26.7 ms | 15.47 ms | 16.67 ms | 1.133 | 1.120 | 1.67 / 1.89 | – |
| scal n = 16 / complex route | 243.1 ns | 139.2 ns | 111 ns | 0.810 | 0.782 | 1.62 / 1.94 | – |
| scal n = 16 / native | 62.2 ns | 32.75 ns | 26.15 ns | 0.793 | 0.810 | 1.79 / 1.93 | – |
| axpy n = 16 / complex route | 319.6 ns | 177.2 ns | 108.8 ns | 0.609 | 0.603 | 1.68 / 1.82 | – |
| axpy n = 16 / native | 40.3 ns | 24.35 ns | 36.75 ns | 1.416 | 1.293 | 1.75 / 2.29 | – |
| inner n = 16 / complex route | 266.6 ns | 159.1 ns | 147.8 ns | 0.942 | 0.989 | 1.92 / 1.85 | – |
| inner n = 16 / native | 38.9 ns | 24.05 ns | 24.75 ns | 1.043 | 1.087 | 1.95 / 1.87 | – |
| scal n = 1024 / complex route | 2.7 µs | 1.59 µs | 1.321 µs | 0.829 | 0.835 | 1.95 / 2.01 | – |
| scal n = 1024 / native | 1.6 µs | 1.023 µs | 766.5 ns | 0.728 | 0.734 | 1.83 / 2.12 | – |
| axpy n = 1024 / complex route | 3.3 µs | 1.746 µs | 1.621 µs | 0.830 | 0.795 | 1.83 / 2.15 | – |
| axpy n = 1024 / native | 1.5 µs | 787.7 ns | 858.7 ns | 0.998 | 0.919 | 1.67 / 2.21 | – |
| inner n = 1024 / complex route | 2.7 µs | 1.389 µs | 1.462 µs | 0.962 | 0.857 | 1.58 / 2.31 | – |
| inner n = 1024 / native | 795.7 ns | 411.2 ns | 429.4 ns | 0.983 | 0.867 | 1.59 / 2.19 | – |
| scal n = 65536 / complex route | 155.1 µs | 83.72 µs | 76.57 µs | 0.874 | 0.767 | 1.61 / 2.12 | – |
| scal n = 65536 / native | 98.2 µs | 51.62 µs | 48.6 µs | 0.871 | 0.755 | 1.63 / 2.02 | – |
| axpy n = 65536 / complex route | 200.6 µs | 110 µs | 112.5 µs | 0.993 | 0.809 | 1.65 / 2.24 | – |
| axpy n = 65536 / native | 149.2 µs | 88.03 µs | 93.22 µs | 1.041 | 0.985 | 1.66 / 2.03 | – |
| inner n = 65536 / complex route | 158.3 µs | 91.05 µs | 103.8 µs | 1.047 | 1.001 | 1.68 / 2.03 | – |
| inner n = 65536 / native | 106.5 µs | 57.84 µs | 72.41 µs | 1.088 | 0.996 | 2.02 / 2.09 | – |

**s31.4: the native rows after the real-action wrappers, their loop alignment and the packed GEMM
(2026-10-21 09:14–09:18, CPU 10).** Method as above: the worktree's executable and the baseline
copy back to back per round, the order alternating, both pinned with `taskset -c 10` and their own
`LD_LIBRARY_PATH`, each pair gated (CPUs 10 and 11 below 15% busy over 3 s, load average below 6;
the load average was 1.5–3.4), a 5 s pause before every run, `timeout 900` per run; 7 rounds, one
build-and-measure iteration (HEAD plus the `@[inline]`/`elemCount` wrappers, the per-function loop
alignment of the three real-action kernels and the B-panel packing of the GEMM; see the
`Complex64` kernel entry of 'Settled in Phase 2'). Every run's user time was at least 0.99 of its
wall time. Round 7's Phase 2 run was slow as a whole (8.7 s wall against 6.5 s; e.g. `GEMM 256x256
/ Lean impl` 54.2 ms against 38.7–40.9 ms), hence the spreads of 1.3–1.5 on the Phase 2 side; the
paired ratios and the minima are not affected.

| row | recorded baseline | baseline, this session | Phase 2 | paired ratio | ratio of minima | spread B / N |
|---|---|---|---|---|---|---|
| GEMV 1x1 / Lean impl | 580.8 ns | 360.3 ns | 227.5 ns | 0.627 | 0.627 | 1.70 / 1.63 |
| GEMV 1x1 / native | 260.5 ns | 167 ns | 179.5 ns | 1.044 | 1.044 | 1.72 / 1.55 |
| GEMV 10x10 / Lean impl | 1.6 µs | 1.024 µs | 642 ns | 0.629 | 0.628 | 1.75 / 1.71 |
| GEMV 10x10 / native | 482.9 ns | 304 ns | 315.7 ns | 1.038 | 1.038 | 1.93 / 1.39 |
| GEMV 32x32 / Lean impl | 7.2 µs | 4.593 µs | 3.444 µs | 0.750 | 0.748 | 1.04 / 1.35 |
| GEMV 32x32 / native | 2 µs | 1.298 µs | 1.304 µs | 1.004 | 1.006 | 1.06 / 1.40 |
| GEMV 256x256 / Lean impl | 253 µs | 165.8 µs | 144.2 µs | 0.869 | 0.870 | 1.06 / 1.30 |
| GEMV 256x256 / native | 101.4 µs | 65.54 µs | 65.53 µs | 1.000 | 1.002 | 1.07 / 1.28 |
| GEMM 10x10 / Lean impl | 11.9 µs | 7.58 µs | 4.585 µs | 0.606 | 0.606 | 1.01 / 1.32 |
| GEMM 10x10 / native | 2.7 µs | 1.783 µs | 1.756 µs | 0.980 | 0.989 | 1.06 / 1.30 |
| GEMM 32x32 / Lean impl | 212 µs | 138.1 µs | 103.1 µs | 0.747 | 0.749 | 1.10 / 1.37 |
| GEMM 32x32 / native | 58.5 µs | 37.19 µs | 36.15 µs | 0.972 | 0.976 | 1.09 / 1.33 |
| GEMM 256x256 / Lean impl | 66.9 ms | 43.39 ms | 38.8 ms | 0.900 | 0.904 | 1.12 / 1.40 |
| **GEMM 256x256 / native** | 26.7 ms | 17.22 ms | 16.29 ms | **0.950** | **0.952** | 1.18 / 1.31 |
| scal n = 16 / complex route | 243.1 ns | 159.1 ns | 124.1 ns | 0.778 | 0.778 | 1.03 / 1.32 |
| scal n = 16 / native | 62.2 ns | 38 ns | 26.2 ns | 0.696 | 0.739 | 1.19 / 1.31 |
| axpy n = 16 / complex route | 319.6 ns | 211.2 ns | 128.2 ns | 0.608 | 0.611 | 1.01 / 1.37 |
| **axpy n = 16 / native** | 40.3 ns | 27.2 ns | 26.8 ns | **0.985** | **0.993** | 1.03 / 1.39 |
| inner n = 16 / complex route | 266.6 ns | 177.3 ns | 178.9 ns | 1.017 | 1.023 | 1.02 / 1.35 |
| inner n = 16 / native | 38.9 ns | 25.9 ns | 26.8 ns | 1.038 | 1.031 | 1.07 / 1.31 |
| scal n = 1024 / complex route | 2.7 µs | 1.729 µs | 1.532 µs | 0.887 | 0.889 | 1.07 / 1.38 |
| scal n = 1024 / native | 1.6 µs | 1.01 µs | 854.3 ns | 0.846 | 0.866 | 1.13 / 1.30 |
| axpy n = 1024 / complex route | 3.3 µs | 2.119 µs | 1.855 µs | 0.874 | 0.880 | 1.13 / 1.43 |
| axpy n = 1024 / native | 1.5 µs | 967.3 ns | 962.1 ns | 0.994 | 0.995 | 1.19 / 1.50 |
| inner n = 1024 / complex route | 2.7 µs | 1.726 µs | 1.735 µs | 1.005 | 1.008 | 1.06 / 1.26 |
| inner n = 1024 / native | 795.7 ns | 504.8 ns | 504.1 ns | 0.999 | 0.996 | 1.14 / 1.55 |
| scal n = 65536 / complex route | 155.1 µs | 100.5 µs | 90.15 µs | 0.898 | 0.898 | 1.11 / 1.39 |
| scal n = 65536 / native | 98.2 µs | 61.54 µs | 54.08 µs | 0.884 | 0.905 | 1.06 / 1.46 |
| axpy n = 65536 / complex route | 200.6 µs | 127.7 µs | 122.5 µs | 0.953 | 0.972 | 1.16 / 1.49 |
| axpy n = 65536 / native | 149.2 µs | 99.34 µs | 98.98 µs | 0.996 | 1.003 | 1.09 / 1.37 |
| inner n = 65536 / complex route | 158.3 µs | 100.8 µs | 102 µs | 1.012 | 1.010 | 1.00 / 1.35 |
| inner n = 65536 / native | 106.5 µs | 64.42 µs | 67.98 µs | 1.044 | 1.018 | 1.21 / 1.29 |

Every row has both ratios at most 1.05; the closest are `GEMV 1x1 / native` (1.044, 1.044; 1.042,
1.046 in the first s31.4 attempt), `inner n = 65536 / native` (1.044, 1.018), `GEMV 10x10 /
native` (1.038, 1.038) and `inner n = 16 / native` (1.038, 1.031). **`GEMM 256x256 / native`**:
16.26–16.36 ms in rounds 1–6 (21.26 ms in the slow round 7) against the baseline's 17.09–17.56 ms
(19.3 and 20.2 ms in rounds 5 and 4), paired 0.950, minima 0.952; before the packing it was 1.098,
1.098 in every round of the first s31.4 attempt. With THP disabled for both processes
(`prctl(PR_SET_THP_DISABLE)` launcher, 2 pairs, same pinning and gate) the Phase 2 row stays at
16.42 and 16.43 ms while the baseline's goes to 20.54 and 19.50 ms: the packed kernel no longer
depends on the page backing of its operands. **`axpy n = 16 / native`**: paired 0.985, minima
0.993 (1.416, 1.293 in s31.2; 1.092, 1.082 in the first s31.4 attempt with the wrappers alone).

#### `prodIndexBenchmark` (8 paired rounds)

| row | recorded baseline | baseline, this session | Phase 2 | paired ratio | ratio of minima | spread B / N | same run vs `FloatArray` (paired; minima) |
|---|---|---|---|---|---|---|---|
| flat FloatArray i*n+j *(reference)* | 6.442 ns | 3.314 ns | 3.452 ns | 1.163 | 1.187 | 2.16 / 2.26 | – |
| Tensor x[(i, j)] | 5.887 ns | 3.128 ns | 3.459 ns | 1.215 | 1.317 | 2.26 / 2.42 | – |
| Tensor x[(i, j)] Nat idx | 5.967 ns | 3.235 ns | 3.509 ns | 1.193 | 1.396 | 2.34 / 2.22 | – |
| flat (i*b+j)*c+k *(reference)* | 15.36 ns | 8.6 ns | 9.362 ns | 1.125 | 1.167 | 2.08 / 2.23 | – |
| Tensor x[(i, j, k)] nested | 17.1 ns | 9.184 ns | 9.821 ns | 1.109 | 1.149 | 2.16 / 2.19 | – |
| flat via finProdFinEquiv *(reference)* | 82.89 ns | 46.96 ns | 52.6 ns | 1.129 | 1.166 | 2.12 / 2.31 | – |

#### `scalarCompareBenchmark` (8 paired rounds)

| row | recorded baseline | baseline, this session | Phase 2 | paired ratio | ratio of minima | spread B / N | same run vs `FloatArray` (paired; minima) |
|---|---|---|---|---|---|---|---|
| x ≤ t Float *(reference)* | 16.48 ns | 8.829 ns | 8.759 ns | 0.995 | 1.014 | 1.97 / 2.11 | – |
| x ≤ t generic R *(reference)* | 16.39 ns | 9.395 ns | 9.551 ns | 1.103 | 1.068 | 1.82 / 1.96 | – |
| x < t ∨ == Float *(reference)* | 16.25 ns | 9.319 ns | 9.732 ns | 1.016 | 1.012 | 2.06 / 1.90 | – |
| x < t ∨ == generic R *(reference)* | 16.77 ns | 9.805 ns | 9.878 ns | 1.003 | 1.004 | 2.44 / 1.83 | – |
| arith Float *(reference)* | 46.83 ns | 28.16 ns | 29.43 ns | 0.991 | 0.836 | 3.14 / 1.92 | – |
| arith generic R *(reference)* | 47.3 ns | 29.03 ns | 32.23 ns | 1.064 | 0.850 | 2.45 / 2.28 | – |
| argMax FloatArray *(reference)* | 5.625 ns | 3.536 ns | 4.216 ns | 1.108 | 1.019 | 2.27 / 2.32 | – |
| argMax Tensor R | 7.529 ns | 4.661 ns | 5.87 ns | 1.176 | 1.044 | 2.12 / 2.38 | – |

#### `forAllBenchmark` (7 paired rounds)

The `[Buffer Float]` rows of this table are from s31.2 (checked reads through the benchmark-local
`bgetD`, rows timed one after the other); they are superseded by the s31.3 table after it.

| row | recorded baseline | baseline, this session | Phase 2 | paired ratio | ratio of minima | spread B / N | same run vs `FloatArray` (paired; minima) |
|---|---|---|---|---|---|---|---|
| tail recursive 0...n Nat n=1000000 *(reference)* | 6.656 ms | 3.672 ms | 3.328 ms | 0.913 | 1.283 | 8.80 / 4.49 | – |
| tail recursive [Buffer Float] 0...n Nat n=1000000 | – | – | 3.484 ms | – | – | – / 5.56 | 1.011; 0.871 |
| direct for 0...n Nat n=1000000 *(reference)* | 81.27 ms | 48.89 ms | 44.12 ms | 0.935 | 0.879 | 7.05 / 6.71 | – |
| direct for [Buffer Float] 0...n Nat n=1000000 | – | – | 49.5 ms | – | – | – / 3.96 | 1.062; 1.074 |
| for_all 0...n Nat n=1000000 *(reference)* | 81.66 ms | 46.69 ms | 51.06 ms | 0.938 | 1.047 | 6.33 / 3.27 | – |
| for_all [Buffer Float] 0...n Nat n=1000000 | – | – | 51.31 ms | – | – | – / 2.26 | 0.990; 1.087 |
| tail recursive 0...n UInt64 n=1000000 *(reference)* | 2.906 ms | 2 ms | 1.781 ms | 0.821 | 1.159 | 6.96 / 2.58 | – |
| tail recursive [Buffer Float] 0...n UInt64 n=1000000 | – | – | 1.75 ms | – | – | – / 2.58 | 0.982; 0.963 |
| direct for 0...n UInt64 n=1000000 *(reference)* | 82.08 ms | 61.31 ms | 52.34 ms | 0.899 | 0.899 | 3.99 / 4.36 | – |
| direct for [Buffer Float] 0...n UInt64 n=1000000 | – | – | 55.33 ms | – | – | – / 6.21 | 1.044; 1.294 |
| for_all 0...n UInt64 n=1000000 *(reference)* | 82 ms | 53.7 ms | 63.08 ms | 1.320 | 1.552 | 4.43 / 7.73 | – |
| for_all [Buffer Float] 0...n UInt64 n=1000000 | – | – | 55.44 ms | – | – | – / 5.74 | 0.881; 1.184 |
| tail recursive 0...h(n,n,n) Nat n=100 *(reference)* | 12.73 ms | 7.484 ms | 8.719 ms | 1.529 | 1.746 | 4.22 / 9.14 | – |
| tail recursive [Buffer Float] 0...h(n,n,n) Nat n=100 | – | – | 9.469 ms | – | – | – / 10.29 | 1.019; 1.004 |
| direct nested 0...h(n,n,n) Nat n=100 *(reference)* | 86.19 ms | 44.67 ms | 70.44 ms | 1.673 | 1.777 | 4.22 / 7.99 | – |
| direct nested [Buffer Float] 0...h(n,n,n) Nat n=100 | – | – | 115.6 ms | – | – | – / 3.52 | 1.684; 1.818 |
| for_all 0...h(n,n,n) Nat n=100 *(reference)* | 203.7 ms | 119.1 ms | 121.8 ms | 1.023 | 1.412 | 4.97 / 1.66 | – |
| for_all [Buffer Float] 0...h(n,n,n) Nat n=100 | – | – | 176.3 ms | – | – | – / 4.02 | 1.264; 1.164 |
| tail recursive 0...h(n,n,n) UInt64 n=100 *(reference)* | 2.953 ms | 1.438 ms | 2 ms | 1.391 | 1.281 | 11.91 / 3.74 | – |
| tail recursive [Buffer Float] 0...h(n,n,n) UInt64 n=100 | – | – | 2.203 ms | – | – | – / 3.65 | 1.153; 1.183 |
| direct nested 0...h(n,n,n) UInt64 n=100 *(reference)* | 84.78 ms | 40.73 ms | 59.89 ms | 1.236 | 1.045 | 8.55 / 6.94 | – |
| direct nested [Buffer Float] 0...h(n,n,n) UInt64 n=100 | – | – | 116.6 ms | – | – | – / 6.65 | 1.649; 1.720 |
| for_all 0...h(n,n,n) UInt64 n=100 *(reference)* | 217.5 ms | 106.2 ms | 150.1 ms | 0.955 | 0.893 | 7.08 / 2.88 | – |
| for_all [Buffer Float] 0...h(n,n,n) UInt64 n=100 | – | – | 145.8 ms | – | – | – / 7.39 | 1.261; 1.292 |

**s31.3: `Buffer.getD` and paired timing (2026-10-21 01:27–01:45, CPU 10).** The six checked reads
of the `[Buffer Float]` rows are now `xs.getD flat 0.0` (library `Buffer.getD`, see 'Settled in
Phase 2'); `bgetD` is deleted. Only the worktree's executable was run, 5 times, pinned with
`taskset -c 10`, each run gated as above (CPUs 10 and 11 below 15% busy over 3 s, load average
below 6; every run had wall = user time, so none was preempted).

- **Iteration 1** (rows timed one after the other, as in s31.2): the four `bgetD` regressions were
  gone, but the same-run ratios still moved by up to 1.7 between runs on identical machine code
  (`direct for 0...n UInt64`: 0.78–1.70). A per-second monitor of CPU 10 during a run showed the
  cause: its clock moved between 1.6 and 3.6 GHz within one execution (power limits shared with
  the other workflows' builds; CPU 11 idle). Rows of one pair run seconds apart, so they saw
  different clocks. Two rows were above 1.05 by noise: `direct nested 0...h(n,n,n) Nat` 1.090 (its
  machine code is the `FloatArray` loop's plus one `shr`) and `direct for 0...n Nat` 1.066 (no
  `getD`).
- **Iteration 2** (the table): `Benchmarks/ForAllBenchmark.lean` now times each `FloatArray` /
  `[Buffer Float]` pair with `timePair`. Its two bodies run alternately, run by run, and each order
  is used in half of the runs. Every run is timed on the nanosecond clock. The labels, loops,
  64 runs and checksums are unchanged. Each pair now sees the same clock: per-run ratios vary by
  1–5% where they varied by up to 80%.
  Columns: medians over the 5 runs; **same-run ratio** = median over runs of `Buffer_r /
  FloatArray_r`; ratio of the minima; range of the per-run ratios; spread `max/min` over runs.

| row (`FloatArray` vs `[Buffer Float]`) | `FloatArray` | `[Buffer Float]` | same-run ratio | ratio of minima | per-run ratios | spread FA / Buf |
|---|---|---|---|---|---|---|
| tail recursive 0...n Nat n=1000000 | 2.9 ms | 2.899 ms | 1.000 | 0.987 | 0.987–1.001 | 1.29 / 1.30 |
| direct for 0...n Nat n=1000000 | 35.34 ms | 36.76 ms | 1.040 | 1.036 | 1.024–1.041 | 1.64 / 1.65 |
| for_all 0...n Nat n=1000000 | 34.8 ms | 35.27 ms | 1.007 | 1.008 | 0.970–1.014 | 3.00 / 2.99 |
| tail recursive 0...n UInt64 n=1000000 | 1.541 ms | 1.547 ms | 1.004 | 1.004 | 1.000–1.006 | 3.15 / 3.15 |
| direct for 0...n UInt64 n=1000000 | 63.26 ms | 60.59 ms | 0.964 | 0.966 | 0.954–0.996 | 2.88 / 2.97 |
| for_all 0...n UInt64 n=1000000 | 58.85 ms | 57.9 ms | 0.986 | 0.986 | 0.984–1.002 | 3.81 / 3.86 |
| tail recursive 0...h(n,n,n) Nat n=100 | 7.122 ms | 7.405 ms | 1.032 | 1.008 | 1.008–1.040 | 3.36 / 3.41 |
| direct nested 0...h(n,n,n) Nat n=100 | 61.89 ms | 61.88 ms | 0.996 | 0.996 | 0.989–1.004 | 3.49 / 3.48 |
| for_all 0...h(n,n,n) Nat n=100 | 124.1 ms | 126.2 ms | 1.016 | 1.016 | 1.000–1.049 | 2.23 / 2.30 |
| **tail recursive 0...h(n,n,n) UInt64 n=100** | 1.517 ms | 1.62 ms | **1.068** | **1.067** | 1.066–1.075 | 1.75 / 1.77 |
| direct nested 0...h(n,n,n) UInt64 n=100 | 36.11 ms | 36.23 ms | 1.003 | 1.005 | 0.997–1.041 | 1.58 / 1.57 |
| for_all 0...h(n,n,n) UInt64 n=100 | 91.5 ms | 92.43 ms | 1.010 | 1.010 | 1.008–1.018 | 1.66 / 1.67 |

11 of the 12 rows are within 1.05 on both ratios. **`tail recursive [Buffer Float] 0...h(n,n,n)
UInt64` is not: 1.068 / 1.067**, the same in every run. Its loop (about 1.5 ns, 4–5 cycles, per
element) is the `FloatArray` loop's machine code with `mov size; shr $3; cmp` for the bound instead
of one `cmp size, i`. The `ByteArray` holds its size in bytes, and clang cannot hoist the load out of
the loop (it is conditional and the object pointer is not known dereferenceable). The C
microbenchmark of 'Settled in Phase 2' (`Buffer.getD`) reproduces the 1.05–1.07 for every form of
the bound, so a third iteration was not run. Allocation, boxing and `Nat` arithmetic are ruled out
by the C check. The cost is one ALU op per checked read, which only a loop this tight shows.

#### `floatArrayTensorBenchmark` (8 paired rounds)

| row | recorded baseline | baseline, this session | Phase 2 | paired ratio | ratio of minima | spread B / N | same run vs `FloatArray` (paired; minima) |
|---|---|---|---|---|---|---|---|
| matmul direct nested loops *(reference)* | 66.5 ms | 35.79 ms | 28.67 ms | 0.909 | 1.170 | 2.28 / 2.24 | – |
| matmul direct nested loops [Buffer Float] | – | – | 32.41 ms | – | – | – / 2.33 | 1.089; 1.045 |
| matmul HTuple range *(reference)* | 67 ms | 36.6 ms | 30.56 ms | 0.863 | 1.102 | 2.38 / 2.38 | – |
| matmul HTuple range [Buffer Float] | – | – | 32.43 ms | – | – | – / 2.67 | 1.077; 1.049 |
| dense inner3 direct nested loops *(reference)* | 2.016 ms | 1.108 ms | 905.3 µs | 0.873 | 1.045 | 2.50 / 2.74 | – |
| dense inner3 direct nested loops [Buffer Float] | – | – | 941.9 µs | – | – | – / 3.00 | 1.040; 1.023 |
| dense inner3 direct UInt64 uget loops *(reference)* | 281.2 µs | 163.2 µs | 132.5 µs | 0.891 | 1.033 | 2.58 / 2.83 | – |
| dense inner3 direct UInt64 uget loops [Buffer Float] | – | – | 132.6 µs | – | – | – / 2.77 | 1.001; 1.043 |
| dense inner3 HTuple range *(reference)* | 4.438 ms | 2.722 ms | 2.228 ms | 0.937 | 1.038 | 2.48 / 3.20 | – |
| dense inner3 HTuple range [Buffer Float] | – | – | 2.21 ms | – | – | – / 3.60 | 1.004; 0.945 |
| dense inner3 HTuple enum range *(reference)* | 4.844 ms | 2.892 ms | 2.543 ms | 0.986 | 1.096 | 2.69 / 3.01 | – |
| dense inner3 HTuple enum range [Buffer Float] | – | – | 2.727 ms | – | – | – / 2.95 | 1.035; 0.967 |
| dense inner3 HTuple UInt64 uget range *(reference)* | 2.891 ms | 1.716 ms | 1.679 ms | 1.026 | 1.133 | 3.23 / 3.26 | – |
| dense inner3 HTuple UInt64 uget range [Buffer Float] | – | – | 1.625 ms | – | – | – / 3.54 | 0.978; 0.975 |
| dense inner3 HTuple UInt64 foldRange uget *(reference)* | 281.2 µs | 171 µs | 162.1 µs | 0.982 | 1.048 | 3.11 / 2.97 | – |
| dense inner3 HTuple UInt64 foldRange uget [Buffer Float] | – | – | 161.9 µs | – | – | – / 3.27 | 1.000; 1.002 |
| dense inner3 HTuple UInt64 for_all uget *(reference)* | 29.27 ms | 16.38 ms | 15.27 ms | 0.953 | 0.985 | 3.25 / 2.48 | – |
| dense inner3 HTuple UInt64 for_all uget [Buffer Float] | – | – | 14.41 ms | – | – | – / 2.67 | 0.952; 0.973 |
| dense inner3 HTuple UInt64 foldStepRange uget *(reference)* | 2.891 ms | 1.627 ms | 1.34 ms | 0.855 | 0.808 | 2.76 / 2.74 | – |
| dense inner3 HTuple UInt64 foldStepRange uget [Buffer Float] | – | – | 1.343 ms | – | – | – / 2.73 | 1.004; 1.007 |
| dense inner3 HTuple UInt64 shape direct uget *(reference)* | 296.9 µs | 165.2 µs | 133.5 µs | 0.865 | 0.801 | 2.66 / 2.76 | – |
| dense inner3 HTuple UInt64 shape direct uget [Buffer Float] | – | – | 132.5 µs | – | – | – / 2.97 | 0.996; 0.926 |
| dense inner3 Vector range *(reference)* | 47.11 ms | 29.25 ms | 21.7 ms | 0.857 | 0.814 | 2.53 / 2.61 | – |
| dense inner3 Vector range [Buffer Float] | – | – | 21.83 ms | – | – | – / 1.94 | 1.004; 1.202 |
| dense inner3 Vector enum range *(reference)* | 47.83 ms | 24.91 ms | 23.43 ms | 0.951 | 1.068 | 2.76 / 2.15 | – |
| dense inner3 Vector enum range [Buffer Float] | – | – | 24.62 ms | – | – | – / 2.87 | 1.000; 0.884 |

#### `tensorOpsBenchmark` (8 paired rounds)

| row | recorded baseline | baseline, this session | Phase 2 | paired ratio | ratio of minima | spread B / N | same run vs `FloatArray` (paired; minima) |
|---|---|---|---|---|---|---|---|
| Float Tensor.ofFn n=4096 | 142.2 µs | 76.8 µs | 22.26 µs | 0.263 | 0.264 | 1.96 / 2.33 | – |
| Float sum x[i] n=4096 | 15.42 µs | 8.62 µs | 9.783 µs | 1.007 | 1.175 | 2.30 / 2.06 | – |
| Float set x[i] := v n=4096 | 17.01 µs | 9.325 µs | 12.24 µs | 1.268 | 1.165 | 1.82 / 2.16 | – |
| Float x + y n=4096 | 5.708 µs | 3.235 µs | 3.647 µs | 1.035 | 1.071 | 1.70 / 2.13 | – |
| Float a • x n=4096 | 4.317 µs | 2.487 µs | 2.465 µs | 0.953 | 0.908 | 1.67 / 2.12 | – |
| Float Axpy.axpy a x y n=4096 | 6.154 µs | 3.313 µs | 3.295 µs | 0.979 | 0.969 | 1.62 / 2.21 | – |
| Float inner Float x y n=4096 | 6.28 µs | 3.427 µs | 3.488 µs | 0.984 | 1.006 | 1.71 / 1.94 | – |
| Float32 sum x[i] n=4096 | 23.83 µs | 13.84 µs | 8.287 µs | 0.609 | 0.729 | 1.77 / 1.74 | – |
| Float32 set x[i] := v n=4096 | 29.94 µs | 16.85 µs | 11.03 µs | 0.646 | 0.868 | 2.39 / 1.75 | – |
| Complex64 sum x[i] n=4096 | 20.77 µs | 12.1 µs | 8.049 µs | 0.664 | 0.769 | 2.53 / 1.90 | – |
| Complex64 set x[i] := v n=4096 | 28.63 µs | 16.92 µs | 11.82 µs | 0.775 | 0.690 | 3.98 / 2.09 | – |
| Complex64 x + y n=4096 | 12.24 µs | 7.221 µs | 7.008 µs | 0.959 | 0.991 | 2.79 / 2.58 | – |
| Complex64 c • x n=4096 | 11.38 µs | 5.885 µs | 6.512 µs | 0.990 | 0.919 | 1.89 / 2.63 | – |
| Float Tensor.ofFn n=1000000 | 34.99 ms | 25.7 ms | 5.727 ms | 0.231 | 0.237 | 2.41 / 2.19 | – |
| Float sum x[i] n=1000000 | 3.432 ms | 2.267 ms | 2.471 ms | 1.027 | 1.151 | 3.22 / 2.33 | – |
| Float set x[i] := v n=1000000 | 4.217 ms | 2.203 ms | 3.184 ms | 1.132 | 1.293 | 3.33 / 2.32 | – |
| Float x + y n=1000000 | 1.524 ms | 859 µs | 1.054 ms | 1.029 | 1.187 | 4.47 / 2.18 | – |
| Float a • x n=1000000 | 1.06 ms | 642.6 µs | 676.1 µs | 0.871 | 0.957 | 4.61 / 2.11 | – |
| Float Axpy.axpy a x y n=1000000 | 1.561 ms | 876.9 µs | 1.071 ms | 0.990 | 1.118 | 4.23 / 2.20 | – |
| Float inner Float x y n=1000000 | 1.463 ms | 856.3 µs | 1.038 ms | 0.990 | 1.172 | 4.35 / 2.07 | – |
| Float32 sum x[i] n=1000000 | 5.887 ms | 3.473 ms | 2.488 ms | 0.601 | 0.703 | 3.23 / 2.02 | – |
| Float32 set x[i] := v n=1000000 | 7.223 ms | 4.102 ms | 3.042 ms | 0.615 | 0.668 | 2.14 / 2.30 | – |
| Complex64 sum x[i] n=1000000 | 5.234 ms | 2.892 ms | 2.31 ms | 0.701 | 0.681 | 1.91 / 2.33 | – |
| Complex64 set x[i] := v n=1000000 | 7.071 ms | 4.017 ms | 2.991 ms | 0.692 | 0.649 | 2.07 / 2.38 | – |
| Complex64 x + y n=1000000 | 3.386 ms | 2.214 ms | 2.447 ms | 1.048 | 1.043 | 1.95 / 3.32 | – |
| Complex64 c • x n=1000000 | 2.551 ms | 1.67 ms | 1.811 ms | 0.930 | 1.027 | 2.33 / 3.44 | – |
| Float matVecMul n=256 | 83.28 µs | 49.8 µs | 59.32 µs | 0.919 | 1.031 | 2.27 / 2.75 | – |
| Float matMul n=128 | 3.862 ms | 2.187 ms | 2.656 ms | 0.935 | 1.013 | 2.19 / 2.84 | – |

**Noise band** (reference rows, pooled rounds): paired ratio 0.82–1.67, ratio of minima 0.80–1.78,
dominated by `forAllBenchmark`. There the Phase 2 executable runs 2.5 times longer than the
baseline (it has the extra `[Buffer Float]` rows), so its late `FloatArray` rows ran under
sustained throttling: paired 0.82–1.67, minima 0.88–1.78. Without `forAllBenchmark` the band is
paired 0.86–1.16, minima 0.80–1.24: `bufferBenchmark` 0.96–1.07 (minima 1.00–1.24),
`scalarCompareBenchmark` 0.99–1.11 (0.84–1.07), `floatArrayTensorBenchmark` 0.86–1.03
(0.80–1.17), and `prodIndexBenchmark` 1.13–1.16 (1.17–1.19): its unchanged `flat …` rows ran 13–17%
slower on the Phase 2 side throughout this session. The extra rounds alone had a band of 0.66–2.82.
At this noise a 5% difference cannot be decided from the baseline comparison alone. The same-run
ratios (a `[Buffer Float]` row against the `FloatArray` row next to it in the same process) do not
see the machine's state and are the reliable numbers for those rows.

**Exceptions to rule 9 (owner decision 2026-10-21).** Policy, in the owner's words: "A later
rule-9 row whose residual of a few percent is forced by the representation in the same way, shown
the same way (machine code equal to the baseline apart from that op, reproduced by a C
microbenchmark), is recorded as an exception for owner review at the gate without stopping the
run. Anything else that misses rule 9 still stops." 'In the same way' refers to the first row
below; 'shown' means both: the machine code of the row's loop equals the baseline's apart from
that op, and a C microbenchmark built from the Lean-generated C reproduces the residual. Accepted
exceptions:

- `forAllBenchmark` **`tail recursive [Buffer Float] 0...h(n,n,n) UInt64 n=100`** (owner,
  2026-10-21, option A of the s31.3 decision): same-run ratio 1.068, ratio of minima 1.067, per-run
  ratios 1.066–1.075 (s31.3 table). Cause: `Buffer` is a `ByteArray`, which stores its size in
  bytes, so the checked `Nat`-index read `Buffer.getD` needs `mov size; shr $3; cmp` for the bound
  instead of the single `cmp size, i` of `lean_float_array_get`; clang cannot hoist the load out of
  the loop (it is conditional and the object pointer is not known dereferenceable). The loop runs
  at about 1.5 ns per element, so the one extra ALU op shows. Evidence: the C check and the C
  microbenchmark under the `Buffer.getD`/`Buffer.get!` entry of 'Settled in Phase 2' (machine
  code equal to the `FloatArray` loop apart from the bound; every form of the bound measures
  1.05–1.07, an identical copy of the `FloatArray` loop 0.99–1.00).

**Regressions (rule 9 open).** These replaced-path rows have both ratios above 1.05 in the first 5
rounds and in the pooled 8 rounds (the 3 extra rounds confirm). Pooled values first, first 5 rounds
in brackets.

- `complex64GemvBenchmark` **`axpy n = 16 / native`**: paired 1.416, minima 1.293 (1.428, 1.208).
  Path: `Axpy.axpy (r : Float) x y` on `Complex64^[16]` → `Tensor.instAxpyFloatComplex64` →
  `Tensor.realAxpy` → (`implemented_by`) `Tensor.realAxpyNative`, which is not inlined and passes
  `(nI * nX).toUSize` (`lean_nat_mul`, `lean_usize_of_nat`) → `Complex64.Native.realAxpy` →
  `numlean_complex64_real_axpy` (`c/complex64_tensor_ops.c`). The same path at n = 1024 and
  65536 is at 1.00 and 1.04 (paired). The reverted attempt `c28dd63` also found its 6-instruction
  C loop straddling a 64-byte boundary in `libNumLeanNative.so` (1.4 times slower on a P-core than
  aligned, equal on an E-core).
  **Fixed in s31.4** (s31.4 table: paired 0.985, minima 0.993) by the inline wrappers with
  `elemCount` and the per-function loop alignment of the three real-action kernels (see 'Settled
  in Phase 2'). The wrappers alone left it at 1.092, 1.082 (first s31.4 attempt `1b4378d`): the
  cause was the loop placement (C microbenchmark: 1.39–1.48 straddling, 0.95 aligned).
- `complex64GemvBenchmark` **`GEMM 256x256 / native`**: paired 1.133, minima 1.120 (1.145, 1.059).
  Path: `Complex64.tensorGemm` → `Complex64.tensorGemmNative` → `numlean_complex64_tensor_gemm`
  (`dot4_rec`, the B operand read down columns with a 4 KB stride), operands built by `Tensor.ofFn`
  (`Buffer.ofFn`, 1 MB each). The kernel's source differs from the one before the switch only in
  how it takes the data pointers (`(double *) lean_sarray_cptr`) and in the copy function, and the
  Lean wrapper compiles to the same C as before (`c28dd63`); the other native GEMV/GEMM rows have
  paired ratios of at most 0.99.
  Cause (first s31.4 attempt `1b4378d`): the page backing of the exact-size 1 MB `Buffer` operands
  in the allocator's arena (one 2 MB region of them on 4 KB pages, where the baseline's doubled
  2 MB `FloatArray` capacities placed the operands on huge pages), to which the column walk over B
  is sensitive through the TLB; with the same page backing the two sides were equal (operands
  collapsed into huge pages: 16.80–16.85 against 16.79–16.86 ms; THP disabled: within 2%; the
  kernels on the same objects: 1.000). **Fixed in s31.4** (owner decision 2026-10-21, option C)
  by packing each 4-column panel of B into a contiguous scratch buffer before the loop over the
  rows, bit-identical results, `Buffer`'s allocation unchanged: paired 0.950, minima 0.952 (s31.4
  table), and the same 16.4 ms with THP disabled (baseline 19.5–20.5 ms).
- `prodIndexBenchmark` **`Tensor x[(i, j)]`**: paired 1.215, minima 1.317 (1.171, 1.317); and
  **`Tensor x[(i, j)] Nat idx`**: 1.193, 1.396 (1.160, 1.396). Path: `x[(i, j)]` on
  `Float^[m, n]` → `Tensor.get` → `HasFlatRepr.get` (scalar) → `ArrayType.get` → `Buffer.get` →
  `ByteRepr.readElem` (`readElemImpl`: `USize.ofNat i`, i.e. `lean_usize_of_nat`, a scalar test and
  branch) → inline memcpy read; before: `lean_float_array_fget` (`lean_unbox`). Divided by the
  same round's `flat …` reference rows (1.13–1.16 here) the paired ratios are 1.057 and 1.036, the
  1.05–1.06 seen in the quieter runs of `c28dd63`.
- `tensorOpsBenchmark` **`Float set x[i] := v n=4096`**: paired 1.268, minima 1.165 (1.158, 1.110).
  Path: `x[i] := v` on `Float^[n]` → `Tensor.set` → `HasFlatRepr.set` → `ArrayType.set` →
  `Buffer.set` → `ByteRepr.writeElem` (`writeElemImpl`: `lean_usize_of_nat`) → inline memcpy write
  with the exclusivity check; before: `lean_float_array_fset` (`lean_unbox`).
- `forAllBenchmark` **`direct nested [Buffer Float] 0...h(n,n,n) Nat`**: same-run 1.684, minima
  1.818 (1.975, 1.818); **`… UInt64`**: 1.649, 1.720 (1.693, 1.738); **`for_all [Buffer Float]
  0...h(n,n,n) Nat`**: 1.264, 1.164 (1.257, 1.325). Path: the benchmark's checked read `bgetD xs i`
  (`@[inline]`, `if h : i < xs.size then xs.get i h else 0.0`) → `Buffer.size`
  (`lean_byte_array_size`, `lean_nat_shiftr`) and `Buffer.get` → `ByteRepr.readElem`, inside `for`
  and `for_all` loops whose state is a tuple of four `Float`s; the `FloatArray` rows call the
  extern `FloatArray.get!` (`lean_float_array_get`). In the generated C the inlined branch costs
  the loop the reset/reuse of the tuple's cells: three constructor allocations and four boxed
  `Float`s per element (`c28dd63`). `Buffer` has no `get!`/`getD` of its own.
  **Fixed in s31.3** by `Buffer.getD` (s31.3 table: 0.996, 1.003, 1.016; minima 0.996, 1.005,
  1.016).
- `forAllBenchmark` **`tail recursive [Buffer Float] 0...h(n,n,n) UInt64`**: same-run 1.153,
  minima 1.183 (1.142, 1.183). Path: the same `bgetD` in a tail-recursive loop (state in
  registers, no allocation): per element the bound test on boxed `Nat`s (`lean_byte_array_size`,
  `lean_nat_shiftr`, `lean_nat_dec_lt`) and `lean_usize_of_nat`, against one scalar compare in
  `lean_float_array_get`. **After s31.3: 1.068, minima 1.067** (paired timing, every run
  1.066–1.075). Path now: `xs.getD flat.toNat 0.0` → the specialised `Buffer.getDImpl`, which
  clang inlines into the loop. The machine code differs from the `FloatArray` loop only in the
  bound: `mov size; shr $3; cmp` against one `cmp size, i`. The `ByteArray` stores its size in
  bytes, and no form of the bound avoids the extra op (C microbenchmark, 'Settled in Phase 2').
  This row is an **accepted exception to rule 9 (owner, 2026-10-21, option A)**, not open: see
  "Exceptions to rule 9" above.

**Flagged in one view only (first 5 rounds or pooled; not confirmed):** `argMax Tensor R` (pooled
1.176, 1.044; first 5 1.179, 1.146; path `x[i]` → `Buffer.get` → `readElem` as above), `Tensor x[(i, j, k)] nested`
(1.109, 1.149; 1.004, 1.149; normalised 0.980), `Float set x[i] := v n=1000000` (1.132, 1.293;
0.975, 1.241), `Complex64 x + y n=1000000` (1.048, 1.043; 1.102, 1.096), `inner n = 16 / native`
(1.043, 1.087; 0.985, 0.985; within 1.05 in the s31.4 table: 1.038, 1.031); same-run: `matmul direct nested loops [Buffer Float]` (1.089, 1.045;
1.091, 1.071) and `matmul HTuple range [Buffer Float]` (1.077, 1.049; 1.089, 1.067), both reading
with `Buffer.get` → `readElem`; `direct for [Buffer Float] 0...n Nat` (1.062, 1.074; 1.084,
0.997); `for_all [Buffer Float] 0...n Nat` (0.990, 1.087; 1.055, 1.120); `for_all [Buffer Float]
0...h(n,n,n) UInt64` (1.261, 1.292; 0.949, 1.215), the last one also through `bgetD`. The three
`forAllBenchmark` rows are within 1.05 in the s31.3 table (1.040, 1.007, 1.010; minima 1.036,
1.008, 1.010). Every other
replaced-path row is at most 1.05 on at least one ratio; `Tensor.ofFn` (0.23–0.26), the `Float32`
and `Complex64` element loops (0.60–0.78) and the generic Lean GEMV/GEMM (0.49–0.92) are much faster.

**Status (2026-10-21):** rule 9 is open: 9 replaced-path rows are confirmed slower than the
baseline by more than 5% (the native real axpy at n = 16, GEMM 256 native, `Tensor` element reads
and writes at a `Nat` index, and four checked-read loops of `forAllBenchmark`); 10 more are
borderline at this session's noise.

**Status after s31.3 (2026-10-21):** 5 confirmed rows remain open: the native real axpy at n = 16
(`axpy n = 16 / native`), `GEMM 256x256 / native`, the two `Tensor` element reads at a `Nat` index
(`Tensor x[(i, j)]` and `Tensor x[(i, j)] Nat idx`), and the element write `Float set x[i] := v
n=4096`. 1 row is an accepted exception to rule 9: `forAllBenchmark`'s `tail recursive [Buffer
Float] 0...h(n,n,n) UInt64 n=100` (1.068, the byte-size bound of `Buffer.getD`; see "Exceptions to
rule 9" above). 7 rows remain borderline; the three `forAllBenchmark` ones are within 1.05 in the
s31.3 table. Rule 9 stays open for the 5 confirmed rows.

**Status after s31.4 (2026-10-21):** 3 confirmed rows remain open: the two `Tensor` element reads
at a `Nat` index (`Tensor x[(i, j)]` and `Tensor x[(i, j)] Nat idx`) and the element write `Float
set x[i] := v n=4096`. `axpy n = 16 / native` (0.985, 0.993) and `GEMM 256x256 / native` (0.950,
0.952) are fixed, and every `complex64GemvBenchmark` row has both ratios at most 1.05 in the s31.4
table. 1 row is an accepted exception to rule 9 (`forAllBenchmark`'s `tail recursive [Buffer
Float] 0...h(n,n,n) UInt64 n=100`). 6 rows remain borderline (the 7 after s31.3 less `inner n = 16
/ native`, 1.038 and 1.031 in the s31.4 table). Rule 9 stays open for the 3 confirmed rows.

## Phase 3: Documentation, audit, downstream and upstream notes

- `NumLean/Interfaces/README.md`: storage section (rules 1–7 and 10, the quotient, `uget`, inline
  externs, alignment policy).
- Audit: no axioms, no `sorry`, every `unsafe` view documented.
- Findings for downstream (do not edit them): SciLeanReborn (about 20 of 254 files use
  `VectorType`/`HasFlatRepr`/`FloatArray`), NumLeanAD, LeanFMM, LeanFEM: what breaks and the
  replacement for each use.
- Upstream candidates, each with a short rationale: the `Float.Model` pack/unpack lemmas (core);
  an attribute that makes a user type extern-represented; aligned scalar-array allocation.
