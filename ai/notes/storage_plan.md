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
   this note).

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

## Phase 3: Documentation, audit, downstream and upstream notes

- `NumLean/Interfaces/README.md`: storage section (rules 1–7 and 10, the quotient, `uget`, inline
  externs, alignment policy).
- Audit: no axioms, no `sorry`, every `unsafe` view documented.
- Findings for downstream (do not edit them): SciLeanReborn (about 20 of 254 files use
  `VectorType`/`HasFlatRepr`/`FloatArray`), NumLeanAD, LeanFMM, LeanFEM: what breaks and the
  replacement for each use.
- Upstream candidates, each with a short rationale: the `Float.Model` pack/unpack lemmas (core);
  an attribute that makes a user type extern-represented; aligned scalar-array allocation.
