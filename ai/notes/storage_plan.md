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
- Since Phase 2 step s31.5, `readElemImpl`/`writeElemImpl` convert the `Nat` index with
  `NumLean.Bytes.unboxIndex i` (`lean_unbox`, as core's `lean_float_array_fget`/`fset`) instead of
  `i.toUSize` (`lean_usize_of_nat`: a scalar test and a branch to the big-number case). Sound at
  run time: by the bound hypothesis `i * n + n ≤ bs.size`, `i` is below the size of a byte array,
  hence a scalar (with `n = 0` the index does not matter: the offset is `i * 0`).
  `NumLean/Interfaces/ByteRepr.lean` now imports `NumLean.Data.ByteRepr.Native` (which imports only
  `Init`). C check (2026-10-21, scratch file outside the repository, `lake env lean -c`): the
  element read of `s := s + x[(⟨i, h⟩ : Fin n)]` on `Float^[n]` is `lean_unbox(i)`,
  `lean_usize_shift_left` by 3 and one inline memcpy read; the write `x[(⟨i, h⟩ : Fin n)] := v` is
  `lean_unbox(i)`, the shift and the inline memcpy write with the `lean_is_exclusive` check;
  `x[(i, j)]` on `Tensor Float (Fin m × Fin n)` computes the row-major offset `n * i + j` in `Nat`
  (`lean_nat_mul`, `lean_nat_add`), then `lean_unbox`, the shift and the read. No
  `lean_usize_of_nat`, boxing, `lean_apply_*` or allocation per element; the other `lean_nat_*` are
  the `[0:n]` loop counter's own (`lean_nat_dec_lt`, `lean_nat_add`).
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
  `UInt64.toFloat`, not `Nat.toFloat`, in loops. (Superseded at run time by the fast literals
  above: `FastLiterals` removes the pitfall, so this stays only as an upstream note.)

Real axpy on `Buffer Complex64` (2026-10-20) against the same loop on a `FloatArray` with `re, im`
interleaved (the `Complex64Vector` layout), two runs while other workflow builds were running:
`n = 2048` × 20000: 88/90 ms (Buffer) vs 87/93 ms (FloatArray); `n = 5·10^6` × 10: 152/147 ms vs
157/149 ms. Equal within noise; `Float` numbers unchanged by the byte-offset change (axpy 4096:
81/88 vs 82/80 ms; 10^7: 161/170 vs 160/172 ms).

## Phase 2: Storage switch: `ArrayType`, `Tensor`, algebra and kernels on `Buffer`, removal [done]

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
11. **Fast-path standard (owner, 2026-10-20; "owner standard 1–3" in the C checks below).** It
    binds all new storage/tensor code, on top of the `ByteRepr` fast paths of Phase 1 (core commit
    a871c6b, not to be redone):
    1. *Owner standard 1.* `USize` index/offset fast paths go through `ByteRepr.ureadElem`/
       `uwriteElem` or `Buffer.uget`/`uset`, never `Nat` arithmetic per element. The `USize` offset
       arithmetic lives in `unsafe` `implemented_by` bodies with `lcProof` (core's `forIn'Unsafe`
       pattern; arrays are smaller than `USize.size` at run time); the logic keeps `Nat` offsets.
    2. *Owner standard 2.* Instances on the access path are `@[inline]`, and layout arithmetic is
       foldable (no `%` at run time; see the `roundUpImpl` `csimp`).
    3. *Owner standard 3.* For every new fast path, compile a scratch file with `lake env lean -c`,
       check that the element loop has no `lean_nat_*`, boxing, `lean_apply_*` or allocation per
       element, and record the result in this note.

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
by `push` where the size is known. Float constants in kernels can be plain literals: with the fast
literals of core (commit ca94951, Phase 1 notes) they are compile-time constants. Generic code
writes `(0.5 : R)` through `FieldOps.toOfScientific`, never `NNRat.cast`/`Rat.cast`; a new
`FieldOps` instance for a type with its own literals sets `ofScientific := OfScientific.ofScientific`,
otherwise it keeps the default (lawful instances need nothing: the default proof is `rfl`).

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

**Status: all items above are done** (the gate passed, 2026-10-21). `lake build NumLeanAll Tests` and
the seven benchmark executables build with no warnings, `lake exe tests` prints `tests done!`; the
removed types (`VectorType`, `Float64Vector`, `Float32Vector`, `Complex64Vector`, `Complex32Vector`,
`ByteVector` and the `FloatArray` stacks) and their `lean_lib` targets are gone, nothing is bridged
(rule 10), and `FloatArray` remains only in benchmark baseline rows. Rule 9 holds on the final code
(final run s31.5, tables and the one accepted exception below). The gate's three findings are fixed:
`View.extract` has a `USize` run-time body (fix-1-1), nested-tensor `get` is `Tensor.readBlock`
(fix-1-2), and `Tests/TensorReshape.lean` builds on `Array Float` and is imported by `Tests.lean`
(fix-1-3). One scalar `Fin`↔`USize` conversion per element remains in the `ofFnBlocks` loops of
`copyGatherImpl`, `layoutGatherImpl` and `readBlockImpl`. It is a known deviation from rule 11,
point 1 (owner standard 1: no `Nat` arithmetic per element), accepted at the gate as in s10: it acts
on scalars, allocates nothing and is a sign test and a shift under `cc -O3`. Removing it needs a
`USize`-indexed `ofFnBlocks`/`ofUFn` in `ArrayType` (an API change, candidate for Phase 3 or a later
plan).
Tests (s28–s29, fix-1-3): all test modules run on the new storage; `Tests.lean` imports
`Tests.ArrayType`, `Tests.Complex64Buffer`, `Tests.Complex32Tensor`, `Tests.IntegerTensors`,
`Tests.Float32BufferEval` and `Tests.TensorReshape` (the old `Tests.Complex64Vector` and
`Tests.Float32ArrayEval` are renamed to the Buffer ones); native-kernel tests compare bit-exactly
with the `Vector` reference and the generic loops.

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
  xs.data i`; `get ks off` is `Tensor.readBlock ks off h` (logically one `ArrayType.ofFn (nI * nX) (fun k =>
  ArrayType.get ks (off + k))`, run time `readBlockImpl`, see the C check);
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
- `Tensor.readBlock ks off h` (the `get` of the instance) is `@[implemented_by readBlockImpl]`: one
  `ArrayType.ofFnBlocks 1 (nI * nX) (fun _ => off.toUSize) (fun base k => ArrayType.uget ks (base + k.val.toUSize)
  lcProof)` on uninitialised memory, the offset computed once, `size_data := lcProof` (the block lies
  in range by the hypothesis; arrays are smaller than `USize.size`). The logical body is the
  `ArrayType.ofFn` with `ArrayType.get`.
- Checked by `#guard`s (`Tests/FloatTensor.lean`, nested `Tensor (Tensor Float (Fin 3)) (Fin 4)` at
  `Buffer Float`: every component through `nested[i][j]`, and a row updated by `set` without touching the
  original). Earlier (s11) also by a temporary test of `ofFn`, `set`, `replicate`, `push`, `reindex`,
  `uncurry`.

C check (owner standard 3; 2026-10-20, `lake env lean --root=/tmp/s11check -c`, `Buffer Float`):
- `Tensor.writeBlock` (through `Tensor.set` of a `Tensor (Tensor Float (Fin 4)) (Fin 8)`): a bare
  `goto` loop: `lean_usize_dec_lt`, `lean_usize_add`, two `lean_usize_shift_left`, one inline memcpy
  read, one inline memcpy write with the exclusivity check, `lean_usize_add` for the counter. No
  `lean_nat_*`, boxing, `lean_apply_*` or allocation per element. The row offset `i * nX` is one
  `lean_nat_mul` + `lean_usize_of_nat` per call.
- `Tensor.get` of a row (fix-1-2, scratch `/tmp/fix12/Scratch.lean`, `m[i]` on `Tensor (Tensor Float
  (Fin 4)) (Fin 8)`): the element loop is the specialised `Buffer.ofFnBlocks.inner`: `lean_usize_dec_lt`,
  two `lean_usize_add`, a shift by 3, one inline memcpy read and one inline memcpy write with the
  exclusivity check. No `lean_nat_*` (the earlier `lean_nat_add` is gone), no `lean_apply_*`, no
  allocation per element. The `lean_usize_to_nat`/`lean_usize_of_nat` pair of the component index
  (`ofFnBlocks` hands it over as a `Fin`, as in `copyGatherImpl`) remains: scalars, no call on the
  hot path after `cc -O3`. Per call: one `lean_nat_mul` for the row offset `i * nX`.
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
`VectorType` import are gone. The instances for the generic `ArrayType` storage (s13), `Float`,
`Float32` (generic instance on `Buffer`, s22) and `Complex64` (s25) are below.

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
write per element). **`View.extract`** (s16, run-time body redone in fix-1-1). The logical definition is one `Tensor.ofFn`
over the flat components, each read from `x.data.flat` through the linearised layout `View.extractMap`
at the multi-index of the flat position (`fromFin`, `Layout` evaluation), then `Tensor.ofFlat`; it
needs no `[Inhabited]`/`[TensorType]` and nothing is filled and overwritten. Evaluating that per
element is `Nat` div/mod per axis, so `extract` is `@[implemented_by View.extractImpl]`, which calls
the generic `ArrayType.layoutGatherImpl` (`Data/ArrayType/Impl/TensorType.lean`; no new `TensorType`
method was needed). `layoutGatherImpl src map` is one `ArrayType.ofFnBlocks` on uninitialised memory
with one block per row of the last axis of the layout's source shape (for `extract` that is the
component axis of length `nX`; rank 0 is one block of one element via `loopShape`/`loopStrides`).
The block value is the `USize` source offset of the row: `layoutBlockBase` splits the block number
over the extents of the leading axes (`USize` `/` and `%`, once per row) and adds index times stride to
the layout offset. The element function is `ArrayType.uget src.data (base + j * lastStride)`. The
number of rows is a `Nat.fold` over the extents, once per call. The result is wrapped with
`tensorOfData` (size proof `lcProof`, as for the other `unsafe` loops).
C check (scratch file `/tmp/fix11/Scratch.lean`, `lake env lean -c`, `Buffer Float`, `extract` of a
transposed and of a strided view): the element loop is the specialised
`Buffer.ofFnBlocks.inner`, a bare `goto` loop with `lean_usize_dec_lt`, `lean_usize_add`, `lean_usize_mul`
by the last stride, a shift by 3, one inline `memcpy` read from the source, and one inline `memcpy`
write with the exclusivity check. There is no `lean_nat_*` (no `Nat` div/mod/mul/add), no
`lean_apply_*`, no allocation per element; `Nat` appears only per row (`layoutBlockBase` is called
once per block) and per call (row count). One pair remains per element, as in `copyGatherImpl`
(s10): `ofFnBlocks` hands over the component index as a `Fin w`, so the body does
`lean_usize_to_nat`/`lean_usize_of_nat` of `j`. Compiled with `cc -O3`, the pair is a sign test on
`j` and a shift (no call on the hot path; the bignum branches are cold), which is the only extra over
the plain `USize` loop. A `USize`-indexed `ofFnBlocks` would remove it (API change, not made).
Tests (`Tests/Gather.lean`, `#guard`s run by the build): identity, transposed and strided views of a
`Buffer Float` tensor, a strided and a transposed view of a `Buffer Complex64` tensor, and of
`Float × Float` elements (`nX = 2`, so the component axis is a real axis of the layout), each
compared with the element read off the layout by hand; plus the sizes, and a second `extract`.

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
Int32/Int64/USize functions stay). The `Float32Array`/`Float64Array` `lean_lib`s of `lakefile.lean`
and the stale imports of `NumLean.lean` were removed in s27; `libNumLeanNative` and
`Complex64.NativeKernels` build with the reduced C.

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
  order. C check (scratch file `lake env lean --root=… -c`, `scal`/`axpy`/`dotByChunks` at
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

**First run (s31.2), 2026-10-20 23:42 to 2026-10-21 01:20, HEAD = s31.1 (`3689e24`; its tables are
replaced by the final run below, its findings are the regression list).** Both sides were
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

**Final run (s31.5), 2026-10-21 09:23 to 09:49, on the final code:** HEAD = s31.4 (`ff7a000`) plus
the `ByteRepr.readElemImpl`/`writeElemImpl` index conversion of s31.5 (`Bytes.unboxIndex`, see the
Phase 1 `ByteRepr` notes). The seven executables were rebuilt (`lake build` with no warnings); the
baseline copy differed from `7c810dd` only by the two s31.1 output patches (`diff -rq` against
`git archive 7c810dd`) and was up to date (`lake build --no-build`). Method as above with the
s31.2 adjustments: 5 paired rounds of all seven executables, back to back per round, the order
alternating (rounds 1, 3, 5 baseline first), both pinned with `taskset -c 11`, each pair gated
(CPUs 10 and 11 below 15% busy over 3 s and load average below 6, at most 10 minutes), a 5 s pause
before every run, `timeout 900` per run, in the background. The load average was 1.2–3.7, no
suspend (journal), and every run longer than 2 s had a CPU share (user + system over wall) of at
least 0.92 (the lowest `scalarCompareBenchmark`, 2.7 s with start-up; all others at least 0.97).
No replaced-path row had both ratios above 1.05, so no extra rounds were needed.

The tables follow, one per executable (the final run). Within `complex64GemvBenchmark` and
`forAllBenchmark` the records of the s31.4 and s31.3 fix iterations follow the final table.

#### `bufferBenchmark` (final: 5 paired rounds, s31.5)

| row | recorded baseline | baseline, this session | Phase 2 | paired ratio | ratio of minima | spread B / N | same run vs `FloatArray` (paired; minima) |
|---|---|---|---|---|---|---|---|
| sum Buffer n=4096 | 6.025 µs | 4.484 µs | 3.738 µs | 0.833 | 0.846 | 1.05 / 1.22 | 1.008; 1.004 |
| sum FloatArray n=4096 *(reference)* | 5.875 µs | 3.697 µs | 3.716 µs | 1.005 | 1.000 | 1.00 / 1.01 | – |
| axpy Buffer n=4096 | 5.502 µs | 3.396 µs | 3.413 µs | 1.005 | 0.995 | 1.01 / 1.19 | 1.001; 0.994 |
| axpy FloatArray n=4096 *(reference)* | 5.657 µs | 3.408 µs | 3.414 µs | 1.002 | 0.997 | 1.01 / 1.18 | – |
| sum Buffer n=10000000 | 16.4 ms | 11.73 ms | 12.05 ms | 1.017 | 0.995 | 1.16 / 1.20 | 1.011; 1.003 |
| sum FloatArray n=10000000 *(reference)* | 16.34 ms | 11.69 ms | 11.82 ms | 1.009 | 1.003 | 1.14 / 1.16 | – |
| axpy Buffer n=10000000 | 20.32 ms | 13.39 ms | 13.44 ms | 1.062 | 1.009 | 1.24 / 1.28 | 0.983; 0.982 |
| axpy FloatArray n=10000000 *(reference)* | 19.96 ms | 13.31 ms | 13.61 ms | 1.082 | 1.019 | 1.21 / 1.40 | – |
| axpyC Buffer n=2048 | 4.486 µs | 2.757 µs | 2.828 µs | 1.032 | 1.011 | 1.02 / 1.12 | 1.040; 1.055 |
| axpyC FloatArray n=2048 *(reference)* | 4.343 µs | 2.665 µs | 2.666 µs | 1.006 | 0.992 | 1.02 / 1.18 | – |
| axpyC Buffer n=5000000 | 18.75 ms | 12.84 ms | 12.97 ms | 1.042 | 1.005 | 1.12 / 1.33 | 0.995; 0.995 |
| axpyC FloatArray n=5000000 *(reference)* | 19.14 ms | 12.78 ms | 13.19 ms | 1.106 | 1.005 | 1.23 / 1.44 | – |
| replicate (uninit) n=4096 *(Phase 1 code)* | 3.142 µs | 1.946 µs | 1.955 µs | 1.003 | 1.003 | 1.01 / 1.18 | – |
| replicate (zeroed) n=4096 *(Phase 1 code)* | 4.483 µs | 2.741 µs | 2.721 µs | 0.972 | 0.999 | 1.08 / 1.04 | – |
| ofFn (copy of src) n=4096 *(Phase 1 code)* | 11.96 µs | 7.579 µs | 5.758 µs | 0.753 | 0.752 | 1.03 / 1.03 | – |
| ofUFn (copy of src) n=4096 *(Phase 1 code)* | 8.876 µs | 5.695 µs | 5.705 µs | 1.002 | 1.002 | 1.01 / 1.02 | – |
| push (copy of src) n=4096 *(Phase 1 code)* | 27.14 µs | 16.54 µs | 16.86 µs | 1.017 | 1.013 | 1.05 / 1.03 | – |
| zipWith (allocating) n=4096 *(Phase 1 code)* | 6.294 µs | 3.935 µs | 3.942 µs | 1.003 | 1.003 | 1.01 / 1.12 | – |
| axpy zipWithInPlace n=4096 *(Phase 1 code)* | 4.253 µs | 2.666 µs | 2.667 µs | 1.002 | 1.000 | 1.02 / 1.16 | – |
| axpy uget/uset n=4096 *(Phase 1 code)* | 5.721 µs | 3.397 µs | 3.399 µs | 1.005 | 1.007 | 1.04 / 1.18 | – |
| replicate (uninit) n=10000000 *(Phase 1 code)* | 10.98 ms | 7.985 ms | 7.447 ms | 0.882 | 0.941 | 1.44 / 1.58 | – |
| replicate (zeroed) n=10000000 *(Phase 1 code)* | 18.59 ms | 12.23 ms | 12.53 ms | 0.965 | 0.996 | 1.54 / 1.52 | – |
| ofFn (copy of src) n=10000000 *(Phase 1 code)* | 32.13 ms | 20.4 ms | 15.01 ms | 0.744 | 0.758 | 1.09 / 1.07 | – |
| ofUFn (copy of src) n=10000000 *(Phase 1 code)* | 23.76 ms | 14.29 ms | 14.28 ms | 1.005 | 0.996 | 1.03 / 1.04 | – |
| push (copy of src) n=10000000 *(Phase 1 code)* | 163.1 ms | 103.4 ms | 102.9 ms | 0.997 | 0.997 | 1.02 / 1.02 | – |
| zipWith (allocating) n=10000000 *(Phase 1 code)* | 23.82 ms | 13.84 ms | 13.85 ms | 1.007 | 1.003 | 1.41 / 1.26 | – |
| axpy zipWithInPlace n=10000000 *(Phase 1 code)* | 32.37 ms | 20.53 ms | 20.31 ms | 0.986 | 0.992 | 1.15 / 1.04 | – |
| axpy uget/uset n=10000000 *(Phase 1 code)* | 33.31 ms | 20.57 ms | 20.49 ms | 0.996 | 0.989 | 1.19 / 1.08 | – |

#### `complex64GemvBenchmark` (final: 5 paired rounds, s31.5)

| row | recorded baseline | baseline, this session | Phase 2 | paired ratio | ratio of minima | spread B / N | same run vs `FloatArray` (paired; minima) |
|---|---|---|---|---|---|---|---|
| GEMV 1x1 / Lean impl | 580.8 ns | 361.1 ns | 222.7 ns | 0.619 | 0.619 | 1.02 / 1.05 | – |
| GEMV 1x1 / native | 260.5 ns | 166.9 ns | 165.1 ns | 0.990 | 0.990 | 1.01 / 1.03 | – |
| GEMV 10x10 / Lean impl | 1.6 µs | 1.026 µs | 635.2 ns | 0.620 | 0.621 | 1.01 / 1.02 | – |
| GEMV 10x10 / native | 482.9 ns | 303.8 ns | 300.5 ns | 0.990 | 0.989 | 1.02 / 1.03 | – |
| GEMV 32x32 / Lean impl | 7.2 µs | 4.596 µs | 3.423 µs | 0.744 | 0.741 | 1.01 / 1.01 | – |
| GEMV 32x32 / native | 2 µs | 1.299 µs | 1.34 µs | 1.032 | 1.032 | 1.03 / 1.01 | – |
| GEMV 256x256 / Lean impl | 253 µs | 166.6 µs | 144.5 µs | 0.865 | 0.870 | 1.01 / 1.04 | – |
| GEMV 256x256 / native | 101.4 µs | 65.62 µs | 65.94 µs | 1.005 | 0.999 | 1.02 / 1.05 | – |
| GEMM 10x10 / Lean impl | 11.9 µs | 7.535 µs | 4.611 µs | 0.612 | 0.609 | 1.01 / 1.02 | – |
| GEMM 10x10 / native | 2.7 µs | 1.773 µs | 1.751 µs | 0.988 | 0.988 | 1.05 / 1.01 | – |
| GEMM 32x32 / Lean impl | 212 µs | 137.5 µs | 103 µs | 0.747 | 0.747 | 1.01 / 1.01 | – |
| GEMM 32x32 / native | 58.5 µs | 37.27 µs | 36.19 µs | 0.972 | 0.976 | 1.04 / 1.01 | – |
| GEMM 256x256 / Lean impl | 66.9 ms | 43.23 ms | 39.09 ms | 0.900 | 0.900 | 1.27 / 1.22 | – |
| GEMM 256x256 / native | 26.7 ms | 17.17 ms | 16.27 ms | 0.948 | 0.948 | 1.32 / 1.01 | – |
| scal n = 16 / complex route | 243.1 ns | 158.3 ns | 124.2 ns | 0.783 | 0.785 | 1.01 / 1.01 | – |
| scal n = 16 / native | 62.2 ns | 35.5 ns | 27.8 ns | 0.779 | 0.795 | 1.18 / 1.01 | – |
| axpy n = 16 / complex route | 319.6 ns | 210.8 ns | 127.1 ns | 0.600 | 0.600 | 1.01 / 1.01 | – |
| axpy n = 16 / native | 40.3 ns | 27 ns | 26.5 ns | 0.981 | 0.974 | 1.01 / 1.02 | – |
| inner n = 16 / complex route | 266.6 ns | 175.2 ns | 165.8 ns | 0.942 | 0.933 | 1.02 / 1.02 | – |
| inner n = 16 / native | 38.9 ns | 26.1 ns | 24.8 ns | 0.958 | 0.950 | 1.02 / 1.02 | – |
| scal n = 1024 / complex route | 2.7 µs | 1.723 µs | 1.533 µs | 0.890 | 0.890 | 1.03 / 1.05 | – |
| scal n = 1024 / native | 1.6 µs | 1.019 µs | 854.3 ns | 0.841 | 0.874 | 1.07 / 1.00 | – |
| axpy n = 1024 / complex route | 3.3 µs | 2.113 µs | 1.851 µs | 0.879 | 0.878 | 1.01 / 1.10 | – |
| axpy n = 1024 / native | 1.5 µs | 965.7 ns | 962.5 ns | 0.995 | 0.995 | 1.00 / 1.19 | – |
| inner n = 1024 / complex route | 2.7 µs | 1.726 µs | 1.658 µs | 0.960 | 0.960 | 1.02 / 1.00 | – |
| inner n = 1024 / native | 795.7 ns | 505.2 ns | 507.7 ns | 1.006 | 1.005 | 1.02 / 1.17 | – |
| scal n = 65536 / complex route | 155.1 µs | 101.8 µs | 90.32 µs | 0.884 | 0.895 | 1.02 / 1.05 | – |
| scal n = 65536 / native | 98.2 µs | 64.77 µs | 55.28 µs | 0.867 | 0.857 | 1.09 / 1.08 | – |
| axpy n = 65536 / complex route | 200.6 µs | 130.5 µs | 122.9 µs | 0.942 | 0.904 | 1.02 / 1.18 | – |
| axpy n = 65536 / native | 149.2 µs | 99.86 µs | 100.1 µs | 1.001 | 0.973 | 1.02 / 1.10 | – |
| inner n = 65536 / complex route | 158.3 µs | 101.1 µs | 101.2 µs | 1.003 | 1.003 | 1.01 / 1.01 | – |
| inner n = 65536 / native | 106.5 µs | 63.3 µs | 63.59 µs | 1.004 | 1.005 | 1.02 / 1.01 | – |

**Fix iteration s31.4 (superseded by the final table above): the native rows after the
real-action wrappers, their loop alignment and the packed GEMM (2026-10-21 09:14–09:18, CPU 10).** Method as above: the worktree's executable and the baseline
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

#### `prodIndexBenchmark` (final: 5 paired rounds, s31.5)

| row | recorded baseline | baseline, this session | Phase 2 | paired ratio | ratio of minima | spread B / N | same run vs `FloatArray` (paired; minima) |
|---|---|---|---|---|---|---|---|
| flat FloatArray i*n+j *(reference)* | 6.442 ns | 4.199 ns | 4.305 ns | 1.020 | 1.013 | 1.08 / 1.11 | – |
| Tensor x[(i, j)] | 5.887 ns | 4.111 ns | 4.157 ns | 1.011 | 0.994 | 1.13 / 1.13 | – |
| Tensor x[(i, j)] Nat idx | 5.967 ns | 3.973 ns | 4.037 ns | 1.019 | 0.993 | 1.06 / 1.14 | – |
| flat (i*b+j)*c+k *(reference)* | 15.36 ns | 10.76 ns | 11.19 ns | 1.028 | 1.026 | 1.08 / 1.07 | – |
| Tensor x[(i, j, k)] nested | 17.1 ns | 11.03 ns | 10.96 ns | 0.978 | 0.980 | 1.06 / 1.11 | – |
| flat via finProdFinEquiv *(reference)* | 82.89 ns | 56.14 ns | 57.7 ns | 1.021 | 1.019 | 1.05 / 1.04 | – |

#### `scalarCompareBenchmark` (final: 5 paired rounds, s31.5)

| row | recorded baseline | baseline, this session | Phase 2 | paired ratio | ratio of minima | spread B / N | same run vs `FloatArray` (paired; minima) |
|---|---|---|---|---|---|---|---|
| x ≤ t Float *(reference)* | 16.48 ns | 10.53 ns | 10.66 ns | 1.010 | 0.994 | 1.01 / 1.04 | – |
| x ≤ t generic R *(reference)* | 16.39 ns | 10.53 ns | 10.69 ns | 1.004 | 0.995 | 1.04 / 1.04 | – |
| x < t ∨ == Float *(reference)* | 16.25 ns | 10.67 ns | 10.7 ns | 1.000 | 0.990 | 1.03 / 1.08 | – |
| x < t ∨ == generic R *(reference)* | 16.77 ns | 10.47 ns | 10.77 ns | 1.024 | 1.004 | 1.03 / 1.05 | – |
| arith Float *(reference)* | 46.83 ns | 30.09 ns | 29.74 ns | 0.988 | 0.975 | 1.05 / 1.07 | – |
| arith generic R *(reference)* | 47.3 ns | 30.43 ns | 29.92 ns | 0.997 | 0.993 | 1.05 / 1.07 | – |
| argMax FloatArray *(reference)* | 5.625 ns | 3.683 ns | 3.717 ns | 1.002 | 1.002 | 1.08 / 1.03 | – |
| argMax Tensor R | 7.529 ns | 5.155 ns | 5.031 ns | 1.002 | 1.025 | 1.07 / 1.05 | – |

#### `forAllBenchmark` (final: 5 paired rounds, s31.5)

The `[Buffer Float]` rows read through `Buffer.getD`/`get!` and are timed alternately with their
`FloatArray` row (`timePair`, s31.3), so their same-run ratios compare the two in one process.

| row | recorded baseline | baseline, this session | Phase 2 | paired ratio | ratio of minima | spread B / N | same run vs `FloatArray` (paired; minima) |
|---|---|---|---|---|---|---|---|
| tail recursive 0...n Nat n=1000000 *(reference)* | 6.656 ms | 4.172 ms | 4.266 ms | 1.015 | 1.005 | 1.02 / 1.04 | – |
| tail recursive [Buffer Float] 0...n Nat n=1000000 | – | – | 4.28 ms | – | – | – / 1.04 | 1.000; 1.000 |
| direct for 0...n Nat n=1000000 *(reference)* | 81.27 ms | 48.92 ms | 48.26 ms | 0.991 | 0.979 | 1.01 / 1.03 | – |
| direct for [Buffer Float] 0...n Nat n=1000000 | – | – | 50.57 ms | – | – | – / 1.03 | 1.050; 1.051 |
| for_all 0...n Nat n=1000000 *(reference)* | 81.66 ms | 49.66 ms | 48.52 ms | 0.980 | 0.981 | 1.02 / 1.02 | – |
| for_all [Buffer Float] 0...n Nat n=1000000 | – | – | 49.15 ms | – | – | – / 1.02 | 1.006; 1.007 |
| tail recursive 0...n UInt64 n=1000000 *(reference)* | 2.906 ms | 1.844 ms | 1.864 ms | 1.000 | 1.005 | 1.22 / 1.03 | – |
| tail recursive [Buffer Float] 0...n UInt64 n=1000000 | – | – | 1.839 ms | – | – | – / 1.04 | 0.998; 0.999 |
| direct for 0...n UInt64 n=1000000 *(reference)* | 82.08 ms | 51.56 ms | 50.58 ms | 0.981 | 0.987 | 1.02 / 1.02 | – |
| direct for [Buffer Float] 0...n UInt64 n=1000000 | – | – | 51.09 ms | – | – | – / 1.02 | 1.009; 1.009 |
| for_all 0...n UInt64 n=1000000 *(reference)* | 82 ms | 49.61 ms | 49.67 ms | 0.999 | 0.999 | 1.01 / 1.02 | – |
| for_all [Buffer Float] 0...n UInt64 n=1000000 | – | – | 49.42 ms | – | – | – / 1.02 | 0.996; 0.997 |
| tail recursive 0...h(n,n,n) Nat n=100 *(reference)* | 12.73 ms | 7.938 ms | 8.092 ms | 1.017 | 1.008 | 1.01 / 1.12 | – |
| tail recursive [Buffer Float] 0...h(n,n,n) Nat n=100 | – | – | 8.393 ms | – | – | – / 1.12 | 1.031; 1.030 |
| direct nested 0...h(n,n,n) Nat n=100 *(reference)* | 86.19 ms | 51.48 ms | 51.21 ms | 0.993 | 0.992 | 1.02 / 1.05 | – |
| direct nested [Buffer Float] 0...h(n,n,n) Nat n=100 | – | – | 51.59 ms | – | – | – / 1.07 | 1.008; 1.010 |
| for_all 0...h(n,n,n) Nat n=100 *(reference)* | 203.7 ms | 125.5 ms | 127.2 ms | 1.017 | 1.013 | 1.01 / 1.03 | – |
| for_all [Buffer Float] 0...h(n,n,n) Nat n=100 | – | – | 127.4 ms | – | – | – / 1.03 | 1.003; 0.999 |
| tail recursive 0...h(n,n,n) UInt64 n=100 *(reference)* | 2.953 ms | 1.844 ms | 1.853 ms | 1.005 | 1.004 | 1.01 / 1.00 | – |
| tail recursive [Buffer Float] 0...h(n,n,n) UInt64 n=100 | – | – | 1.944 ms | – | – | – / 1.02 | 1.046; 1.040 |
| direct nested 0...h(n,n,n) UInt64 n=100 *(reference)* | 84.78 ms | 51.33 ms | 50.63 ms | 0.986 | 0.978 | 1.02 / 1.02 | – |
| direct nested [Buffer Float] 0...h(n,n,n) UInt64 n=100 | – | – | 51.8 ms | – | – | – / 1.02 | 1.024; 1.023 |
| for_all 0...h(n,n,n) UInt64 n=100 *(reference)* | 217.5 ms | 132 ms | 133.5 ms | 1.015 | 1.005 | 1.01 / 1.03 | – |
| for_all [Buffer Float] 0...h(n,n,n) UInt64 n=100 | – | – | 130.1 ms | – | – | – / 1.02 | 0.973; 0.976 |

**Fix iteration s31.3 (superseded by the final table above): `Buffer.getD` and paired timing
(2026-10-21 01:27–01:45, CPU 10).** The six checked reads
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

#### `floatArrayTensorBenchmark` (final: 5 paired rounds, s31.5)

| row | recorded baseline | baseline, this session | Phase 2 | paired ratio | ratio of minima | spread B / N | same run vs `FloatArray` (paired; minima) |
|---|---|---|---|---|---|---|---|
| matmul direct nested loops *(reference)* | 66.5 ms | 41.84 ms | 41.62 ms | 0.994 | 0.996 | 1.03 / 1.02 | – |
| matmul direct nested loops [Buffer Float] | – | – | 41.77 ms | – | – | – / 1.01 | 1.002; 1.003 |
| matmul HTuple range *(reference)* | 67 ms | 42.06 ms | 41.74 ms | 0.995 | 0.995 | 1.05 / 1.01 | – |
| matmul HTuple range [Buffer Float] | – | – | 41.65 ms | – | – | – / 1.01 | 0.999; 1.000 |
| dense inner3 direct nested loops *(reference)* | 2.016 ms | 1.253 ms | 1.277 ms | 1.010 | 1.008 | 1.04 / 1.11 | – |
| dense inner3 direct nested loops [Buffer Float] | – | – | 1.303 ms | – | – | – / 1.12 | 1.032; 1.034 |
| dense inner3 direct UInt64 uget loops *(reference)* | 281.2 µs | 184.1 µs | 184.2 µs | 1.007 | 1.013 | 1.11 / 1.22 | – |
| dense inner3 direct UInt64 uget loops [Buffer Float] | – | – | 183.4 µs | – | – | – / 1.19 | 0.986; 0.988 |
| dense inner3 HTuple range *(reference)* | 4.438 ms | 2.933 ms | 2.92 ms | 1.004 | 1.004 | 1.10 / 1.08 | – |
| dense inner3 HTuple range [Buffer Float] | – | – | 2.909 ms | – | – | – / 1.09 | 0.976; 0.973 |
| dense inner3 HTuple enum range *(reference)* | 4.844 ms | 3.041 ms | 3.186 ms | 1.002 | 0.997 | 1.08 / 1.08 | – |
| dense inner3 HTuple enum range [Buffer Float] | – | – | 2.999 ms | – | – | – / 1.06 | 0.975; 0.994 |
| dense inner3 HTuple UInt64 uget range *(reference)* | 2.891 ms | 1.799 ms | 1.83 ms | 1.014 | 1.022 | 1.08 / 1.11 | – |
| dense inner3 HTuple UInt64 uget range [Buffer Float] | – | – | 1.829 ms | – | – | – / 1.13 | 0.992; 0.979 |
| dense inner3 HTuple UInt64 foldRange uget *(reference)* | 281.2 µs | 182.8 µs | 182.8 µs | 1.002 | 1.008 | 1.07 / 1.14 | – |
| dense inner3 HTuple UInt64 foldRange uget [Buffer Float] | – | – | 182.3 µs | – | – | – / 1.18 | 0.999; 0.989 |
| dense inner3 HTuple UInt64 for_all uget *(reference)* | 29.27 ms | 18.47 ms | 18.05 ms | 0.973 | 0.981 | 1.06 / 1.16 | – |
| dense inner3 HTuple UInt64 for_all uget [Buffer Float] | – | – | 18.55 ms | – | – | – / 1.55 | 1.015; 1.004 |
| dense inner3 HTuple UInt64 foldStepRange uget *(reference)* | 2.891 ms | 1.807 ms | 1.817 ms | 1.002 | 1.012 | 1.09 / 1.72 | – |
| dense inner3 HTuple UInt64 foldStepRange uget [Buffer Float] | – | – | 1.822 ms | – | – | – / 1.77 | 1.003; 0.994 |
| dense inner3 HTuple UInt64 shape direct uget *(reference)* | 296.9 µs | 182 µs | 181.9 µs | 0.992 | 0.992 | 1.06 / 1.05 | – |
| dense inner3 HTuple UInt64 shape direct uget [Buffer Float] | – | – | 182.4 µs | – | – | – / 1.02 | 1.003; 1.003 |
| dense inner3 Vector range *(reference)* | 47.11 ms | 29.74 ms | 29.81 ms | 0.978 | 0.983 | 1.04 / 1.15 | – |
| dense inner3 Vector range [Buffer Float] | – | – | 29.21 ms | – | – | – / 1.04 | 1.003; 1.004 |
| dense inner3 Vector enum range *(reference)* | 47.83 ms | 29.68 ms | 29.05 ms | 0.982 | 0.983 | 1.02 / 1.03 | – |
| dense inner3 Vector enum range [Buffer Float] | – | – | 29.53 ms | – | – | – / 1.02 | 1.007; 1.008 |

#### `tensorOpsBenchmark` (final: 5 paired rounds, s31.5)

| row | recorded baseline | baseline, this session | Phase 2 | paired ratio | ratio of minima | spread B / N | same run vs `FloatArray` (paired; minima) |
|---|---|---|---|---|---|---|---|
| Float Tensor.ofFn n=4096 | 142.2 µs | 86.44 µs | 20.77 µs | 0.240 | 0.241 | 1.31 / 1.03 | – |
| Float sum x[i] n=4096 | 15.42 µs | 9.68 µs | 9.509 µs | 0.982 | 0.973 | 1.01 / 1.01 | – |
| Float set x[i] := v n=4096 | 17.01 µs | 10.64 µs | 9.011 µs | 0.847 | 0.848 | 1.03 / 1.01 | – |
| Float x + y n=4096 | 5.708 µs | 3.605 µs | 3.531 µs | 0.972 | 0.960 | 1.11 / 1.02 | – |
| Float a • x n=4096 | 4.317 µs | 2.718 µs | 2.373 µs | 0.873 | 0.874 | 1.03 / 1.00 | – |
| Float Axpy.axpy a x y n=4096 | 6.154 µs | 3.612 µs | 3.436 µs | 0.946 | 0.938 | 1.11 / 1.02 | – |
| Float inner Float x y n=4096 | 6.28 µs | 3.894 µs | 3.813 µs | 0.979 | 0.979 | 1.02 / 1.02 | – |
| Float32 sum x[i] n=4096 | 23.83 µs | 15.03 µs | 9.689 µs | 0.645 | 0.645 | 1.02 / 1.01 | – |
| Float32 set x[i] := v n=4096 | 29.94 µs | 18.77 µs | 9.623 µs | 0.513 | 0.512 | 1.00 / 1.00 | – |
| Complex64 sum x[i] n=4096 | 20.77 µs | 13.69 µs | 8.353 µs | 0.610 | 0.613 | 1.01 / 1.00 | – |
| Complex64 set x[i] := v n=4096 | 28.63 µs | 18.37 µs | 10.51 µs | 0.572 | 0.570 | 1.01 / 1.01 | – |
| Complex64 x + y n=4096 | 12.24 µs | 7.879 µs | 7.132 µs | 0.905 | 0.922 | 1.14 / 1.02 | – |
| Complex64 c • x n=4096 | 11.38 µs | 6.496 µs | 5.746 µs | 0.884 | 0.896 | 1.09 / 1.01 | – |
| Float Tensor.ofFn n=1000000 | 34.99 ms | 22.01 ms | 5.085 ms | 0.231 | 0.235 | 1.26 / 1.01 | – |
| Float sum x[i] n=1000000 | 3.432 ms | 2.375 ms | 2.346 ms | 0.989 | 0.965 | 1.02 / 1.01 | – |
| Float set x[i] := v n=1000000 | 4.217 ms | 2.676 ms | 2.267 ms | 0.847 | 0.864 | 1.02 / 1.01 | – |
| Float x + y n=1000000 | 1.524 ms | 950.8 µs | 934.9 µs | 0.981 | 0.983 | 1.13 / 1.01 | – |
| Float a • x n=1000000 | 1.06 ms | 730.3 µs | 617.9 µs | 0.843 | 0.935 | 1.04 / 1.01 | – |
| Float Axpy.axpy a x y n=1000000 | 1.561 ms | 953.8 µs | 934.1 µs | 0.979 | 1.020 | 1.18 / 1.01 | – |
| Float inner Float x y n=1000000 | 1.463 ms | 929.3 µs | 923.3 µs | 0.997 | 1.001 | 1.03 / 1.01 | – |
| Float32 sum x[i] n=1000000 | 5.887 ms | 3.681 ms | 2.376 ms | 0.646 | 0.648 | 1.03 / 1.00 | – |
| Float32 set x[i] := v n=1000000 | 7.223 ms | 4.588 ms | 2.314 ms | 0.504 | 0.503 | 1.01 / 1.01 | – |
| Complex64 sum x[i] n=1000000 | 5.234 ms | 3.328 ms | 2.028 ms | 0.609 | 0.614 | 1.01 / 1.00 | – |
| Complex64 set x[i] := v n=1000000 | 7.071 ms | 4.541 ms | 2.574 ms | 0.569 | 0.586 | 1.04 / 1.01 | – |
| Complex64 x + y n=1000000 | 3.386 ms | 2.148 ms | 2.083 ms | 0.964 | 0.981 | 1.11 / 1.01 | – |
| Complex64 c • x n=1000000 | 2.551 ms | 1.612 ms | 1.419 ms | 0.883 | 0.907 | 1.12 / 1.02 | – |
| Float matVecMul n=256 | 83.28 µs | 52.62 µs | 46.97 µs | 0.893 | 0.891 | 1.06 / 1.00 | – |
| Float matMul n=128 | 3.862 ms | 2.396 ms | 2.157 ms | 0.900 | 0.904 | 1.07 / 1.00 | – |

**Noise band (final run):** the 41 reference rows (code this phase did not change) have paired
ratios 0.973–1.106 and ratios of minima 0.975–1.026. Per executable: `bufferBenchmark` 1.002–1.106
(minima 0.992–1.019; its two upper rows, `axpy FloatArray n=10000000` 1.082 and `axpyC FloatArray
n=5000000` 1.106, are memory-bound and moved 0.82–1.35 between rounds), `prodIndexBenchmark`
1.020–1.028 (1.013–1.026), `scalarCompareBenchmark` 0.988–1.024 (0.975–1.004), `forAllBenchmark`
0.980–1.017 (0.978–1.013), `floatArrayTensorBenchmark` 0.973–1.014 (0.981–1.022). So the remaining
noise of the old-vs-new comparison is a few percent on the paired ratio of compute-bound rows and
about 10% on memory-bound rows; the ratio of minima stays within 3%. The same-run ratios of
`forAllBenchmark` (a `[Buffer Float]` row timed alternately with its `FloatArray` row in one
process) move by at most 2% between rounds; those of `floatArrayTensorBenchmark`, whose rows are
timed one after the other, by up to 34% (the clock drift of s31.3), so for them the median over
rounds and the ratio of minima are the numbers to read.

The first run (s31.2) had a band of paired 0.82–1.67 and minima 0.80–1.78 (without
`forAllBenchmark` 0.86–1.16 and 0.80–1.24): a suspend, throttling after the resume and a loaded
machine (load average up to 17), so 5% could not be decided from its old-vs-new ratios.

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

**Regressions found by the first run (s31.2), all resolved.** These replaced-path rows had both
ratios above 1.05 in the first 5 rounds and in the pooled 8 rounds of s31.2 (the 3 extra rounds
confirmed). s31.2 pooled values first, its first 5 rounds in brackets; each entry ends with its fix
and its numbers in the final run (s31.5 tables).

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
  **Final: 0.981, minima 0.974.**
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
  table), and the same 16.4 ms with THP disabled (baseline 19.5–20.5 ms). **Final: 0.948, minima
  0.948** (16.27 ms against 17.17 ms).
- `prodIndexBenchmark` **`Tensor x[(i, j)]`**: paired 1.215, minima 1.317 (1.171, 1.317); and
  **`Tensor x[(i, j)] Nat idx`**: 1.193, 1.396 (1.160, 1.396). Path: `x[(i, j)]` on
  `Float^[m, n]` → `Tensor.get` → `HasFlatRepr.get` (scalar) → `ArrayType.get` → `Buffer.get` →
  `ByteRepr.readElem` (`readElemImpl`: `USize.ofNat i`, i.e. `lean_usize_of_nat`, a scalar test and
  branch) → inline memcpy read; before: `lean_float_array_fget` (`lean_unbox`). Divided by the
  same round's `flat …` reference rows (1.13–1.16 here) the paired ratios are 1.057 and 1.036, the
  1.05–1.06 seen in the quieter runs of `c28dd63`.
  **Fixed in s31.5** by converting the index with `Bytes.unboxIndex` (`lean_unbox`) in
  `readElemImpl` (Phase 1 `ByteRepr` notes): the inner loop of `sumTensor` now differs from the
  baseline's generated C only in the form of the read (`lean_unbox`, a shift and an inline memcpy
  against `lean_float_array_fget`, which is `lean_unbox` and an indexed load). **Final: 1.011,
  minima 0.994 and 1.019, 0.993** (the `flat …` reference rows 1.020–1.028).
- `tensorOpsBenchmark` **`Float set x[i] := v n=4096`**: paired 1.268, minima 1.165 (1.158, 1.110).
  Path: `x[i] := v` on `Float^[n]` → `Tensor.set` → `HasFlatRepr.set` → `ArrayType.set` →
  `Buffer.set` → `ByteRepr.writeElem` (`writeElemImpl`: `lean_usize_of_nat`) → inline memcpy write
  with the exclusivity check; before: `lean_float_array_fset` (`lean_unbox`).
  **Fixed in s31.5** by `Bytes.unboxIndex` in `writeElemImpl`. **Final: 0.847, minima 0.848**
  (n = 10^6: 0.847, 0.864).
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
  1.016). **Final: 1.008, 1.024, 1.003; minima 1.010, 1.023, 0.999** (same-run).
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
  "Exceptions to rule 9" above. **Final: 1.046, minima 1.040** (same-run; per round 1.040–1.060),
  so within 1.05 in the final run; the exception stays recorded because its cause (the extra
  `shr`) is unchanged.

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
Final values (s31.5) of these rows: `argMax Tensor R` 1.002, 1.025; `Tensor x[(i, j, k)] nested`
0.978, 0.980; `Float set x[i] := v n=1000000` 0.847, 0.864; `Complex64 x + y n=1000000` 0.964,
0.981; `inner n = 16 / native` 0.958, 0.950; same-run: `matmul direct nested loops [Buffer Float]`
1.002, 1.003; `matmul HTuple range [Buffer Float]` 0.999, 1.000; `for_all [Buffer Float] 0...n Nat`
1.006, 1.007; `for_all [Buffer Float] 0...h(n,n,n) UInt64` 0.973, 0.976; and **`direct for [Buffer
Float] 0...n Nat` 1.050 (1.0498), minima 1.051 (1.0512)**, per round 1.043–1.053 (s31.3: 1.040,
1.036). This is the closest row of the final run: by the criterion it is not a regression (its
paired ratio is not above 1.05), but only just. Its loop's machine code is identical to the
`FloatArray` loop's (`objdump` of both specialised loops in the `forAllBenchmark` executable, 471
lines each, equal after normalising addresses: the read is `movsd 0x18(%rax,%rcx,8)` in both;
the generated C differs only in the form of the read, `lean_float_array_fget` against `lean_unbox`,
a shift and an inline memcpy). So the 5% is placement (the two loops start at different addresses,
`…090` and `…5c0`, and read different buffers), not code. The loop costs about 50 ns per element
(it resets and reuses its state tuple each element), the same work on both sides.

**Interim statuses (superseded by the final status below).**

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

**Phase 2 rule 9: no replaced path more than 5% slower** (2026-10-21, final run s31.5 on the final
code: 5 paired rounds of all seven benchmark executables against the baseline copy of `7c810dd`,
back to back with alternating order, pinned to one P-core thread (`taskset -c 11`), gated on both
threads of the core idle and load average below 6; tables above). Every replaced-path row has a
paired ratio or a ratio of minima of at most 1.05 (rows that exist only after the switch: their
same-run ratios), so no extra rounds were needed. The closest rows are `direct for [Buffer Float]
0...n Nat` (1.050, 1.051; machine code identical to the `FloatArray` loop) and `tail recursive
[Buffer Float] 0...h(n,n,n) UInt64` (1.046, 1.040; the accepted exception). The 3 rows open after
s31.4 are fixed by `Bytes.unboxIndex` in `ByteRepr.readElemImpl`/`writeElemImpl` (s31.5). Noise
band of the reference rows: paired 0.973–1.106, minima 0.975–1.026.

## Phase 3: Documentation, audit, downstream and upstream notes [done]

- [done] `NumLean/Interfaces/README.md`: storage section (rules 1–7 and 10, the quotient, `uget`,
  inline externs, alignment policy).
- [done] Audit: no axioms, no `sorry`, every `unsafe` view documented (`Tests/Audit.lean`).
- [done] Findings for downstream (do not edit them): SciLeanReborn (20 of 254 files name
  `VectorType`/`HasFlatRepr`/`FloatArray`; 106 break, 101 of them through the `ℕ → Type` binder),
  NumLeanAD, LeanFMM, LeanFEM: what breaks and the replacement for each use.
- [done] Upstream candidates, each with a short rationale: the `Float.Model` pack/unpack lemmas
  (core); an attribute that makes a user type extern-represented; aligned scalar-array allocation.
  Where each is recorded: 'Status of Phase 3'.

### Settled in Phase 3

**Audit.** `Tests/Audit.lean` (imported by `Tests.lean`) runs at build time, silently on success,
and checks with `Lean.collectAxioms` that every safe constant defined in `NumLean` or `NumLean.*`
(by `getModuleIdxFor?`; `NumLeanAll` and `Tests.*` are excluded, `unsafe` constants are skipped:
they are the run-time bodies behind `implemented_by`) depends only on `propext`,
`Classical.choice` and `Quot.sound`. This catches `sorryAx`, `Lean.ofReduceBool`/
`Lean.trustCompiler`, `lcProof` in safe code and declared postulates. It checks 8899 constants and
finds no violation. Guards: a lower bound of 5000 checked constants, the presence of
`NumLean.Buffer.ext`, `NumLean.ArrayType.ext` and `Float.ofBits_toBits`, and a negative test that
the per-constant check flags `Lean.ofReduceBool` and `sorryAx` (and not `Nat.add_comm`). Limitation:
private declarations of imported modules are not visible in the importing module; they are covered
through the precomputed lists of the public declarations that use them. Unfinished-proof
placeholders occur only in commented-out code: `NumLean/Misc/VerifiedTensor.lean:102`,
`NumLean/Data/Vector/TensorAlgebra/Lemmas.lean:131`,
`NumLean/Data/Vector/TensorType/CopySlice.lean:72` and `:108`,
`NumLean/Data/FinHTuple/FinHTupleMap.lean:324` and `:913`,
`NumLean/Data/HTuple/RangeIteratorSpec.lean:48` and `:61`, `NumLean/Interfaces/Fold/Filter.lean:89`.
The tests use no native-code decision tactic: the checks formerly written with it
(`Tests/ForAllNotation.lean`, `Tests/HTupleCoercions.lean`, `Tests/HTupleRangeIterators.lean`,
`Tests/VectorRangeIterators.lean`) are `#guard`s.
Every `unsafe` declaration of `NumLean/` (90, in 15 files) has its own docstring that names the
logical definition it implements (or its purpose) and the run-time assumption that makes it sound
(`USize` offsets with `lcProof` bounds, sizes trusted through `tensorOfData`/`ofBytesUnchecked`, C
kernels that keep size and layout). The reinterpreting views are `Buffer.unsafeToByteArray`,
`tensorOfData`, `Complex64` `ofBytesUnchecked` and `elemCount`, `Bytes.allocUninit`,
`Bytes.unshareUninit`, `Bytes.unboxIndex` and `Bytes.ltSizeDiv`; code that passes
`unsafeToByteArray` to C states that the kernel only computes on the decoded values, so the NaN
payload caveat does not reach the logic.

**README.** `NumLean/Interfaces/README.md` has a `## Storage` section: the layers (`ByteRepr`,
`Buffer` as a quotient, `ArrayType` with `uget`/`uset`, `HasFlatRepr`, `Tensor`, the algebra
classes), the inline-extern fast paths and how to check one, the alignment policy, no transitional
code, the float bits and the audit, and the list of `unsafe` views with their files.

### Downstream findings

Read-only findings for the downstream projects (SciLeanReborn, NumLeanAD, LeanFMM, LeanFEM), which
build against `master` (`d11b7cc`) through `path = "../NumLean"`. They are not edited here.
All four surveys are by reading only (no build); the replacements are not checked by a compiler,
and the run-time checks (`scileantests`, `fmmtest`, `fmmbench`) are to be run when a project is ported.

#### Breaking changes of the storage switch

Source: `git diff master HEAD -- NumLean lakefile.lean c NumLean.lean` (149 files, +7051/−11707) and
the Phase 1–2 sections above. Paths are relative to `NumLean/`. Every row has a label (`R` removed,
`C` changed, `U` unchanged) for the downstream steps to cite. Throughout, a *storage* `Ks : Type` is
an `ArrayType Ks K`; `Buffer K` is the packed storage of `ByteRepr K n` elements (`Data/Buffer/`),
and a sized vector `As n` is now a `Tensor K (Fin n)` over an unsized storage.

##### Removed (with replacement)

| Label | Old (at `master`) | New (now) | How a use is rewritten |
|---|---|---|---|
| R1 | `class VectorType (As : Nat → Type) (A)` (`Interfaces/VectorType/Basic.lean`): `toVector`/`fromVector`, `get`/`set`/`pop`/`push`/`swap`/`append`/`replicate`/`emptyWithCapacity`, `get_spec`/`set_spec`/…; instance for `Vector A` | `class ArrayType (Ks : Type) (K)` (`Interfaces/ArrayType.lean`): unsized, `toArray`/`ofArray` (bijection), `size`, `get`/`uget`/`set`/`uset`/`push`/`pop`/`append`/`swap`/`replicate`/`emptyWithCapacity`/`ofFn`/`ofFnBlocks`; laws `toArray_*`, `size_eq`, `get_eq`; instances `Buffer K` (`Data/Buffer/ArrayType.lean`) and `Array K` | `[VectorType As A]` becomes `[ArrayType Ks K]`; `As n` becomes `Ks` plus a bound proof `i < ArrayType.size xs`; `toVector`/`fromVector` become `toArray`/`ofArray`; `get_spec` becomes `get_eq`; `set_spec` becomes `toArray_set`; `n`-indexed results (`pop : As (n+1) → As n`, `push : As n → As (n+1)`) lose the index and get `size_pop`/`size_push` lemmas |
| R2 | `VectorType` lemmas `VectorType.ext`, `get_replicate`, `get_set_eq/ne`, `get_pop`, `get_push_lt/eq`, `get_append_left/right`, `get_swap_*`, `toVector_injective`, `induction_on` | `ArrayType.ext` (needs `size xs = size ys`), `ArrayType.ext_toArray`, `ArrayType.get_set_eq/ne`, `get_push_lt/eq`, `get_pop`, `get_append_left/right`, `get_swap_*`, `toArray_injective`, `uget_uset_ne`, `get_congr`, `size_*` (`Interfaces/ArrayType.lean`) | add the size hypothesis or let `simp` discharge it with the `size_*` lemmas |
| R3 | `Float64Vector n`, `Float64Array := FloatArray` (`Data/Scalars/Float64/Float64Vector.lean`, `Float64Array.lean`), instances `VectorType Float64Vector Float64`, `GetElem`/`SetElem`/`LawfulSetElem (Float64Vector n)`, `Float64Vector.replicate/push/pop/swap/append/cast/simpCast/emptyWithCapacity` | `Buffer Float` (`Data/Buffer/`, `ByteRepr Float 8`) | `Float64Vector n` becomes `Tensor Float (Fin n)` (tensor code) or `Buffer Float` with `Buffer.size` (storage code); `xs[i]` on a vector becomes `Buffer.get xs i h`/`ArrayType.get` with a bound proof, or `xs[i]` on a tensor; `FloatArray` payloads are `Buffer.ofArray`/`Buffer.toArray` (a `Buffer Float` is a `ByteArray`, not a `FloatArray`); `cast`/`simpCast` disappear (no size index) |
| R4 | `Float32Array`, `Float32Vector n`, `VectorType Float32Vector Float32`, `List.toFloat32Array`, `Float32Array.uget/uset/push/replicate/…` (`Data/Scalars/Float32/Float32Array.lean`, `Float32Vector.lean`, `VectorType.lean`); externs `lean_float32_array_*` | `Buffer Float32` (`ByteRepr Float32 4`) | as R3; `Float32Array` loops become `Buffer.uget`/`uset` loops; `ofList` becomes `Buffer.ofArray (List.toArray l)` |
| R5 | `Complex64Vector n`, `VectorType Complex64Vector Complex64` (`Data/Scalars/Complex64/Complex64Vector.lean`, `VectorType.lean`; interleaved `FloatArray`, `pushPair`, `toVector`/`ofVector`) | `Buffer Complex64` (`ByteRepr Complex64 16`: interleaved `re`, `im` doubles) | as R3; direct `FloatArray` access to the interleaved data becomes `Buffer.unsafeToByteArray` (documented `unsafe` view) or `Buffer.get` |
| R6 | `Complex32Vector n`, `VectorType Complex32Vector Complex32` (`Data/Scalars/Complex32/Complex32Vector.lean`, `VectorType.lean`) | `Buffer Complex32` (`ByteRepr Complex32 8`) | as R3 |
| R7 | `ByteVector n`, `VectorType ByteVector UInt8` (`Data/Scalars/UInt8/ByteVector.lean`, `VectorType.lean`) | `Buffer UInt8` (`ByteRepr UInt8 1`) | as R3 |
| R8 | `Float64Vector.tensorSum/Axpy/AxpySelf/Scal/Dot/Mul/Gemv/Ger/Gemm/ScatterAdd`, `Float64Vector.copySlice/copySliceSelf/swapSliceSelf`, the `unsafe` `…Impl`/`…ImplRec` loops (`Data/Scalars/Float64/TensorAlgebra.lean`, `TensorType.lean`, `Impl/TensorAlgebra.lean`, `Impl/TensorType.lean`), instances `TensorRingOps Float64Vector Float`, `TensorType Float64Vector`, `TensorScatterAddOps Float64Vector Float`; the `Complex64` `…Impl` loops and `Complex64Vector` instances | the generic instances for every `ArrayType`: `instTensorRingOpsOfArrayType`, `TensorType` instance, `instTensorScatterAddOpsOfArrayType` (`Data/ArrayType/TensorAlgebra.lean`, `TensorType.lean`, `TensorScatter.lean`; loops in `Data/ArrayType/Impl/`, namespace `ArrayType`); `Complex64` keeps native `dot`/`gemv`/`gemm` (`instTensorRingOpsBufferComplex64`, `Data/Scalars/Complex64/TensorAlgebra.lean`) | calls through the classes (`tensorDot`, …) change only in their argument types (C5); direct calls `Float64Vector.tensorX` become `ArrayType.tensorX` (the generic loops) or the class method |
| R9 | `TensorType (Vector α)`, `TensorRingOps (Vector K) K`, `LawfulTensorRingOps (Vector K) K`, `TensorScatterAddOps (Vector K) K` and its lawful instance (`Interfaces/TensorType.lean`, `TensorAlgebra.lean`, `TensorScatter.lean`); spec storage `Vector ℝ`, `Vector ℂ` (`Data/Scalars/Real.lean`, `Real/ComplexModel.lean`, `Real/RealModel.lean`) | the generic instances at `Array K` (`instLawfulTensorRingOpsArray`, `instLawfulTensorScatterAddOpsArray`); `HasDefaultFlatRepr ℝ (Array ℝ)`, `HasDefaultFlatRepr ℂ (Array ℂ)`, `RealModelOps ℝ (Array ℝ)` | `Vector ℝ` as a tensor storage becomes `Array ℝ`; `Vector.tensorX` functions (`Data/Vector/TensorAlgebra/`) stay as the specifications |
| R10 | `HasFlatRepr.toTensor`, `HasFlatRepr.get_toTensor_eq_getComp`, `HasFlatRepr.get_toTensor`, `HasFlatRepr.vector_ext`, `HasFlatRepr` fields `get_replicate`, and the `Prod` helpers `prodToTensor`, `prodReplicate`, `prod_get_toTensor_eq_getComp` (`Interfaces/HasFlatRepr/Basic.lean`, `Prod.lean`) | new field `ofFn` (with `size_ofFn`, `array_get_ofFn`), `HasFlatRepr.get_ofFn`, `HasFlatRepr.array_ext` (extra size hypotheses), `prodOfFn`, `prodBlock`, `size_prodPush` | `toTensor x` becomes `ofFn 1 fun _ => x`; `vector_ext` becomes `array_ext` with the two size proofs |
| R11 | `NumLean/Experimental/` (`BTuple`, `DyadicInterval`, `FloatP`, `HList`, `HVector`, `IdxP`, `KernelExpr`, `Layout`, `RatInterval`, `Interfaces/Device`, `Interfaces/Interval`, `Meta/CCompiler`), `NumLeanExperimental.lean`, its `import` in `NumLeanAll.lean`, the `NumLeanExperimental` `lean_lib`, and the tests `Tests.CCompiler`, `Tests.HVector` | none: removed (owner, 2026-10-20); kept on branch `archive/experimental`, commit `6c1677f` | a downstream use must take the code from that branch |
| R12 | `lakefile.lean` targets: `lean_lib NumLean.Data.Scalars.Float32.Float32Array`, `…Float64.Float64Array`, `Tests.Float32ArrayEval`, `NumLeanExperimental`, `Tests.HVector`, `Tests.CCompiler` | added: `lean_lib NumLean.Data.ByteRepr.Native` and `NumLean.Data.Scalars.FastLiterals` (both `precompileModules`, `Init` only), `lean_exe bufferBenchmark`, `tensorOpsBenchmark`; `NumLean.Data.Scalars.Complex64.NativeKernels` keeps `libNumLeanNative` | a downstream `lakefile` that names a removed target must drop it; `precompileModules` of NumLean's own libs is unchanged for downstream `#eval` |
| R13 | C files `c/float_array_tensor_ops.c` (`numlean_float_array_append/pop/replicate/replicate2`) and `…_test.c`, `c/generated/extern_fill.c`, `c/generated/extern_scalar.c`, `c/float32_array.c` (empty); in `c/scalar_arrays.c` the `lean_float32_array_*` and `lean_float_array_reserve`, `lean_unbox_float(32)`, `lean_sarray_set_size` helpers (the `Int32Array`/`Int64Array`/`USizeArray` functions stay) | none: `Buffer` uses inline C in `Data/ByteRepr/Native.lean` (`@[extern c inline]`, no C file) | a downstream that links these symbols must drop them |

##### Changed signatures

| Label | Old | New | How a use is rewritten |
|---|---|---|---|
| C1 | `class HasFlatRepr (X) (Ks : Nat → Type) (nX) [VectorType Ks K]`, `HasDefaultFlatRepr X (Ks : Nat → Type)` (`Interfaces/HasFlatRepr/Basic.lean`); `get/set/push/replicate` with a size index `n` and `off + nX ≤ n` | `HasFlatRepr (X) (Ks : Type) (nX) [ArrayType Ks K]`, `HasDefaultFlatRepr X (Ks : Type)`; bounds are `off + nX ≤ ArrayType.size ks`; results carry `size_set`, `size_push : size (push ks x) = size ks + nX`, `size_replicate : n * nX`, `size_ofFn`; field renames `getComp_get_eq_vector_get` → `getComp_get_eq_array_get`, `vector_get_set_eq/ne` → `array_get_set_eq/ne`, `vector_get_push_lt/eq` → `array_get_push_lt/eq`, `get_replicate` → `array_get_replicate` | an instance is rewritten field by field: drop the `n`, add the `size_*` proofs, add `ofFn`, delete `toTensor`; `deriving HasFlatRepr` (`Interfaces/HasFlatRepr/Deriving.lean`) is regenerated against `Ks : Type`, the derived instance is over `Array`-like storages and needs no change in the user's `deriving` line |
| C2 | `structure Tensor (X) (I)` with `data : Ks (nI * nX)`; `Tensor.mk xs`; `⟨xs⟩`; `Tensor.getElem_mk xs i` (`Data/Tensor/Basic.lean`) | `data : Ks` and `size_data : ArrayType.size data = nI * nX`; `Tensor.mk xs h`; `getElem_mk xs hxs i`; new `Tensor.flat`/`ofFlat` (storage reinterpreted as `Tensor K (Fin (nI*nX))`), `Tensor.toVector`/`ofVector`, `Tensor.uget`/`uset`, `index_lt_size`, `offset_add_width_le_nI_mul` | `⟨xs⟩` becomes `⟨xs, h⟩`; `x.data` as a sized vector becomes `x.flat` (a tensor) or `x.data` with `x.size_data`; `rcases x with ⟨xs⟩` becomes `⟨xs, hxs⟩` |
| C3 | `Tensor.ofFn [Inhabited X]` (a fill and `for_all` loop), `Tensor.ofVector [Inhabited X]`, `View.extract [Inhabited R]`, `Tensor.gather`/`Bucket` with `[Inhabited K]` (`Data/Tensor/Basic.lean`, `Gather.lean`, `Bucket.lean`, `View.lean`) | no `[Inhabited]`: `Tensor.ofFn` is one `HasFlatRepr.ofFn` (no fill), `ofVector`, `View.extract` (`implemented_by extractImpl`), `gather`/`Bucket` need `[HasDefaultFlatRepr K Ks] [TensorType Ks]` instead | delete the `Inhabited` instance argument; add `[HasDefaultFlatRepr K Ks]` where the instance search asks for it |
| C4 | `TensorType.copyGather src srcMap dst` (a destination of the result size); `VectorType.copyGather` and `copyGatherImpl` | `TensorType.copyGather src srcMap` (allocates the result without a fill); `Vector.copyGather src map` (no `_dst`); `get_copyGather` → `getElem_copyGather` | drop the destination argument; lemma renames `get_copySlice`/`get_copySliceSelf`/`get_swapSliceSelf` → `getElem_*` (`Interfaces/TensorType.lean`) |
| C5 | `TensorType (Ks : Nat → Type)`, `TensorRingOps (Ks : Nat → Type) K`, `LawfulTensorRingOps`, `TensorScatterAddOps`, `LawfulTensorScatterAddOps`, with arguments `xs : Ks n` and laws `toVector (op xs …) = Vector.op (toVector xs) …` (`Interfaces/TensorType.lean`, `TensorAlgebra.lean`, `TensorScatter.lean`) | `Ks : Type` with `[ArrayType Ks K] [HasDefaultFlatRepr K Ks]`; every operation takes and returns `Tensor K (Fin n)`; laws `(op xs …).toVector = Vector.op xs.toVector …` through `Tensor.toVector`; class field names (`toVector_tensorAxpy`, `tensorSum_eq_vector_tensorSum`, …) unchanged | an instance is rewritten with `Tensor K (Fin n)` arguments; callers pass `x.flat` and wrap the result with `Tensor.ofFlat` (`Data/Tensor/Algebra/Ops.lean`, `VMul.lean`, `View.lean`) |
| C6 | `class RealModelOps (R) (Rs : outParam (Nat → Type)) extends VectorType Rs R, …`, `LawfulDataRealModelOps`, `LawfulRealModelOps`, `LawfulRealModel` over `Rs : Nat → Type`; global instance `[RealModelOps R Rs] : HasDefaultFlatRepr R Rs` (`Interfaces/RealModel.lean`) | `Rs : outParam Type`; `RealModelOps` extends `ArrayType Rs R` and `HasDefaultFlatRepr R Rs` (the parent `RealModelOps.toHasDefaultFlatRepr` is the instance); `RealModelOps Float64 (Buffer Float)`, `RealModelOps ℝ (Array ℝ)` | `RealModelOps R (Vec)` instances: replace the sized vector by an `ArrayType` storage |
| C7 | `HasDefaultFlatRepr` instances: `Float` via `RealModelOps Float64 Float64Vector`; `Float32 Float32Vector`; `Complex64 Complex64Vector`; `Complex32 Complex32Vector`; `ℝ (Vector ℝ)`; `ℂ (Vector ℂ)`; none for `UInt8` and the other integers | `Float (Buffer Float)`, `Float32 (Buffer Float32)`, `Complex64 (Buffer Complex64)`, `Complex32 (Buffer Complex32)`, `UInt8 (Buffer UInt8)`; new in `Data/Scalars/Integers.lean`: `UInt16/32/64`, `Int8/16/32/64`; `ℝ (Array ℝ)`, `ℂ (Array ℂ)` | a type annotation naming the old storage (`Tensor Float` stays; an explicit `Float64Vector (n * nX)`) changes to the new storage |
| C8 | `NDArray` (`data : Ks (shape.numel * nX)`, `mk? rank shape (data : Ks n)`), `Tensor.reindex`/`curry`/`uncurry` with `[TensorType Ks] [Inhabited K]`, `cast_tensorShapeSize_roundtrip(_symm)` (`Data/Tensor/NDArray.lean`, `Reshape.lean`) | `data : Ks` and `size_data`; `mk? rank shape data` checks `ArrayType.size data = shape.numel * nX`; `mk?_eq_some` takes the size proof; `curry`/`uncurry`/`reindex` need only `[ArrayType Ks K]` (the storage is reused, only the size proof changes), new `data_curry`/`data_uncurry`/`data_reindex`; `size_data_of_shape_eq` replaces the casts | `{ rank, shape, data }` becomes `{ rank, shape, data, size_data }`; `h ▸ data` casts disappear |
| C9 | `View.extract`, `View` algebra (`copySlice R x.data.data …`) (`Data/Tensor/View.lean`) | `View.extract` is `Tensor.ofFlat (Tensor.ofFn …)` with run-time `extractImpl` (`implemented_by`), new `View.extractMap`; operations call the `Tensor`-typed class methods on `x.data.flat` | none for users of `View.extract`; code that read `x.data.data` reads `x.data.flat` |
| C10 | `Complex64Vector.Native.dot/gemv/gemm/realScal/realAxpy/realDot` on `FloatArray`; C `numlean_complex64_*` (`Data/Scalars/Complex64/NativeKernels.lean`, `c/complex64_tensor_ops.c`) | `NumLean.Complex64.Native.dot/gemv/gemm/realScal/realAxpy/realDot` on `ByteArray` (borrowed inputs, 8-byte alignment assumed); `realScal`, `realAxpy`, `realDot` take the element count `n : USize` | rename the namespace; pass `Buffer.unsafeToByteArray` payloads; `RealAction` (`realScal`/`realAxpy`/`realDot` on `Tensor`) is rewritten on top of them |
| C11 | `FieldOps K extends RingOps K, GroupOps K, NNRatCast K, RatCast K` (`Interfaces/Algebra/Field/Basic.lean`) | `FieldOps` also extends `OfScientific K` (default: Mathlib's `NNRatCast.toOfScientific`; `attribute [instance 1100] FieldOps.toOfScientific`); `LawfulFieldOps.ofScientific_def`; `Float`, `Complex64`, `Prod` instances set `ofScientific := OfScientific.ofScientific` | a user `FieldOps` instance keeps compiling (default); a user type with its own literals sets the field |
| C12 | float literals and `Nat` conversions: core's `OfScientific`/`OfNat` instances | `NumLean.FastLiterals` (`Data/Scalars/FastLiterals.lean`): `@[csimp]` replacements and `high`-priority instances `instOfScientificFloatFast`, `instOfNatFloatFast`, `…Float32Fast`; `instOfScientificComplex64`/`Complex32` (`priority := high`, real part = the float literal) | no source change; a literal's elaborated instance name and, for `Complex64`/`Complex32`, its definitional unfolding differ |
| C13 | Lemmas with bounds `hk : k < nI * nX` (`Data/Tensor/Algebra/Lawful.lean`: `get_data_zero/add/sub/smul/neg/axpy`, `data_ext`) | bounds are `k < ArrayType.size x.data`; new `lt_size_data`, `lt_size_data_of`, `get_data_eq_getElem_flat` | supply `x.lt_size_data hk` or the new bound |
| C14 | `Data/Tensor/HasFlatRepr.lean`: instances for nested `Tensor` | `readBlock`/`writeBlock`/`blockComp`, `size_writeBlock`, `get_writeBlock_of_mem/of_not_mem`; instances `instHasDefaultFlatReprTensor`, `instHasFlatReprTensor` over unsized `Ks`; `unsafe` `readBlockImpl`/`writeBlockImpl`/`writeBlockLoop` | none for users of nested tensors; instance names are new |
| C15 | the specification view of a sized vector: `VectorType.toVector xs` (a `Vector A n`) | `Tensor.toVector xs` (`getElem_toVector`, `toVector_ofVector`, `ofVector_toVector`, `toVector_injective`), `getElem_nat_eq_getElem_toVector` for `Nat` indices | `VectorType.toVector xs` on a storage becomes `ArrayType.toArray xs` (an `Array`), on a tensor `Tensor.toVector` (a `Vector`) |

##### Unchanged for users

| Label | What keeps its meaning | Where |
|---|---|---|
| U1 | notation `K^[n]` (`Tensor K (Fin n)`) and the other `X^[…]` tensor types, `h(…)` shapes, index types `IndexType`/`TensorIndexType` | `Data/Tensor/Notation.lean`, `Index.lean`, `TensorIndexType` |
| U2 | element read `x[i]`, element write `x[i] := v`, `GetElem`/`SetElem`/`LawfulSetElem` on `Tensor X I`, `Tensor.get`/`set` | `Data/Tensor/Basic.lean` |
| U3 | `+`, `-`, `•`, `-·`, `0`, `1`, `Axpy.axpy`, `inner`, norms and the module/inner-product-space instances on `Tensor X I`, and the `*_def` lemmas (`zero_def`, `add_def`, `sub_def`, `smul_def`, `axpy_def`, `neg_def`) | `Data/Tensor/Algebra/Ops.lean`, `Lawful.lean`, `AdjointSpace.lean` |
| U4 | `matVecMul`, `vecMatMul`, `matMul` and `*ᵥ`, `getElem_matVecMul_fin`, `getElem_vecMatMul_fin` | `Data/Tensor/Algebra/VMul.lean`, `Equiv.lean` |
| U5 | `TensorType`, `TensorRingOps`, `LawfulTensorRingOps` as *interface names*, the `Vector.tensorX` specifications, `Layout`, `LookupMap`, `FinHTuple`, `HTuple` | `Interfaces/`, `Data/Vector/`, `Data/Tensor/Layout.lean` |
| U6 | `Tensor.gather`, `Tensor.scatterAdd`, `Bucketed`, `Ragged`, `View` operations (`copySlice`, `axpy`, `gemv`, `gemm`, …) as names and meaning | `Data/Tensor/Gather.lean`, `Scatter.lean`, `Bucket.lean`, `Ragged.lean`, `View.lean` |
| U7 | scalar types and their algebra instances: `Float`/`Float64`, `Float32`, `Complex64`, `Complex32`, `UInt8`, `ℝ`, `ℂ` (`RingOps`, `FieldOps`, `RCOps`, `ROps`) | `Data/Scalars/` |
| U8 | `Int32Array`, `Int64Array`, `USizeArray` (not on the removal list), `ScalarArrays` | `Data/ScalarArrays.lean`, `c/scalar_arrays.c` |

Additions that do not break a downstream build but are new API: `Interfaces/ByteRepr.lean`,
`Interfaces/ArrayType.lean`, `Data/Buffer/{Basic,Ops,InPlace,ArrayType}.lean`,
`Data/ByteRepr/{Scalars,Lemmas,Native}.lean`, `Data/ArrayType/` (generic tensor instances and their
`Impl/` loops), `Data/Scalars/{Integers,FastLiterals}.lean`,
`Data/Scalars/Float64/Bits.lean`, `Float32/Bits.lean` (`Float.ofBits_toBits`),
`Data/Scalars/Complex32/RealAction.lean`; `Data/Tensor/Reshape.lean`, `Data/Vector/LayoutMap.lean`, `Data/Vector/TensorScatter.lean`, `Data/Vector/TensorType/CopyGather.lean` and `Interfaces/Fold/Fin.lean` are newly listed in `NumLean.lean`.

#### SciLeanReborn

Survey of `/home/tskrivan/Documents/SciLeanReborn`, branch `master`, commit `f8418f9` (clean tree; 254
tracked `.lean` files; `lakefile.toml` requires NumLean by `path = "../NumLean"`). Read-only: `git
ls-files`, `grep` and file reads, no `lake`. Nothing was built, so the replacements below are
derived from the catalogue (labels `R*`, `C*`, `U*` above) and from reading the code, not checked by
a compiler; the proofs marked "redo" must be tried. Paths are relative to the SciLeanReborn root.

##### 1. The 20 files that name removed or changed storage types

The grep `VectorType|HasFlatRepr|HasDefaultFlatRepr|FloatArray|Float64Vector|Float32Vector|Float64Array|Complex64Vector|Complex32Vector|ByteVector|Float32Array`
matches 44 lines in 20 files. `Float64Vector`, `Float32Vector`, `Float64Array`, `Complex64Vector`,
`Complex32Vector`, `ByteVector`, `Float32Array` do not occur at all. 8 of the 20 files break through
their own uses (A); 11 only through the `{Rs : ℕ → Type}` binder of §2 (B); 1 does not break (C).

(A) Files with uses that need an edit:

| File:lines | Use | Breaks (label) | Replacement |
|---|---|---|---|
| `FiniteDifferences/Internal/Spec/CompactLele.lean:38-39` | `[HasDefaultFlatRepr Y (Vector ℝ)] [HasFlatRepr Y (Vector ℝ) nY]` | `Vector ℝ` is no `ArrayType` any more (R9, C1, C7): the binder does not elaborate | `Vector ℝ` → `Array ℝ` (the spec storage of `ℝ`, `ℂ`; the instance `RealModelOps ℝ (Array ℝ)` is the one the `Impl` terms use) |
| `FiniteDifferences/Internal/Spec/Poisson.lean:140-141` | same two binders | R9, C1, C7 | same |
| `FiniteDifferences/Internal/Spec/Stencils.lean:58-59` | same two binders on `writeLoop_get` (`HasFlatRepr X (Vector ℝ) nX`) | R9, C1, C7 | same |
| `LinearAlgebra/DirectSpec.lean:145, 172` | same two binders on `solveTridiagonal_isSome_of_dominant` and the cyclic one | R9, C1, C7 | same |
| `LinearAlgebra/Internal/Spec/Tridiagonal.lean:56, 86, 407-408, 723-724` | the same binders on three `variable` lines and two theorems | R9, C1, C7 | same; the proofs use only `Tensor.getElem_*`, `Tensor.getElem_ofFn`, `Tensor.getElem_set_*` (all kept, U2, C3), so no proof change is expected |
| `LinearAlgebra/Internal/Spec/Arnoldi.lean:54-55` | `{Ks : ℕ → Type} [VectorType Ks K] [TensorType Ks] [Inhabited K]` on the `Curry` section | R1, C5, C8: `Ks : ℕ → Type` and `VectorType` are gone; `curry`/`uncurry` need no `TensorType`/`Inhabited` | `{Ks : Type} [ArrayType Ks K]`, drop `[TensorType Ks] [Inhabited K]` |
| same, 59-62 | `cast_cast_data (h : a = b) (h' : b = a) (d : Ks a) : h' ▸ h ▸ d = d` and its use in `curry_uncurry` (`cases x with \| mk d`, `congrArg Tensor.mk`) | C2, C8: no size index, no casts; `Tensor.mk` takes a size proof | delete `cast_cast_data`; `curry_uncurry` is `rfl` or `by cases x; rfl` (`Tensor.data_curry`/`data_uncurry` are `rfl`, the size field is a proof). Redo, simpler |
| same, 70-77 | `curry_zero` via `h ▸ VectorType.replicate (As := Ks) a 0 = VectorType.replicate b 0` | R1, C2: sized `replicate` and casts gone | `Tensor.ext`-style proof: both storages are `ArrayType.replicate _ 0` of sizes `nI * nJ * nX` and `nI * (nJ * nX)`, equal by `Nat.mul_assoc` (`simp [Tensor.zero_def, Nat.mul_assoc]` is the first thing to try). Redo |
| same, 218-223 | `get_zero_nested`: `HasFlatRepr.ext (Ks := Vector ℝ)`, `show _ = VectorType.get (VectorType.replicate (As := Vector ℝ) (nI * 1) 0) j h` | R1, R2, R9: `VectorType.get/replicate` and `Vector ℝ` gone | `(Ks := Array ℝ)`; `ArrayType.get (ArrayType.replicate _ 0) j h` is closed by `ArrayType.get_replicate` (the bound `h` now reads `j < ArrayType.size …`). Redo |
| `LinearAlgebra/Internal/Spec/Lanczos.lean:44-46, 54` | the same `Curry` binders and `uncurry_curry` with `cast_cast_data` | R1, C5, C8 | as Arnoldi: binders, `uncurry_curry` by `rfl`; the `open … (cast_cast_data)` line goes |
| `ODE/Internal/Spec/Vec.lean:25, 28-32, 40` | `HasFlatRepr.ext (Ks := Vector ℝ)`, `HasFlatRepr.getComp (Vector ℝ) (a * x[i]) 0 hj = … := rfl`, `- TensorRingOps.get_tensorAxpy, TensorRingOps.get_tensorAxpy_id`, `get_copySlice` (docstring) | R9 for `Vector ℝ`; C4/C5: `get_tensorAxpy_id` and `getElem_copySlice` (renamed from `get_copySlice`) are now statements about `Tensor K (Fin n)` read with `[ ]`; the spec goes through `ofFlat` | `(Ks := Array ℝ)`, `getComp (Array ℝ)`; the two theorems `axpy_eq`, `copyInto_eq` must be redone on top of the new `Impl.ODE.axpy`/`copyInto` (see the `ODE/Internal/Impl/Vec.lean` row in §2): one step `(ofFlat T)[i] = T[(toFin i).1]` (`rfl`; NumLean has it as a private lemma `getElem_ofFlat_scalar` in `Tensor/Algebra/Equiv.lean`), then `get_tensorAxpy_id` / `getElem_copySlice` |

(B) Files whose uses are the generic binders `[HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY]` and keep
working (same class heads, C1 changes only the field layout): `Interpolation/Basic.lean:25`,
`Interpolation/Internal/Impl/{Barycentric:37, Chebyshev:24, Interp1D:31, Interp2D:21, Piecewise:35,
Spline:51}.lean`, `Interpolation/Types.lean:45, 56`, `LinearAlgebra/Direct.lean:91-92, 103-104`,
`LinearAlgebra/Internal/Impl/Tridiagonal.lean:39, 79`, `SciLeanRebornTests/LinearAlgebra.lean:485`
(`triRow`). They break only because `Rs` is declared `ℕ → Type` in the same signatures (C6, §2);
after `{Rs : Type}` the `HasFlatRepr Y Rs nY` binders elaborate unchanged, and they never use the
fields of `HasFlatRepr`. `SciLeanRebornTests/LinearAlgebra.lean:484` also has `{Rs : ℕ → Type}`
on `triRow`.

(C) `SciLeanRebornTests/ODE.lean:2293` and `:2317` mention `FloatArray` and `tensorAxpyImpl`/`copySliceImpl`
in a docstring (see §2, run-time story). No code.

##### 2. Indirect breakage in the other files

1. **`{Rs : ℕ → Type} [RealModelOps R Rs]` (C6): the dominant breakage.** 99 files bind it (the 99
   files that mention `RealModelOps`; 151 occurrences of `Rs : ℕ → Type` plus 2 of `Ks : ℕ → Type`,
   the latter in the Arnoldi/Lanczos rows above; the 2 `Ks` files may or may not also bind `Rs`): the class `RealModelOps R (Rs : outParam Type)` no
   longer takes `ℕ → Type`, so every one of these signatures is a type error. Distribution
   (files): `FiniteDifferences` 16, `Interpolation` 10, `LinearAlgebra` 25, `ODE` 19,
   `Optimization` 11, `Quadrature` 8, `RootFinding` 8, `SciLeanReborn/Basic.lean` (the two
   `ValueSpace` instances, lines 40-44, and the docstring at line 12), one test file. Replacement:
   `{Rs : ℕ → Type}` → `{Rs : Type}`, mechanical (`sed`), no other change at the binder. `Rs` is an
   `outParam`, so call sites at `Float` and `ℝ` still find `RealModelOps Float (Buffer Float)` and
   `RealModelOps ℝ (Array ℝ)`.
2. **`ODE/Internal/Impl/Vec.lean:34, 43` (C2, C5, C4): the `Tensor` constructor over class results.**
   `axpy` and `copyInto` build `{ data := TensorRingOps.tensorAxpy a x.data map y.data map hmap }` and
   `{ data := TensorType.copySlice (K := R) x.data map dst.data map hmap }`: `x.data` is no longer
   a sized `Tensor`-like vector, the methods take and return `Tensor R (Fin (nI * 1))`, and `Tensor.mk`
   needs `size_data`. Replacement: `Tensor.ofFlat (TensorRingOps.tensorAxpy a x.flat map y.flat map
   hmap)` and `Tensor.ofFlat (TensorType.copySlice x.flat map dst.flat map hmap)` (the same
   idiom as NumLean's `Tensor/Algebra/Ops.lean`, `View.lean`); `flat`/`ofFlat` reinterpret the same
   storage, so the in-place behaviour documented in the file (unique `y` is reused) is kept in
   principle. The `NumLean has no user-level axpy (GAP(N7))` and `no Tensor.copy (GAP(N8))`
   comments stay true.
3. **Uses ruled out by grep** (no match in the 254 files): `Tensor.mk` with an anonymous
   constructor outside Arnoldi/Lanczos/ODE `Vec`; `.data` of a tensor outside ODE `Vec`; direct
   `TensorRingOps.*`/`TensorType.*`/`TensorScatterAddOps.*` calls outside ODE `Vec` (the other hits are
   docstrings); `copyGather` or `copySlice` with a destination (the only `copySlice` call is the
   ODE `Vec` one, which has a destination by design and keeps it, C4 concerns only `copyGather`);
   `[TensorType …]`/`[TensorRingOps …]`/`[LawfulTensorRingOps …]` binders (only the two `[TensorType Ks]`
   of Arnoldi/Lanczos); `LawfulRealModelOps`/`LawfulDataRealModelOps`; `HasFlatRepr.toTensor`,
   `vector_ext`, `get_toTensor` (R10); `Float64Vector`/`FloatArray` in code; `NumLean.Experimental`
   imports (SciLeanReborn imports `NumLean` and `NumLean.Interfaces.RealModel` only, `Basic.lean:3-4`);
   `GetElem` on a raw storage (no `Buffer`/`ArrayType`/`ByteArray` in the sources).
4. **`[Inhabited …]` (C3).** 106 `letI : Inhabited R := ⟨0⟩` (or `Y`) in 28 files and 32 lines with
   `[Inhabited ℝ]`/`[Inhabited K]` binders (11 files) in the Spec theorems of Arnoldi, GMRES, Lanczos, Ritz,
   Spline, Adaptive exist for `Tensor.ofFn`, `ofVector`, `gather`, `View.extract`. They keep
   compiling (an instance that is no longer needed is harmless), so they are not a break; they can be
   deleted in a later cleanup, except where an `Inhabited` instance serves `getElem!` or `Array`
   lemmas (the `Adaptive.lean`/`Fixed.lean`/`Dense.lean` `Array` lemmas), which are not storage.
5. **Lemma names SciLeanReborn uses from NumLean** (47 qualified names `Tensor.*`, `TensorRingOps.*`,
   `TensorType.*`, `HasFlatRepr.*`, `IndexType.*`, `NDArray.*`, `View.*`, `Layout.*`): each exists in the
   branch (checked by grep for the last component). The ones whose statement changed are
   `Tensor.get_ofVector` (no `[Inhabited X]`), `TensorRingOps.get_tensorAxpy_id`, `get_tensorAxpy`
   (now `getElem` on `Tensor`, C5/C13) and `get_copySlice` (renamed `getElem_copySlice`, C4): all
   used only in `ODE/Internal/Spec/Vec.lean` (§1) and, for `get_ofVector`, in
   `FiniteDifferences/Internal/Spec/{Compact,SSP}.lean` and `ODE/Internal/Spec/Tableau.lean`
   (~30 `rw [Tensor.get_ofVector]`, which still apply: the lemma only lost its instance argument).
6. **`h ▸` casts on sized storage**: only `cast_cast_data` (Arnoldi, §1); all other `▸` are on
   scalars and propositions. **`Tensor.ofFn` internals**: no `unfold Tensor.ofFn`/`simp [Tensor.ofFn]`
   (only `Tensor.getElem_ofFn`, kept). **Run-time story (not verified):** the ODE memory tests of
   `SciLeanRebornTests/ODE.lean` (`testHeatMemory`, around lines 2280-2330) assert that no buffer is
   allocated per step (page faults; `axpy`/`copyInto` run in place on unique buffers), and print the
   small-allocation counts (99 per RK4 step, 286/283 per Dormand–Prince attempt, "5 in
   `tensorAxpyImpl`/`copySliceImpl`", "6 per `axpy`/`copyInto`"). With the generic loops of
   `Data/ArrayType/Impl/` (`ArrayType.tensorAxpyImpl`, `copySliceImpl`) the page-fault assertion must
   hold if `flat`/`ofFlat` keep the buffer unique; the printed counts will differ and the docstring
   (names and numbers) is to be updated. This is the one place where the run-time story is not
   settled by reading and needs `lake exe scileantests` after the port. `bench/` and `reference/`
   hold timings of the old storage and must be re-measured.

##### 3. Things that do not break

- The `deriving`/instance machinery of SciLeanReborn: no `HasFlatRepr` instance or `deriving` in the
  sources (the 30 `HasFlatRepr` hits are binders, §1(B)).
- All uses of the tensor API in the `Impl` code at `Float` and in the `Spec`/`Theory` code at `ℝ`:
  `X^[…]` types, `x[i]`, `x[i] := v`, `Tensor.get`/`set`/`ofFn`/`ofVector`, `Tensor.getElem_*`
  lemmas, `+`, `-`, `•`, `inner`, `matVecMul`, `*ᵥ`, `Axpy.axpy`, norms (U1–U4, U6); `for_all`/
  `for_all_fast` loops and `Layout`/`FinHTuple` (U5).
- Mathlib-side `Theory/` files (no NumLean storage), the scalar instances (`Float`, `ℝ`, `ℂ`; U7), the
  executables' link line (`-lNumLeanNative` is still built; the scalar-array C remains, U8, R13).
- Literal handling (C11, C12): `Float` literals now go through the fast instances; SciLeanReborn needs
  no change, and `FieldOps` instances in SciLeanReborn: none.

##### 4. Summary

- **Files that break: 106 of 254**: the 101 files with a `: ℕ → Type` binder (99 with
  `Rs : ℕ → Type` plus `[RealModelOps R Rs]`, 2 with `Ks : ℕ → Type`: Arnoldi, Lanczos) together with
  the 5 files that name the storage types outside that set (the grep union of the two sets is
  101 + 20 - 14 = 107; the sixth file outside the binder set, `SciLeanRebornTests/ODE.lean`, only
  mentions `FloatArray` in comments, (C) of §1, and does not break). `ODE/Internal/Impl/Vec.lean`
  is one of the 99. The other 148 files compile unchanged by this reading; the unknown among them is
  whether `Spec` proofs at `ℝ` are sensitive to the storage under `ℝ^[n]` changing from `Vector ℝ` to
  `Array ℝ` (they use only the `Tensor.*` API, so a failure is not expected).
- **Uses:** 151 `Rs : ℕ → Type` binders and 2 `Ks : ℕ → Type` (mechanical); 20 lines with
  `Vector ℝ` in 7 files (`CompactLele` 2, `Poisson` 2, `FiniteDifferences/Internal/Spec/Stencils` 2,
  `DirectSpec` 2, `Arnoldi` 2, `Spec/Tridiagonal` 6, `ODE/Internal/Spec/Vec` 4: mechanical
  `Vector ℝ` → `Array ℝ`), among them the explicit arguments in Arnoldi (`Ks := …`, `As := …`) and ODE
  `Spec/Vec` (`(Ks := Vector ℝ)`, 2 of its 4 lines); 6 occurrences of `VectorType` on 5 lines of Arnoldi/Lanczos (proofs to
  redo); 2 definitions in ODE `Impl/Vec.lean` (`axpy`, `copyInto`) to rewrite with `flat`/`ofFlat`.
- **Effort:** mechanical: a `sed` of the `Rs`/`Ks` binder over 101 files and of `Vector ℝ` over 7
  files (the 6 above and Arnoldi). Hand work: the two ODE definitions, and six proofs to redo: `axpy_eq`, `copyInto_eq` (ODE
  `Spec/Vec.lean`), `curry_uncurry`, `curry_zero`, `get_zero_nested` (Arnoldi), `uncurry_curry`
  (Lanczos), the last two to four of which should shrink to `rfl`/`simp`. Then one build of the
  whole project, one run of `lake exe scileantests` (ODE memory tests) and re-measured benchmarks.
  Rough size: about one hour of mechanical edits plus one to two hours of proofs and the run-time
  check.
- **Simplifications from the switch:** `cast_cast_data`, the `h ▸` size casts and the
  `Ks : ℕ → Type` binders with `[TensorType Ks] [Inhabited K]` in the Arnoldi/Lanczos `Curry`
  sections disappear (`curry`/`uncurry` reuse the storage; `data_curry`/`data_uncurry` are `rfl`);
  the `GAP(N19)` note about missing `curry`/`uncurry` lemmas is partly answered by them; the 106
  `letI : Inhabited` and the 32 `[Inhabited …]` binder lines in 11 files (those that serve
  `ofFn`/`gather`) become removable; the tensor algebra at `Float` now runs through the generic
  `ArrayType` loops and the fast float literals with no source change.

#### LeanFMM (FastMultipoleMethod)

Survey of `/home/tskrivan/Documents/FastMultipoleMethod` (the repository of the plan's "LeanFMM"),
branch `master`, commit `4fa2fa9` (clean tree; 114 tracked `.lean` files; libraries
`FastMultipoleMethod`, `FMMImpl`, `FMMImplTests`; `lakefile.toml` requires NumLean by
`path = "../NumLean"`). Read-only: `git ls-files`, `grep`, file reads; no `lake`. Nothing was built:
the replacements follow from the catalogue (labels `R*`, `C*`, `U*` above) and the code, and are to
be tried by a build. Paths are relative to the FastMultipoleMethod root.

##### 1. The 25 files that name the removed types

The grep `VectorType|HasFlatRepr|FloatArray|Float64Vector` has 25 files with 70 `VectorType`, 23
`HasFlatRepr`, 10 `FloatArray` and 6 `Float64Vector` words; `Interact.lean` names only
`HasDefaultFlatRepr` (60 occurrences of that class in all) and is added below as the 26th.
`FMMImpl` is generic in the storage: every signature has the same four binders, so almost all of the
uses are one pattern.

(A) **The binder pattern (R1, C1, C5, C6, C7).** `{Cs : ℕ → Type} [HasDefaultFlatRepr C Cs]
[VectorType Cs C] [TensorRingOps Cs C] [Inhabited C]` (and the same with `Rs`, `Vs`/`K`/`nV`,
`Ps`/`K`/`nP`: `[VectorType Vs K] [HasFlatRepr V Vs nV]`). 51 binders `X : ℕ → Type` in 21 files; 50
`[VectorType …]` binders in the same files. After the switch `Cs : Type` and the class is
`ArrayType`: `{Cs : Type} [ArrayType Cs C] [HasDefaultFlatRepr C Cs] [TensorRingOps Cs C]`
(`TensorRingOps`/`TensorType` need `[ArrayType Ks K] [HasDefaultFlatRepr K Ks]`, which the binder
list already has, in this order), `{Vs : Type} [ArrayType Vs K] [HasFlatRepr V Vs nV]`. `[Inhabited C]`
stays (it is used for `Array.getD default`, not for storage). Mechanical: `sed` of `ℕ → Type` →
`Type` and `VectorType` → `ArrayType` on the binder lines. `[HasFlatRepr R Rs 1]`, `[HasFlatRepr V Rs 3]`
(`Potentials.lean`, `RealField3D.lean`) keep their meaning: the scalar instance is generic over
`ArrayType`. The files and lines:

| File | Lines |
|---|---|
| `FastMultipoleMethod/Basic.lean` | 45 (`[VectorType Rs R] [TensorRingOps Rs R] [TensorType Rs]`, `{Rs : ℕ → Type}` at 44) |
| `FastMultipoleMethod/Potentials.lean` | 40-42, 61-65, 80-84 (three theorems/defs) |
| `FastMultipoleMethod/Impl/Flat/Laplace2D.lean` | 31-32, 37 (`structure Sources` binders) |
| `FastMultipoleMethod/Impl/Flat/Laplace3D.lean` | 35-39, 47-48 (`structure Sources`) |
| `FastMultipoleMethod/Impl/Flat/RealField.lean`, `RealField3D.lean` | 21-24; 24-29 |
| `FastMultipoleMethod/Impl/Flat/Tree.lean` | 75-76, 168-169 |
| `FastMultipoleMethod/Impl/Laplace2D/Ops.lean` | 28-29 |
| `FastMultipoleMethod/Impl/Laplace3D/Ops.lean` | 31-32, 708-709 (`M2LFactors`), 727-728 (`M2LCache`), 733-734, 1004-1005 |
| `FastMultipoleMethod/Spec/Flat/Evaluation.lean` | 58, 114 |
| `FastMultipoleMethod/Spec/Flat/EvaluationWrites.lean` | 97 |
| `FastMultipoleMethod/Spec/Flat/M2LBatchRefinement.lean` | 205, 456 |
| `FastMultipoleMethod/Spec/Flat/TreeBuild.lean`, `TreeCoverage.lean`, `TreeShape.lean`, `Upward.lean` | 43-44; 55, 218; 203, 537-538; 15 |
| `FMMImplTests/Laplace3DFMM.lean`, `Laplace3DOps.lean`, `Laplace3DStyles.lean`, `Main.lean` | 359-363; 787-788, 1066-1067; 48-49, 516-517, 761-762; 499-500 |

(B) **`FastMultipoleMethod/Impl/VecOf.lean` (21 `VectorType`, 4 `HasFlatRepr`, 5 `Float64Vector`, 1
`FloatArray`): the local `VecOf` and the hand-written storage of `Float3`.** Breaks: (i)
`Float3.replicateData : Float64Vector (n * 3)` built from `Array.ofFn` and `FloatArray.size` (R3);
(ii) `instHasDefaultFlatReprFloat3 : HasDefaultFlatRepr Float3 Float64Vector` (R3, C7); (iii)
`instHasFlatReprFloat3 : HasFlatRepr Float3 Float64Vector 3` with the fields `get`/`set`/`push` on
`VectorType.get/set/push`, `getComp_get_eq_vector_get`, `vector_get_set_eq/ne`,
`vector_get_push_lt/eq`, `toTensor`, `get_toTensor_eq_getComp`, `replicate`, `get_replicate` (R1,
R10, C1); (iv) the `VecOf` section binders `{Rs : Nat → Type} [VectorType Rs K] [Inhabited K] [TensorType Rs]`
(R1, C5); (v) `ofCoords`/`toCoords` with `Nat.mul_one dim ▸ x.data` (C2, C8).
   Replacement (recommended, **route A**: keep `Float3` as three scalars over the scalar storage):
   1. `instHasDefaultFlatReprFloat3 : HasDefaultFlatRepr Float3 (Buffer Float)` (the same default
      as `Float`, so `Float3^[n]` and `(Float^[3])^[n]` share one packed `Buffer Float`).
   2. `instHasFlatReprFloat3 {Ks : Type} [ArrayType Ks Float] : HasFlatRepr Float3 Ks 3`
      (generic in the storage, which the old one could not be). Field by field: `get` with
      `ArrayType.get ks off _` (the bound is now `off + 3 ≤ ArrayType.size ks`); `getComp_get_eq_array_get`
      (no `n`); `set` as three `ArrayType.set`s plus the new `size_set` (`by intros; simp`);
      `array_get_set_eq`/`array_get_set_ne` as the old proofs with `ArrayType.get_set_ne`; `push` as
      three `ArrayType.push`es plus `size_push`; `array_get_push_lt/eq`; **delete** `toTensor`,
      `get_toTensor_eq_getComp` (R10); `replicate n p := ArrayType.ofFnBlocks n 3 (fun _ => p)
      (fun q j => q.comp j)` with `size_replicate`, `array_get_replicate`; **new** field `ofFn n f :=
      ArrayType.ofFnBlocks n 3 f (fun q j => q.comp j)` with `size_ofFn`, `array_get_ofFn` (the
      pattern of NumLean's `prodOfFn`, `Interfaces/HasFlatRepr/Prod.lean`). `Float3.replicateData`
      and its `FloatArray.size` simp go away (the blocks are written without a fill, C2).
   3. `VecOf` variables: `{Rs : Type} [ArrayType Rs K] [HasDefaultFlatRepr R Rs] [HasFlatRepr R Rs 1]
      [HasDefaultFlatRepr V Rs] [HasFlatRepr V Rs dim]`; drop `[Inhabited K] [TensorType Rs]` (not needed
      by the two conversions).
   4. `ofCoords x := ⟨x.data, by rw [x.size_data, Nat.mul_one]⟩` and `toCoords v := ⟨v.data, by rw
      [v.size_data, Nat.mul_one]⟩` (or `Tensor.ofFlat`/`flat` composed with `Tensor.reindex` if a lemma
      is wanted). **Zero-copy is kept and is simpler**: the result holds the same `data` object (a
      `Buffer Float`, a `ByteArray` at run time), and the size cast `▸` (erased before) is a proof
      field now. The check `Laplace3D.noCopyCheck` (`FMMImplTests/Laplace3D.lean:98-108`) compares
      `bufferAddr x.data` with `bufferAddr v.data`: it stays valid and must be re-run.

   **Route B (the product layout, optional, closes more of GAP A6 but is not a port):** `ByteRepr
   Float3 24` with `align := 8`, `read`/`write`/`uread`/`uwrite` delegating to the product instance of
   `Float × Float × Float` (offsets `0, 8, 16`; the laws transport by `read_write` etc.), and
   `HasDefaultFlatRepr Float3 (Buffer Float3)`. Then `Float3^[n]` is a `Buffer Float3` (24 bytes per
   point, the same bytes as route A), the hand-written `HasFlatRepr` disappears (the scalar instance
   `HasFlatRepr Float3 (Buffer Float3) 1` applies), and element reads are one fast path
   (`uget`/`uread`). Cost: `ofCoords`/`toCoords` relate `(Float^[3])^[n]` over `Buffer Float` and
   `V^[n]` over `Buffer Float3`, two different storages, so their generic type
   `[HasDefaultFlatRepr V Rs]` no longer holds, and a zero-copy retag needs `Buffer.unsafeToByteArray`
   with `Buffer.ofByteArray` (the `unsafe` views of the README), not a plain function. That is a
   design change of `VecOf`, to be decided by the project, not by the port. The `ByteRepr` delegation
   must also be checked in the generated C (rule 11.3: no pair allocated per read).

(C) **`FastMultipoleMethod/Impl/Real.lean:11, 31-38` (R9, C1, C7).** `HasDefaultFlatRepr
(EuclideanSpace ℝ (Fin 3)) (Vector ℝ)`, `HasFlatRepr (EuclideanSpace ℝ (Fin 3)) (Vector ℝ) 3`,
`inferInstanceAs (HasFlatRepr (ℝ × ℝ × ℝ) (Vector ℝ) (1 + (1 + 1)))` and
`HasFlatRepr.ofEquiv (Vector ℝ) …`: `Vector ℝ` → `Array ℝ` (four places and the docstring at 11,
`Vector ℂ` → `Array ℂ`). `HasFlatRepr.ofEquiv` and the product instance exist over `ArrayType`
(`Interfaces/HasFlatRepr/Equiv.lean`, `Prod.lean`); expected to go through unchanged.

(D) **`FastMultipoleMethod/Spec/Flat/Interact.lean:374`** `let _ : HasDefaultFlatRepr C (Vector C) :=
{}`: `Vector C` → `Array C` (R9, C7); `Array C` is an `ArrayType` for every `C`, so the local
instance is valid as before.

(E) **`FloatArray` in benchmark and test code: no break.** `FMMImplTests/Bench.lean` (6: `loopF`,
`FloatArray.mk` baselines of a pair loop) and `FMMImplTests/Laplace3DTime.lean:285-286` (3: an output
accumulator) use core's `FloatArray` as a plain array; NumLean removed only its own storage on it
(R3), not the core type. `FMMImplTests/ImplementationChecks.lean:60` mentions `Float64Vector (n * 3)`
in a docstring: update the text to `Buffer Float`.

##### 2. Indirect breakage

1. **`(Cs := Vector ℂ)` named arguments (R9, C7): 153 occurrences in 14 files**, not named by the grep
   above: `Spec/Flat/DownwardRefinement.lean` (30), `Spec/Laplace2D/KernelSpec.lean` (33),
   `Spec/Laplace2D/OpsSpec.lean` (28), `Spec/Flat/Laplace2D/EvaluationRefinement.lean` (15),
   `Spec/Flat/M2LBatchRefinement.lean` (15), `Spec/Flat/TreeGeometry.lean` (8),
   `Spec/Flat/UpwardRefinement.lean` (7), `Spec/Laplace2D/FlatField.lean` (4),
   `Spec/Flat/Laplace2D/ErrorBound.lean` (3), `Spec/Flat/NearRefinement.lean` (3),
   `Spec/Laplace2D/Method.lean` (3), `Spec/Flat/Downward.lean` (1), `Spec/Flat/KernelSpec.lean` (1),
   `FMMImplTests/PublicContractChecks.lean` (2). `Vector ℂ` is no `ArrayType`: replace by
   `(Cs := Array ℂ)` (the spec storage of `ℂ`; `HasDefaultFlatRepr ℂ (Array ℂ)`, `TensorRingOps`,
   `LawfulTensorRingOps` at `Array ℂ` exist). Mechanical `sed`. One more named argument:
   `(As := Float64Vector)` in `VecOf.lean:120`, deleted with `toTensor`.
2. **`.data.data.size` on tensors (C2, R3), tests only:** `FMMImplTests/Laplace3D.lean:102, 399`,
   `FMMImplTests/Laplace3DFMM.lean:465` (twice): `x.data.data.size` reads the `FloatArray` inside
   `Float64Vector`. Replacement: `ArrayType.size x.data` (number of `Float`s, the same number). The
   `bufferAddr v.data` calls (`ptrAddrUnsafe`, `Laplace3D.lean:35-38, 79-103`) apply to a `Buffer`
   now, which is the `ByteArray` object: unchanged.
3. **Ruled out by grep:** `Tensor.mk`/anonymous constructors and `{ data := … }` (the only `.data` uses
   are the ones above and `VecOf`); direct `TensorRingOps.*`/`TensorType.*`/`copyGather`/`copySlice`
   calls (none: the kernels are reached through `Tensor` operators); `RealModelOps` (not used);
   `Float64`/`Complex64Vector`/`Float32Vector`/`ByteVector` names (none); NumLean `Native` or
   `numlean_*` C symbols (none, see §3); `h ▸` casts on storage (only `VecOf` and Nat-bound casts
   `hnW ▸ h` in `Impl/Laplace3D/Ops.lean:454-457, 550-551`, which are on indices and unaffected).
4. **Tensor API proofs that unfold NumLean definitions:** `Spec/Flat/KernelSpec.lean:174, 182`
   `simp [asMatrix, Tensor.reindex, Tensor.getElem_eq_get, Tensor.get, Tensor.offset, …]` unfolds
   `Tensor.reindex`, whose body changed (no `matching_size ▸`, C8), and `Tensor.get`/`offset` (same
   definitions). Expected to still close (the new definition is simpler), but this is the one place
   to check first. `Tensor.setElem_eq_set`, `Tensor.getElem_set_eq/ne`, `Tensor.getElem_eq_get`
   (`KernelSpec.lean:47-61`, `Spec/Laplace2D/KernelSpec.lean`) are kept (U2).
5. **`[Inhabited …]` (C3):** the `[Inhabited C] [Inhabited R] [Inhabited P]` binders and the local
   `instInhabitedComplex64` (`Impl/ComplexOf.lean:28`, `Bench.lean:4`) were partly there for
   `Tensor.ofFn`/`gather`; they are now unnecessary for storage but still serve `Array.getD default`
   (`S.nodes.getD j default`, `Inhabited Node`), so they stay.
6. **Run-time story (not verified):** performance and in-place behaviour were measured on
   `Float64Vector`/`Complex64Vector` (`PERFORMANCE.md`, e.g. line 188 "`Tensor Complex64` access as fast
   as `FloatArray`", the A/B tests `p2pAB` in `FMMImplTests/Main.lean`, `fmmbench`). After the switch
   `Tensor Float`/`Float3`/`Complex64` access is `ArrayType.uget`/`get` on a `Buffer` (inline `memcpy`
   at a computed offset); NumLean's own benchmarks show no row more than 5% slower, but the FMM was not
   measured. Needs `lake build fmmtest fmmbench` and a run of `fmmtest` (`noCopyCheck`, the in-place
   checks of `Laplace3DOps`/`Laplace3DStyles`) and `fmmbench` (P2P at 6.4 ns per pair, 2D FMM 4 s at
   10⁶ points); `PLAN.md:293` and `PERFORMANCE.md` mention `FloatArray`/"packed `Complex64` vectors"
   and need a wording update.

##### 3. Build setup and C use

`lakefile.toml`: `moreLinkArgs = ["-L../NumLean/.lake/build/lib", "-lNumLeanNative",
"-Wl,-rpath,/home/tskrivan/Documents/NumLean/.lake/build/lib"]` for `fmmtest`, `fmmbench`, `fmmcmp`. On
this branch `libNumLeanNative` is still built (target `libNumLeanNative` of the NumLean lakefile, from
`c/complex64_tensor_ops.c` and `c/scalar_arrays.c`) and installs under `.lake/build/lib` as before: no
change needed. No Lean source of the project refers to a `numlean_*`/`lean_*` symbol or to
`Complex64Vector.Native` (the native `dot`/`gemv`/`gemm` are reached through `TensorRingOps`, instance
`instTensorRingOpsBufferComplex64`), so the symbols that changed (R13, C10: `Complex64.Native` on
`ByteArray`) are invisible to the project. Removed C (R13) was never linked by name. The NumLean
`lean_lib`s with `precompileModules` that are new (`NumLean.Data.ByteRepr.Native`,
`NumLean.Data.Scalars.FastLiterals`) need nothing in the project's lakefile; the `@[extern c inline]`
accessors are compiled into the project's own C. NumLean must be rebuilt from this branch (the project
reads `../NumLean` from the working tree).

##### 4. `NUMLEAN_GAPS.md` (not edited): items the switch affects

| Item | Status in the file | Effect of the switch |
|---|---|---|
| P3 native Complex64 dot/GEMV/GEMM ("FIXED upstream in `ad1570b`") | refers to `Complex64Vector`, `Impl/TensorAlgebra.lean` | the kernels are now `NumLean.Complex64.Native.dot/gemv/gemm` on `ByteArray` (C10), reached through `instTensorRingOpsBufferComplex64` (`Data/Scalars/Complex64/TensorAlgebra.lean`) over `Buffer Complex64`; the FMM calls them only through `TensorRingOps`/`matMul`, so it is unchanged; wording of the row ("not native kernels", "Impl/TensorAlgebra.lean") is out of date, the fix stays |
| A1 `HasDefaultFlatRepr ℂ (Vector ℂ)` ("FIXED upstream") | `Vector ℂ` | now `HasDefaultFlatRepr ℂ (Array ℂ)` (`Data/Scalars/Real/ComplexModel.lean`, C7); the 153 `(Cs := Vector ℂ)` of §2.1 follow |
| A2 no `Inhabited Complex64` | open, local instance | unchanged: NumLean has still no `Inhabited Complex64` (only `RawComplex64` derives it); the need shrinks because `Tensor.ofFn`/`gather`/`View.extract` no longer take `[Inhabited]` (C3), but `Array.getD default` still needs it |
| A3 two-component flat representation of `Complex64` over `FloatVector` | commented out, "no `re`/`im` by `getComp`" | the layout is now explicit and proved: `ByteRepr Complex64 16` (interleaved `re`, `im`, 8-byte aligned, C-layout) and `Buffer Complex64`; there is still no `HasFlatRepr Complex64 (Buffer Float) 2` (a different storage), so `getComp` still gives the element, not `re`/`im`; the FMM does not need it (kernels read `re`/`im` of elements) |
| A6 vector type per scalar and dimension (`Float3`, `VecOf`) | open, local | `VecOf` is still not in NumLean. The storage half is now expressible natively: `ByteRepr Float3 24` (the product layout `Float × Float × Float`) gives `Buffer Float3`, 24 bytes per point; route A/B of §1(B). The class `VecOf` (component access, `+`, `−`, dot, norms) and the `ofCoords`/`toCoords` zero-copy link remain the project's |
| P1, P2 | FIXED upstream | unaffected (`ROps` comparisons, product indexing) |
| A4, A5, D2–D5, D8–D11 | design/API items | unaffected |
| D1 `NDArray`/`withTensor` | implement | `NDArray` now carries `data : Ks` and `size_data` (C8); the FMM does not use it |
| D6 native complex `TensorRingOps` | implement | done as P3 |
| D7 sorting/bucketing | implement (the FMM partitions by hand) | `Tensor.Bucketed` exists (`Data/Tensor/Bucket.lean`, U6, no `[Inhabited]` now); the FMM's `Impl/Flat/Tree.lean` `partition`/`gatherKey` on `ByteArray` keys are its own |

##### 5. Summary

- **Files that break: 37 of 114** by this reading. The union of the greps (the 25 files of the
  task, the 21 files with a `ℕ → Type` binder, the 14 files with `(Cs := Vector ℂ)`, the 3 test files
  with `.data.data.size`) is 39 files; `Interact.lean` (`Vector C`) is the 40th; three of them do
  not break (`Bench.lean`, `Laplace3DTime.lean` use core `FloatArray`; `ImplementationChecks.lean`
  has only a docstring). The other 74 files compile unchanged by this reading.
- **Uses:** 51 `ℕ → Type` binders and 70 `VectorType` words (mechanical, 21 files); 153
  `(Cs := Vector ℂ)` (mechanical, 14 files); `Vector ℝ`/`Vector ℂ`/`Vector C` in `Real.lean` (5) and
  `Interact.lean` (1); 6 `.data.data.size` in 3 test files; the `VecOf.lean` `Float3` instance (one
  hand-written instance of 12 fields to port, plus `replicateData`, `ofCoords`, `toCoords`).
- **Effort:** two `sed` scripts (binders; `Vector ℂ`/`ℝ`) over about 35 files; one hand port of
  `VecOf.lean` (the `HasFlatRepr Float3` fields, about 100 lines, routine proofs by `simp`); six test
  lines; then one full build and the runs of `fmmtest` and `fmmbench`. Rough size: half a day, of
  which the build and the performance runs are most. Route B (`ByteRepr Float3 24`) is an additional
  design decision, not needed for the port.
- **Gaps the switch closes or changes:** none is closed outright. P3 and A1 change form (native
  kernels on `ByteArray`; `Array ℂ`); A3 is answered by the explicit `ByteRepr Complex64 16` layout;
  A6 is half answered (`ByteRepr` products give a packed `Float3` buffer, `VecOf` is still local);
  A2 is unchanged; the size casts of `ofCoords`/`toCoords` disappear.

#### LeanFEM

Survey of `/home/tskrivan/Documents/LeanFEM` (package `LeanFE`), branch `master`, commit `840ee46`
(clean tree; 265 tracked `.lean` files; libraries `LeanFE`, `LeanFETests`; executables `inventory`,
`leanfetests`, `leanfebench`). Read-only (`git ls-files`, `grep`, file reads, no `lake`); nothing was
built, so the replacements follow from the catalogue (labels `R*`, `C*`, `U*` above) and are to be tried
by a build. Paths are relative to the LeanFEM root.

**Dependencies.** `lakefile.toml` requires `NumLean` and `SciLeanReborn` by path, but **no source file
imports SciLeanReborn**: the only occurrence of the name in 265 files is the sentence "the library does
not depend on SciLeanReborn" in `LeanFE/Basic.lean:6`. So none of its breakages comes through
SciLeanReborn's code; they are all direct NumLean breakages (the SciLeanReborn subsection above matters
only if LeanFEM starts to import it). `lake` still resolves `../SciLeanReborn` from the manifest, which
needs no change. The code imports `NumLean` and `NumLean.Interfaces.RealModel` (`Basic.lean:1-2`).

**Names no removed storage type.** The greps `VectorType|HasFlatRepr|HasDefaultFlatRepr|FloatArray|
Float64Vector|Float32Vector|Complex64Vector|ByteVector|Float64Array|Float32Array|ArrayType|Buffer` have no
match in any file (R1–R8 do not occur). `Vector ℝ`/`Vector ℂ` as a storage (R9): none. Direct calls of
`TensorRingOps.*`/`TensorType.*`/`TensorScatterAddOps`/`copyGather`/`copySlice`: none. `Tensor.mk`, `.data`
of a tensor, `toVector`/`ofVector`, `uget`/`uset`, `NDArray`, `View`: none. Of the `Tensor` API only
`Tensor.ofFn` (105 uses, all in `LeanFETests/`) and `Tensor.getElem_ofFn` (19) occur, and the notation
`Float^[…]` (53 hits, all in `LeanFETests/`), `x[i]` and the literal `⊞[1.0, 2, 3]`
(`LeanFETests/Main.lean:27`): all of these are unchanged (U1, U2, C3; `Tensor.ofFn` lost its
`[Inhabited X]`).

**What breaks: the `Rs` binder (C6).** 23 files bind `{Rs : ℕ → Type} [RealModelOps R Rs]` (105
occurrences; 26 files mention `RealModelOps`). The class is now `RealModelOps R (Rs : outParam Type)`, so
each signature is a type error. Replacement: `{Rs : ℕ → Type}` → `{Rs : Type}` (a `sed`; `Rs` is an
`outParam`, so call sites at `Float` and `ℝ` find `RealModelOps Float (Buffer Float)` and
`RealModelOps ℝ (Array ℝ)`; `NumLean.instRealModelOpsReal` and `NumLean.instLawfulRealModelReal` still
exist, the first now at `Array ℝ`).

| File | `Rs : ℕ → Type` binders | Note |
|---|---|---|
| `LeanFE/Assembly.lean` | 36 | the `abbrev` re-exports (lines 192-394) |
| `LeanFE/Assembly/Impl/{Assemble 1, CG 2, CSR 2, Dirichlet 2, Facet 1, Kernel 3}.lean` | 11 | `variable` lines and the structures `CGResult`, `CSR`, `ReducedSystem`, `BilinearForm`, `LinearForm` |
| `LeanFE/Basic.lean` | 1 | docstring only (line 10, the sentence about the convention); no code |
| `LeanFE/Element.lean` | 1 | line 1251, `[NumLean.RealModelOps R Rs]` |
| `LeanFE/Element/Impl/{Tabulate, Transform}.lean` | 2 | `variable` |
| `LeanFE/Examples/Poisson.lean` | 3 | `PoissonProblem`, `PoissonSolution` |
| `LeanFE/Mesh.lean` | 15 | |
| `LeanFE/Mesh/Impl/{Constructions 1, Geometry 1, Glue 1, Mesh 2}.lean` | 5 | `MeshData` |
| `LeanFE/Quadrature.lean` | 11 | |
| `LeanFE/Quadrature/Impl/{GaussJacobi 2, Rule 2}.lean` | 4 | `Rule1D`, `Rule` |
| `LeanFE/Space.lean` | 10 | |
| `LeanFE/Space/Impl/{Boundary 4, Dofs 2}.lean` | 6 | `Constraints`, `SpaceData` |

The 3 other files that mention `RealModelOps` are docstrings (`Element/Spec/Transform.lean:14`,
`Mesh/Impl/Props.lean:20`, `Quadrature/Spec/GaussJacobi.lean:12`, all about
`NumLean.instRealModelOpsReal`): no change. So 22 files need the edit (`Basic.lean` only has the
docstring sentence to update). The Spec and Theory code at `R := ℝ` (no `Rs` binder) uses the Impl
functions at `ℝ`; it needs no source change by this reading, since only the storage under `ℝ^[I]`
changed from `Vector ℝ` to `Array ℝ` and the code never names it.

**Other points.**
1. **`[Inhabited]` (C3).** 73 `letI : Inhabited R := ⟨0⟩` in 15 `Impl/` files (`Assembly/Impl/*`,
   `Element/Impl/*`, …) were there for `Tensor.ofFn`/`gather`. They keep compiling and can be deleted
   later; no break.
2. **Scientific literals (C11, C12).** `LeanFE/Basic.lean:29-31` declares
   `instance (priority := low) instOfScientificOfRatCast {R} [RatCast R] : OfScientific R` and says
   "`ROps` has no `OfScientific`". `FieldOps` now extends `OfScientific` (the instance `FieldOps.toOfScientific`
   has priority 1100, defaulting to Mathlib's), so at every `[RealModelOps R Rs]` the generic literal
   `1e-12` (`Examples/Poisson.lean:86`, `Quadrature/Impl/GaussJacobi.lean:72`) is found through `FieldOps`
   before the low-priority LeanFE instance; at `ℝ` the two agree definitionally with Mathlib's, at
   `Float` literals are the fast ones. No break is expected; the LeanFE instance becomes dead for
   `ROps` scalars and its docstring is out of date. The Spec lemmas about `jacobiEval`/`newtonLoop` that
   unfold a literal are the first thing to recheck.
3. **Build setup.** `leanfetests` and `leanfebench` use `moreLinkArgs = ["-L../NumLean/.lake/build/lib",
   "-lNumLeanNative", "-Wl,-rpath,…/NumLean/.lake/build/lib"]`: `libNumLeanNative` is still built from
   `c/` on this branch (R13 removed only Float-array C that no source of LeanFEM names). No source of
   LeanFEM refers to a `numlean_*`/`lean_*` symbol or to `Complex64.Native`. No change.
4. **Run-time story.** The tests (`LeanFETests/Impl/*`: assembly, solver, mesh, quadrature) run at
   `Float`, now on `Buffer Float` storage with the generic `ArrayType` loops. Their results are numeric
   checks, not bit-exact comparisons against the old storage by this reading; `leanfetests` and
   `leanfebench` (Poisson convergence) must be run once after the port.

**Summary.** 22 of 265 files break (23 bind `Rs : ℕ → Type`, one of them only in a docstring), all
through one mechanical binder change: 105 occurrences (104 in code). No proof is expected to need
rewriting by this reading; the tests need no source change. Effort: one `sed` over 22 files, one full
build, one run of `leanfetests`/`leanfebench`; about an hour. Breakage through SciLeanReborn: none (no
import). The switch simplifies nothing visible except that the 73 `letI : Inhabited R` become
removable.

#### NumLeanAD

Survey of `/home/tskrivan/Documents/NumLeanAD`, branch `master`, commit `5156f8b` (90 tracked `.lean`
files). Read-only; nothing was built. **Its working tree is not clean, and was not before this survey**:
`git status --short` lists ` M NumLeanAD/Tactic/FwdDeriv2/Normalize.lean`, ` D Tests/#FwdDeriv2RevBenchmarks.lean#`,
` D ai/notes/data_synth_retention.md` and four untracked entries; it is identical before and after the
survey (the survey changed nothing there).

**Is the code that names the storage types part of its build? No.**
1. `lakefile.lean` requires **only Mathlib** (`require mathlib from git … @ "v4.34.1"`); `lake-manifest.json`
   lists mathlib, its dependencies and the package `NumLeanAD` itself, and no `NumLean`.
2. Its two libraries are `NumLeanAD` (`roots := #[`NumLeanAD]`, `globs := #[Glob.one `NumLeanAD]`) and
   `NumLeanADTests` (same with `NumLeanADTests`); both are `default_target`s. `Glob.one` takes only the
   root module. `NumLeanAD.lean` is `module` / `public import Mathlib` and nothing else;
   `NumLeanADTests.lean` imports `NumLeanAD` and states `x + 0 = x`. So `lake build` compiles two modules
   that import only Mathlib. `Main.lean` imports only Mathlib; `Tests.lean` imports `NumLeanAD`.
3. No module imports `HasVecFwdDeriv` or `HasVecRevDeriv` (`git ls-files '*.lean' | xargs grep` finds
   only the two files themselves), and no root imports `NumLeanAD.AD.*`. 88 of the 90 files are not
   reachable from any root; they import `NumLean.Mathlib.Calculus.TDeriv`,
   `NumLean.Mathlib.FiberedAddTorsor.Topology`, `NumLean.Data.Tensor` (the two `HasVec*` files) and
   would need NumLean on the module path, which the manifest does not provide.
4. History: commit `c73e155` (2026-10-04) added `NumLean` as a path dependency for "Phase 6"; commit
   `631f3e4` (2026-10-06, "Fresh start: fast data_synth plan") removed it and shrank the roots to the
   two files above; `5156f8b` archived the previous plan. `.lake/packages/NumLean` is a stale clone of
   NumLean at `89d65bf` (2026-07-07, it has `NumLean/Interfaces/VectorType`), git-ignored (`/.lake`) and
   not in the manifest; `.lake/build/lib/lean/NumLeanAD/AD/` holds `.olean`s of `HasFwdDeriv`,
   `HasRevDeriv`, `HasVecRevDeriv`, … from the period in which NumLean was required, and none of
   `HasVecFwdDeriv`.
5. The current plan (`ai/notes/data_synth_fast_plan.md`, created 2026-10-06) lists "NumLean's `tderiv` /
   torsor calculus" under "Not goals", and its phase-0 step (agentcall worktrees
   `.agentcall/data-synth-fast-plan-*`, branches not merged into `master`) deletes `NumLeanAD/AD/`
   including `HasVecFwdDeriv`/`HasVecRevDeriv`, `NumLeanAD/Tactic/` and `Tests/`.

So **the storage switch does not break the NumLeanAD build** (the files are outside it) and breaks
nothing that is built; the two files are dormant and, on the plan's own branches, scheduled for removal.
Nothing else in the project names a removed or changed storage API (`VectorType`, `HasFlatRepr`,
`HasDefaultFlatRepr`, `TensorRingOps`, `TensorType`, `FloatArray`, `RealModelOps`, `^[` appear in no
other file); `HasFwdDeriv.lean`, `HasRevDeriv.lean`, `FiberedAddTorsor/Pi.lean` import only
`NumLean.Mathlib.*` modules, which the switch did not touch.

**If the two files are revived** (the replacement per use; `Ks` is auto-bound there, the lakefile does
not set `autoImplicit := false`):

| File:lines | Use | Breaks (label) | Replacement |
|---|---|---|---|
| `NumLeanAD/AD/HasVecFwdDeriv.lean:15-17` | `[VectorType Ks K] [IndexType I nI] [HasFlatRepr TX Ks nTX] [HasDefaultFlatRepr TX Ks] [HasFlatRepr TY Ks nTY] [HasDefaultFlatRepr TY Ks]` | R1, C1: `VectorType` is gone and `Ks` was `Nat → Type` | `[ArrayType Ks K]`; the `HasFlatRepr`/`HasDefaultFlatRepr` binders keep their form, with `Ks : Type` unsized (auto-bound as such); `[Inhabited TY]` (line 20) is no longer needed for `TY^[I]`/`⊞ (i : I) => …` (C3) and can stay or go |
| same, 3, 27 | `import NumLean.Data.Tensor`; `TX^[I]`, `⊞ (i : I) => f' xdx.2[i]` (27) | none | unchanged (U1, U2): `Tensor`, the notation and `x[i]` keep their meaning |
| `NumLeanAD/AD/HasVecRevDeriv.lean:15-18` | `[VectorType Ks K] … [HasFlatRepr TX Ks nTX] [HasDefaultFlatRepr TX Ks] [Inhabited TX] … [RCLike K] [TensorRingOps Ks K]` | R1, C1, C5: `TensorRingOps Ks K` now takes `[ArrayType Ks K] [HasDefaultFlatRepr K Ks]` | `[ArrayType Ks K] [HasDefaultFlatRepr K Ks]` before `[TensorRingOps Ks K]` (the scalar storage default must be a binder now); `[Inhabited TX]` (C3) removable |
| same, 4, 28 | `import NumLean.Data.Tensor`; `dx + ⊞ (i : I) => _root_.adjoint K f' dy[i]` (28) | none expected | the `+` on `TX^[I]` is the tensor `Add` through `TensorRingOps Ks K` (`Data/Tensor/Algebra/Ops.lean`, U3) |

**Summary.** Files in the build that break: 0. Files that name the storage types: 2 (`HasVecFwdDeriv`,
`HasVecRevDeriv`), 8 binder lines in all; dormant (outside both libraries, not importable without a
NumLean dependency the manifest lacks, and slated for deletion on the plan's branches). Effort if
revived: 6 binder lines (`VectorType` → `ArrayType`, add `HasDefaultFlatRepr K Ks`), plus adding
`require NumLean from "../NumLean"` and the module globs, which is a project decision. No simplification
from the switch.


### Upstream candidates

Four items for Lean core, each with the NumLean code that stands in for it and what NumLean could
drop. None is needed for the library to work today.

**1. The `Float.Model` pack/unpack lemmas.**
- *Rationale.* In v4.34.1 `Float` is logically `Float.Model`, a `UInt64` whose NaN patterns are the
  canonical NaN, and `Float.toBits`/`Float.ofBits` are real definitions, so `Float.ofBits
  (Float.toBits x) = x` holds in the logic. Core states no such lemma, so nobody can reason about
  a round trip through the bits (a codec, a hash, a serialiser) without reproving the pack/unpack
  step. The proof needs `Init` only.
- *Stand-in today.* `NumLean/Data/Scalars/Float64/Bits.lean`: `Float.Model.UnpackedFloat.pack_unpack`
  (generic in the `Format`, with its helpers `Sign.toBitVec_ofBitVec`, `packComponents_unpack`,
  `toNat_one_append`), `Float.Model.ofBits_toBits`, `Float.ofBits_toBits`, `Float.toBits_injective`.
  `NumLean/Data/Scalars/Float32/Bits.lean`: `Float32.Model.ofBits_toBits`, `Float32.ofBits_toBits`
  (reusing `pack_unpack`), `Float32.toBits_injective`. Both files import only `Init` and are in core
  style, so they could be moved over as they are.
- *What NumLean could drop.* The two `Bits.lean` files (the `ByteRepr Float`/`Float32` instances
  would import the core lemmas). The `Float.Model` unfolding stays in core.

**2. An attribute that makes a user structure extern-represented.**
- *Rationale.* `attribute [extern …] S.mk / S.data` is accepted but ignored by code generation:
  `s.data` compiles to a raw projection, and `⟨#[…]⟩` and `Inhabited` compile to a static `Array`
  literal. Only `ByteArray` and `FloatArray` are special-cased (`LCNF.builtinRuntimeTypes`,
  `ToMono`). A way to declare "this structure has the run-time representation of that
  builtin" (or to register a builtin runtime type from a user package) would let a typed buffer or
  tensor type have its own representation without a cast.
- *Stand-in today.* `Buffer K` in `NumLean/Data/Buffer/Basic.lean` is a quotient over `ByteArray`
  and is reinterpreted at run time by `Buffer.unsafeToByteArray` (an `unsafeCast`), with the
  `implemented_by` bodies in `Buffer/InPlace.lean`, `Data/ArrayType/Impl/*` and
  `Data/Tensor/HasFlatRepr.lean`/`View.lean`. The `unsafe` declarations are listed in the Audit
  paragraph of 'Settled in Phase 3'.
- *What NumLean could drop or simplify.* `unsafeToByteArray` and the views that exist only to reach
  the bytes (`tensorOfData`, `ofBytesUnchecked`, `elemCount`) would become ordinary projections with
  a logical model, and the `lcProof` size claims behind them could shrink.

**3. Aligned scalar-array allocation.**
- *Rationale.* A `sarray` has its data at offset 24 of an 8-byte-aligned object, so the data is 8-byte
  aligned and never more, for `ByteArray` and `FloatArray` alike. Design rule 7 therefore makes
  every wide kernel peel or use unaligned loads. An allocation primitive for 16/32/64-byte
  alignment (a `ByteArray.mkEmpty` variant with an alignment argument, kept by `push`/`extract`)
  would let SIMD kernels assume alignment.
- *Stand-in today.* The alignment policy of `NumLean/Interfaces/README.md` (Storage section) and the
  C kernels under `c/` that use unaligned loads; `Bytes.allocUninit` in `NumLean/Data/ByteRepr/Native.lean` is the
  uninitialised allocation point, where an aligned variant would go.
- *What NumLean could drop or simplify.* The peel loops in the kernels, and the measured penalty
  of an address-derived 32-byte shift (+30% on the sum loop in the alignment probe at the top of this note).

**4. Items the note already flags.**
- *Fast `Float.ofScientific`/`Nat.toFloat`* (Phase 1, 'Core pitfall'). Both are implemented in Lean
  through `Float.Model`, about 100 ns per call, and a literal that specialisation substitutes into
  a loop is recomputed at every element (1.1 s instead of 21 ms for an axpy with the literal
  `0.5`). Core should use its exact fast path (the C `double` conversion where it is exact).
  Stand-in: `NumLean/Data/Scalars/FastLiterals.lean` (`floatOfScientificFast`, `floatOfNatFast`,
  `float32OfScientificFast`, `float32OfNatFast` and the high-priority `instOfScientificFloatFast`,
  `instOfNatFloatFast` and their `Float32` versions; bit-identical, `Tests/FastLiterals.lean`).
  NumLean could drop the file and the `FieldOps` `OfScientific` parent workaround.
- *Byte-sized `ByteArray` bound.* Optional. `ByteArray` stores its size in bytes, so the checked
  `Nat`-index read `Buffer.getD` needs `mov size; shr $3; cmp` instead of the single `cmp size, i`
  of `lean_float_array_get`; this is the accepted rule-9 exception (about 1.07 on one
  `forAllBenchmark` row). It could only be removed by a core change such as an element-size-aware
  scalar array, so it is a candidate only if the owner wants the exception gone.

### Status of Phase 3

| Phase 3 item | Recorded in |
|---|---|
| README storage section (rules 1–7 and 10, the quotient, `uget`, inline externs, alignment policy) | `NumLean/Interfaces/README.md`, `## Storage`; summary under 'Settled in Phase 3' (README) |
| Audit: no postulates, no unfinished proofs, every `unsafe` view documented | `Tests/Audit.lean` (build-time check, imported by `Tests.lean`); the tests use no native-code decision tactic (`#guard`s); docstrings with the trust assumption on every `unsafe` declaration; the Audit paragraph of 'Settled in Phase 3' |
| Downstream findings: SciLeanReborn, LeanFMM, LeanFEM, NumLeanAD | `### Downstream findings`: the catalogue of breaking changes, then `#### SciLeanReborn`, `#### LeanFMM (FastMultipoleMethod)`, `#### LeanFEM`, `#### NumLeanAD` |
| Upstream candidates | `### Upstream candidates` above |

**Open for a later plan (owner decision).** A `USize`-indexed `ofFnBlocks`/`ofUFn` in `ArrayType`,
noted in Phase 2. It is an API change. It would remove the accepted per-element `Fin`↔`USize`
conversion in `copyGatherImpl`, `layoutGatherImpl` and `readBlockImpl`, the known deviation from rule
11, point 1.
