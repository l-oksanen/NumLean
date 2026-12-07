/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init

/-!
# Native byte access for scalars

Typed, unaligned element access to a `ByteArray` for `UInt16/32/64`, `Float32` and `Float`, as
`@[extern c inline]` memcpys at a computed offset (no function call, no boxing). `UInt8` needs
nothing: core's `ByteArray.get/set/uget/uset` are the fast path.

For each `T` there are four functions: `readT`/`writeT` at a `Nat` byte offset, and
`ureadT`/`uwriteT` at a `USize` byte offset (no boxing, no `Nat` arithmetic). The logical bodies
are the little-endian codec `readLE`/`writeLE`; the `U` variants are defined through the `Nat`
ones at `off.toNat`, so `ByteRepr.uread_eq`/`uwrite_eq` hold by `rfl`.

* Little endian is the native byte order on every supported platform, so the memcpy and the
  logical codec agree.
* `Float`/`Float32` go through `toBits`/`ofBits` in the logic and are a memcpy of the value at run
  time. A read agrees: the memcpy is core's run-time `ofBits`. A write agrees except on a `NaN`:
  `toBits` (also core's run-time `lean_float_to_bits`) gives the one canonical `NaN` for every
  `NaN`, while the memcpy keeps its sign and payload. See "The bytes of a `NaN`" below.
* The offsets are small scalars at runtime because `off + k ≤ bs.size` (as for core's
  `lean_byte_array_fset`), so `lean_unbox` is correct. Writes copy a shared array
  (`lean_sarray_ensure_exclusive`) and mutate an exclusive one in place.

The allocation helpers `zeros`, `shrink`, `pushZeros`, `reserve` and the range copy `copyRange`
(one `memcpy` between two arrays) are inline C in the same style. `copyRangeBlocks` forms the byte offsets
and the length, which are products with the element size, on unboxed scalars inside the C, so a row-wise
copy (the `set` of a tensor of tensors) has no `lean_nat_mul` per element.

This module imports only `Init` so that it can be precompiled (`lakefile.lean`; a precompiled
module may not import a module of the `NumLean` library) and the inline externs are available to
the interpreter through their `___boxed` wrappers.
-/

@[expose] public section

namespace NumLean.Bytes

/-- Little-endian number made of the `k` bytes of `bs` at `off`: `∑ i < k, bs[off+i] * 256^i`. -/
def readLE (bs : ByteArray) (off : Nat) : (k : Nat) → off + k ≤ bs.size → Nat
  | 0, _ => 0
  | k + 1, h => (bs[off]'(by omega)).toNat + 256 * readLE bs (off + 1) k (by omega)

/-- Store `v` in the `k` bytes of `bs` at `off`, little-endian: byte `off + i` becomes
`(v / 256^i % 256).toUInt8`. -/
def writeLE : (bs : ByteArray) → (off k v : Nat) → off + k ≤ bs.size → ByteArray
  | bs, _, 0, _, _ => bs
  | bs, off, k + 1, v, h =>
    writeLE (bs.set! off (v % 256).toUInt8) (off + 1) k (v / 256)
      (by rw [ByteArray.size_set!]; omega)

theorem size_writeLE : ∀ (bs : ByteArray) (off k v : Nat) (h : off + k ≤ bs.size),
    (writeLE bs off k v h).size = bs.size
  | bs, _, 0, _, _ => rfl
  | bs, off, k + 1, v, h => by
    rw [writeLE, size_writeLE _ _ _ _ _, ByteArray.size_set!]

/-! ### Zeroed allocation -/

/-- `k` zero bytes. At run time one allocation and a `memset` (core has no zeroed `ByteArray`
allocation); the logical body is a `push` loop. -/
@[extern c inline "({ if (!lean_is_scalar(#1)) lean_internal_panic_out_of_memory(); size_t k_ = lean_unbox(#1); lean_object* r_ = lean_alloc_sarray(1, k_, k_); __builtin_memset(lean_sarray_cptr(r_), 0, k_); r_; })"]
def zeros : (k : @& Nat) → ByteArray
  | 0 => .empty
  | k + 1 => (zeros k).push 0

/-- The first `m` bytes of `bs`. At run time the size is set in place when `bs` is exclusive, the
prefix is copied otherwise, and `bs` is returned unchanged when `m = bs.size`. -/
@[extern c inline "({ lean_object* b_ = (#1); size_t m_ = lean_unbox(#2); if (m_ < lean_sarray_size(b_)) { if (lean_is_exclusive(b_)) { lean_sarray_set_size(b_, m_); } else { lean_object* r_ = lean_alloc_sarray(1, m_, m_); __builtin_memcpy(lean_sarray_cptr(r_), lean_sarray_cptr(b_), m_); lean_dec_ref(b_); b_ = r_; } } b_; })"]
def shrink (bs : ByteArray) (m : @& Nat) (_h : m ≤ bs.size) : ByteArray :=
  bs.extract 0 m

/-- `bs` followed by `k` zero bytes. At run time the bytes are added in place when `bs` is exclusive
and has the capacity; otherwise the bytes are copied into an array of capacity `2 * bs.size + k`,
so repeated calls are amortised `O(k)`. -/
@[extern c inline "({ if (!lean_is_scalar(#2)) lean_internal_panic_out_of_memory(); lean_object* b_ = (#1); size_t k_ = lean_unbox(#2); size_t s_ = lean_sarray_size(b_); if (!lean_is_exclusive(b_) || lean_sarray_capacity(b_) - s_ < k_) { lean_object* r_ = lean_alloc_sarray(1, s_, 2 * s_ + k_); __builtin_memcpy(lean_sarray_cptr(r_), lean_sarray_cptr(b_), s_); lean_dec_ref(b_); b_ = r_; } __builtin_memset(lean_sarray_cptr(b_) + s_, 0, k_); lean_sarray_set_size(b_, s_ + k_); b_; })"]
def pushZeros (bs : ByteArray) (k : @& Nat) : ByteArray :=
  bs ++ zeros k

/-- `bs` with room for at least `k` bytes; the bytes are unchanged. At run time `bs` itself when it
is exclusive and its capacity is at least `k`; otherwise the bytes are copied into an array of
capacity `max k bs.size` (core has `emptyWithCapacity` but no `reserve` of an existing array). -/
@[extern c inline "({ if (!lean_is_scalar(#2)) lean_internal_panic_out_of_memory(); lean_object* b_ = (#1); size_t k_ = lean_unbox(#2); size_t s_ = lean_sarray_size(b_); if (!lean_is_exclusive(b_) || lean_sarray_capacity(b_) < k_) { lean_object* r_ = lean_alloc_sarray(1, s_, k_ > s_ ? k_ : s_); __builtin_memcpy(lean_sarray_cptr(r_), lean_sarray_cptr(b_), s_); lean_dec_ref(b_); b_ = r_; } b_; })"]
def reserve (bs : ByteArray) (k : @& Nat) : ByteArray := bs

theorem reserve_eq (bs : ByteArray) (k : Nat) : reserve bs k = bs := rfl

/-- `dst` with the `len` bytes at `dstOff` replaced by the `len` bytes of `src` at `srcOff`; the size
is unchanged. At run time one `memcpy`, in place when `dst` is exclusive (a shared `dst` is copied
first, so `src` and the written array never overlap). The offsets are small scalars because of the
bounds hypotheses. The logical body is core's `ByteArray.copySlice`, which agrees under the
hypotheses (`size_copyRange`, `getElem?_copyRange_add`, `getElem?_copyRange_of_disjoint`). -/
@[extern c inline "({ lean_object* b_ = (#3); b_ = lean_sarray_ensure_exclusive(b_); __builtin_memcpy(lean_sarray_cptr(b_) + lean_unbox(#4), lean_sarray_cptr(#1) + lean_unbox(#2), lean_unbox(#5)); b_; })"]
def copyRange (src : @& ByteArray) (srcOff : @& Nat) (dst : ByteArray) (dstOff len : @& Nat)
    (_hsrc : srcOff + len ≤ src.size) (_hdst : dstOff + len ≤ dst.size) : ByteArray :=
  src.copySlice srcOff dst dstOff len

/-- `copyRange` of whole blocks: the `len` blocks of `n` bytes at block `dstOff` of `dst` are replaced
by the `len` blocks at block `srcOff` of `src`. The same `memcpy`; the three products with `n` are
formed on unboxed scalars in the C (the bounds make the offsets small scalars), not as `Nat`
multiplications, each with an overflow check, in the generated code of every caller. -/
@[extern c inline "({ lean_object* b_ = (#4); b_ = lean_sarray_ensure_exclusive(b_); size_t n_ = lean_unbox(#1); __builtin_memcpy(lean_sarray_cptr(b_) + lean_unbox(#5) * n_, lean_sarray_cptr(#2) + lean_unbox(#3) * n_, lean_unbox(#6) * n_); b_; })"]
def copyRangeBlocks (n : @& Nat) (src : @& ByteArray) (srcOff : @& Nat) (dst : ByteArray)
    (dstOff len : @& Nat) (_hsrc : srcOff * n + len * n ≤ src.size)
    (_hdst : dstOff * n + len * n ≤ dst.size) : ByteArray :=
  copyRange src (srcOff * n) dst (dstOff * n) (len * n) _hsrc _hdst

/-! ### Uninitialised allocation

These have no logical model (their bytes are indeterminate), so they are `unsafe` and used only in
`implemented_by` bodies of `Buffer`, where a quotient hides the bytes that are never read. -/

/-- `k` bytes, not initialised: one allocation, no `memset`.
Sound because the bytes are only reachable through the `Buffer` quotient, which hides them until
the `Uninitialized` buffer is filled; every consumer writes all `k` bytes before a read. -/
@[extern c inline "({ if (!lean_is_scalar(#1)) lean_internal_panic_out_of_memory(); size_t k_ = lean_unbox(#1); lean_alloc_sarray(1, k_, k_); })"]
unsafe opaque allocUninit (k : @& Nat) : ByteArray

/-- `bs` itself when it is exclusive, otherwise a new uninitialised array of the same size (the
contents are not copied: the caller overwrites them).
Sound under the same condition as `allocUninit`: the caller writes every byte before a read. -/
@[extern c inline "({ lean_object* b_ = (#1); if (!lean_is_exclusive(b_)) { size_t s_ = lean_sarray_size(b_); lean_dec_ref(b_); b_ = lean_alloc_sarray(1, s_, s_); } b_; })"]
unsafe opaque unshareUninit (bs : ByteArray) : ByteArray

/-! ### Element indices

Run-time helpers for the `unsafe` implementations of `Buffer.getD`/`get!` at a `Nat` index, with
the cost of core's `lean_float_array_get`. They have no logical model, so they are `unsafe`. -/

/-- `i` as a `USize` by `lean_unbox`, without the big-number test of `USize.ofNat`. Correct when
`i` is a scalar, e.g. an element index of a byte array (`i < bs.size < 2^63` at run time).
Sound only when `i` is a scalar, which the callers guarantee by a preceding bounds test
(`ltSizeDiv`) or by their size hypothesis. -/
@[extern c inline "lean_unbox(#1)"]
unsafe opaque unboxIndex (i : @& Nat) : USize

/-- Whether `i < bs.size / n`, i.e. `i` is an element index of `bs` for elements of `n` bytes, in
scalar arithmetic: `false` for a big number `i` or for `n = 0`. With a constant `n` the division
is a shift. (A `__builtin_expect` hint made the loops of `forAllBenchmark` slightly slower.)
Total: the big-number and `n = 0` cases return `false`, so the `unboxIndex` and read after a `true`
are in range. -/
@[extern c inline "((#3) != 0 && lean_is_scalar(#2) && lean_unbox(#2) < lean_sarray_size(#1) / (#3))"]
unsafe opaque ltSizeDiv (bs : @& ByteArray) (i : @& Nat) (n : USize) : Bool

/-! ### Machine words -/

/-- `n` as a machine word when `n < USize.size` (so `(wordOf n).toNat = n`), and `0` otherwise. The
first test is against a literal below every word size, so that at a literal `n` (an element size)
the Lean compiler folds it and `wordOf n` is the literal; the second, for a larger `n`, is that the
conversion round-trips. -/
@[inline] def wordOf (n : Nat) : USize :=
  if n < 4294967296 then n.toUSize
  else
    let w := n.toUSize
    if w.toNat = n then w else 0

/-! ### `UInt16` -/

/-- The `UInt16` in the 2 bytes of `bs` at `off`: logically the little-endian number `readLE`. Trusted: its compiled
code is one unaligned `memcpy`, the same number on a little-endian machine; `off` is a small scalar because
`off + 2 ≤ bs.size`. -/
@[extern c inline "({ uint16_t v_; __builtin_memcpy(&v_, lean_sarray_cptr(#1) + lean_unbox(#2), 2); v_; })"]
def readUInt16 (bs : @& ByteArray) (off : @& Nat) (h : off + 2 ≤ bs.size) : UInt16 :=
  UInt16.ofNat (readLE bs off 2 h)

/-- `bs` with `x` in the 2 bytes at `off`, little-endian: logically `writeLE`. Trusted: its compiled code is one
`memcpy` into the array (copied first when it is shared), the same bytes on a little-endian machine. -/
@[extern c inline "({ lean_object* b_ = (#1); size_t o_ = lean_unbox(#2); uint16_t v_ = (#3); b_ = lean_sarray_ensure_exclusive(b_); __builtin_memcpy(lean_sarray_cptr(b_) + o_, &v_, 2); b_; })"]
def writeUInt16 (bs : ByteArray) (off : @& Nat) (x : UInt16) (h : off + 2 ≤ bs.size) : ByteArray :=
  writeLE bs off 2 (x.toNat) h

/-- `readUInt16` at a `USize` byte offset: logically `readUInt16` at `off.toNat`. Trusted: its compiled code is the
same `memcpy` on the unboxed offset (see `readUInt16`). -/
@[extern c inline "({ uint16_t v_; __builtin_memcpy(&v_, lean_sarray_cptr(#1) + (#2), 2); v_; })"]
def ureadUInt16 (bs : @& ByteArray) (off : USize) (h : off.toNat + 2 ≤ bs.size) : UInt16 :=
  readUInt16 bs off.toNat h

/-- `writeUInt16` at a `USize` byte offset: logically `writeUInt16` at `off.toNat`. Trusted: its compiled code is the
same `memcpy` on the unboxed offset (see `writeUInt16`). -/
@[extern c inline "({ lean_object* b_ = (#1); size_t o_ = (#2); uint16_t v_ = (#3); b_ = lean_sarray_ensure_exclusive(b_); __builtin_memcpy(lean_sarray_cptr(b_) + o_, &v_, 2); b_; })"]
def uwriteUInt16 (bs : ByteArray) (off : USize) (x : UInt16) (h : off.toNat + 2 ≤ bs.size) :
    ByteArray :=
  writeUInt16 bs off.toNat x h

/-! ### `UInt32` -/

/-- The `UInt32` in the 4 bytes of `bs` at `off`: logically the little-endian number `readLE`. Trusted: its compiled
code is one unaligned `memcpy`, the same number on a little-endian machine; `off` is a small scalar because
`off + 4 ≤ bs.size`. -/
@[extern c inline "({ uint32_t v_; __builtin_memcpy(&v_, lean_sarray_cptr(#1) + lean_unbox(#2), 4); v_; })"]
def readUInt32 (bs : @& ByteArray) (off : @& Nat) (h : off + 4 ≤ bs.size) : UInt32 :=
  UInt32.ofNat (readLE bs off 4 h)

/-- `bs` with `x` in the 4 bytes at `off`, little-endian: logically `writeLE`. Trusted: its compiled code is one
`memcpy` into the array (copied first when it is shared), the same bytes on a little-endian machine. -/
@[extern c inline "({ lean_object* b_ = (#1); size_t o_ = lean_unbox(#2); uint32_t v_ = (#3); b_ = lean_sarray_ensure_exclusive(b_); __builtin_memcpy(lean_sarray_cptr(b_) + o_, &v_, 4); b_; })"]
def writeUInt32 (bs : ByteArray) (off : @& Nat) (x : UInt32) (h : off + 4 ≤ bs.size) : ByteArray :=
  writeLE bs off 4 (x.toNat) h

/-- `readUInt32` at a `USize` byte offset: logically `readUInt32` at `off.toNat`. Trusted: its compiled code is the
same `memcpy` on the unboxed offset (see `readUInt32`). -/
@[extern c inline "({ uint32_t v_; __builtin_memcpy(&v_, lean_sarray_cptr(#1) + (#2), 4); v_; })"]
def ureadUInt32 (bs : @& ByteArray) (off : USize) (h : off.toNat + 4 ≤ bs.size) : UInt32 :=
  readUInt32 bs off.toNat h

/-- `writeUInt32` at a `USize` byte offset: logically `writeUInt32` at `off.toNat`. Trusted: its compiled code is the
same `memcpy` on the unboxed offset (see `writeUInt32`). -/
@[extern c inline "({ lean_object* b_ = (#1); size_t o_ = (#2); uint32_t v_ = (#3); b_ = lean_sarray_ensure_exclusive(b_); __builtin_memcpy(lean_sarray_cptr(b_) + o_, &v_, 4); b_; })"]
def uwriteUInt32 (bs : ByteArray) (off : USize) (x : UInt32) (h : off.toNat + 4 ≤ bs.size) :
    ByteArray :=
  writeUInt32 bs off.toNat x h

/-! ### `UInt64` -/

/-- The `UInt64` in the 8 bytes of `bs` at `off`: logically the little-endian number `readLE`. Trusted: its compiled
code is one unaligned `memcpy`, the same number on a little-endian machine; `off` is a small scalar because
`off + 8 ≤ bs.size`. -/
@[extern c inline "({ uint64_t v_; __builtin_memcpy(&v_, lean_sarray_cptr(#1) + lean_unbox(#2), 8); v_; })"]
def readUInt64 (bs : @& ByteArray) (off : @& Nat) (h : off + 8 ≤ bs.size) : UInt64 :=
  UInt64.ofNat (readLE bs off 8 h)

/-- `bs` with `x` in the 8 bytes at `off`, little-endian: logically `writeLE`. Trusted: its compiled code is one
`memcpy` into the array (copied first when it is shared), the same bytes on a little-endian machine. -/
@[extern c inline "({ lean_object* b_ = (#1); size_t o_ = lean_unbox(#2); uint64_t v_ = (#3); b_ = lean_sarray_ensure_exclusive(b_); __builtin_memcpy(lean_sarray_cptr(b_) + o_, &v_, 8); b_; })"]
def writeUInt64 (bs : ByteArray) (off : @& Nat) (x : UInt64) (h : off + 8 ≤ bs.size) : ByteArray :=
  writeLE bs off 8 (x.toNat) h

/-- `readUInt64` at a `USize` byte offset: logically `readUInt64` at `off.toNat`. Trusted: its compiled code is the
same `memcpy` on the unboxed offset (see `readUInt64`). -/
@[extern c inline "({ uint64_t v_; __builtin_memcpy(&v_, lean_sarray_cptr(#1) + (#2), 8); v_; })"]
def ureadUInt64 (bs : @& ByteArray) (off : USize) (h : off.toNat + 8 ≤ bs.size) : UInt64 :=
  readUInt64 bs off.toNat h

/-- `writeUInt64` at a `USize` byte offset: logically `writeUInt64` at `off.toNat`. Trusted: its compiled code is the
same `memcpy` on the unboxed offset (see `writeUInt64`). -/
@[extern c inline "({ lean_object* b_ = (#1); size_t o_ = (#2); uint64_t v_ = (#3); b_ = lean_sarray_ensure_exclusive(b_); __builtin_memcpy(lean_sarray_cptr(b_) + o_, &v_, 8); b_; })"]
def uwriteUInt64 (bs : ByteArray) (off : USize) (x : UInt64) (h : off.toNat + 8 ≤ bs.size) :
    ByteArray :=
  writeUInt64 bs off.toNat x h

/-! ### The bytes of a `NaN`

Trusted, not closed: `writeFloat`, `uwriteFloat`, `writeFloat32` and `uwriteFloat32` store the bytes
of the value (a memcpy), and their logical bodies the bytes of `toBits`, which differ on a `NaN`
whose sign bit is set or whose payload is not the canonical one (`-(0.0 / 0.0)`, say, or a value of
`Float.ofBits`): NumLeanNativeFalse `storage/nan-bytes`, pinned in
`Tests/Storage/CompiledAgreement.lean`. The difference shows only where the bytes are read as
integers: these functions (and the `write`/`uwrite` of their `ByteRepr` instances) applied to a
`ByteArray`, then `readUInt64`, `ByteArray.get`, …. A `Buffer` hides its bytes behind its quotient
and decodes them as floats (`readFloat`, which is core's `ofBits`), and `toBits` of the decoded
value is canonical again, so the `Buffer` API agrees with its logic.

Why not exact: storing the canonical `NaN` (a test of the bits per write) costs 10–60 % in loops
bound by their writes (measured: `Tensor.set` of `Float` +15 %, of `Complex64` +30 %, `Buffer.ofFn`
+45 %, the stencils of `Benchmarks/IdxStencilBenchmark.lean` +15 %), with a branch or without. -/

/-! ### `Float32` -/

/-- The `Float32` in the 4 bytes of `bs` at `off`: logically `ofBits` of the little-endian number `readLE`. Trusted:
its compiled code is one unaligned `memcpy` of the value, which is core's run-time `ofBits` on a little-endian
machine; `off` is a small scalar because `off + 4 ≤ bs.size`. -/
@[extern c inline "({ float v_; __builtin_memcpy(&v_, lean_sarray_cptr(#1) + lean_unbox(#2), 4); v_; })"]
def readFloat32 (bs : @& ByteArray) (off : @& Nat) (h : off + 4 ≤ bs.size) : Float32 :=
  Float32.ofBits (UInt32.ofNat (readLE bs off 4 h))

/-- `bs` with `x` in the 4 bytes at `off`: logically `writeLE` of `x.toBits`. Trusted: its compiled code is one
`memcpy` of the value into the array (copied first when it is shared), on a little-endian machine. It differs
from the logic for a `NaN` whose bits are not the canonical ones ("The bytes of a `NaN`" above). -/
@[extern c inline "({ lean_object* b_ = (#1); size_t o_ = lean_unbox(#2); float v_ = (#3); b_ = lean_sarray_ensure_exclusive(b_); __builtin_memcpy(lean_sarray_cptr(b_) + o_, &v_, 4); b_; })"]
def writeFloat32 (bs : ByteArray) (off : @& Nat) (x : Float32) (h : off + 4 ≤ bs.size) : ByteArray :=
  writeLE bs off 4 (x.toBits.toNat) h

/-- `readFloat32` at a `USize` byte offset: logically `readFloat32` at `off.toNat`. Trusted: its compiled code is the
same `memcpy` on the unboxed offset (see `readFloat32`). -/
@[extern c inline "({ float v_; __builtin_memcpy(&v_, lean_sarray_cptr(#1) + (#2), 4); v_; })"]
def ureadFloat32 (bs : @& ByteArray) (off : USize) (h : off.toNat + 4 ≤ bs.size) : Float32 :=
  readFloat32 bs off.toNat h

/-- `writeFloat32` at a `USize` byte offset: logically `writeFloat32` at `off.toNat`. Trusted: its compiled code is the
same `memcpy` on the unboxed offset (see `writeFloat32`). -/
@[extern c inline "({ lean_object* b_ = (#1); size_t o_ = (#2); float v_ = (#3); b_ = lean_sarray_ensure_exclusive(b_); __builtin_memcpy(lean_sarray_cptr(b_) + o_, &v_, 4); b_; })"]
def uwriteFloat32 (bs : ByteArray) (off : USize) (x : Float32) (h : off.toNat + 4 ≤ bs.size) :
    ByteArray :=
  writeFloat32 bs off.toNat x h

/-! ### `Float` -/

/-- The `Float` in the 8 bytes of `bs` at `off`: logically `ofBits` of the little-endian number `readLE`. Trusted:
its compiled code is one unaligned `memcpy` of the value, which is core's run-time `ofBits` on a little-endian
machine; `off` is a small scalar because `off + 8 ≤ bs.size`. -/
@[extern c inline "({ double v_; __builtin_memcpy(&v_, lean_sarray_cptr(#1) + lean_unbox(#2), 8); v_; })"]
def readFloat (bs : @& ByteArray) (off : @& Nat) (h : off + 8 ≤ bs.size) : Float :=
  Float.ofBits (UInt64.ofNat (readLE bs off 8 h))

/-- `bs` with `x` in the 8 bytes at `off`: logically `writeLE` of `x.toBits`. Trusted: its compiled code is one
`memcpy` of the value into the array (copied first when it is shared), on a little-endian machine. It differs
from the logic for a `NaN` whose bits are not the canonical ones ("The bytes of a `NaN`" above). -/
@[extern c inline "({ lean_object* b_ = (#1); size_t o_ = lean_unbox(#2); double v_ = (#3); b_ = lean_sarray_ensure_exclusive(b_); __builtin_memcpy(lean_sarray_cptr(b_) + o_, &v_, 8); b_; })"]
def writeFloat (bs : ByteArray) (off : @& Nat) (x : Float) (h : off + 8 ≤ bs.size) : ByteArray :=
  writeLE bs off 8 (x.toBits.toNat) h

/-- `readFloat` at a `USize` byte offset: logically `readFloat` at `off.toNat`. Trusted: its compiled code is the
same `memcpy` on the unboxed offset (see `readFloat`). -/
@[extern c inline "({ double v_; __builtin_memcpy(&v_, lean_sarray_cptr(#1) + (#2), 8); v_; })"]
def ureadFloat (bs : @& ByteArray) (off : USize) (h : off.toNat + 8 ≤ bs.size) : Float :=
  readFloat bs off.toNat h

/-- `writeFloat` at a `USize` byte offset: logically `writeFloat` at `off.toNat`. Trusted: its compiled code is the
same `memcpy` on the unboxed offset (see `writeFloat`). -/
@[extern c inline "({ lean_object* b_ = (#1); size_t o_ = (#2); double v_ = (#3); b_ = lean_sarray_ensure_exclusive(b_); __builtin_memcpy(lean_sarray_cptr(b_) + o_, &v_, 8); b_; })"]
def uwriteFloat (bs : ByteArray) (off : USize) (x : Float) (h : off.toNat + 8 ≤ bs.size) :
    ByteArray :=
  writeFloat bs off.toNat x h

/-! ### Writes preserve the size -/

@[simp] theorem size_writeUInt16 (bs : ByteArray) (off : Nat) (x : UInt16) (h : off + 2 ≤ bs.size) :
    (writeUInt16 bs off x h).size = bs.size :=
  size_writeLE ..

@[simp] theorem size_uwriteUInt16 (bs : ByteArray) (off : USize) (x : UInt16)
    (h : off.toNat + 2 ≤ bs.size) : (uwriteUInt16 bs off x h).size = bs.size :=
  size_writeUInt16 ..

@[simp] theorem size_writeUInt32 (bs : ByteArray) (off : Nat) (x : UInt32) (h : off + 4 ≤ bs.size) :
    (writeUInt32 bs off x h).size = bs.size :=
  size_writeLE ..

@[simp] theorem size_uwriteUInt32 (bs : ByteArray) (off : USize) (x : UInt32)
    (h : off.toNat + 4 ≤ bs.size) : (uwriteUInt32 bs off x h).size = bs.size :=
  size_writeUInt32 ..

@[simp] theorem size_writeUInt64 (bs : ByteArray) (off : Nat) (x : UInt64) (h : off + 8 ≤ bs.size) :
    (writeUInt64 bs off x h).size = bs.size :=
  size_writeLE ..

@[simp] theorem size_uwriteUInt64 (bs : ByteArray) (off : USize) (x : UInt64)
    (h : off.toNat + 8 ≤ bs.size) : (uwriteUInt64 bs off x h).size = bs.size :=
  size_writeUInt64 ..

@[simp] theorem size_writeFloat32 (bs : ByteArray) (off : Nat) (x : Float32) (h : off + 4 ≤ bs.size) :
    (writeFloat32 bs off x h).size = bs.size :=
  size_writeLE ..

@[simp] theorem size_uwriteFloat32 (bs : ByteArray) (off : USize) (x : Float32)
    (h : off.toNat + 4 ≤ bs.size) : (uwriteFloat32 bs off x h).size = bs.size :=
  size_writeFloat32 ..

@[simp] theorem size_writeFloat (bs : ByteArray) (off : Nat) (x : Float) (h : off + 8 ≤ bs.size) :
    (writeFloat bs off x h).size = bs.size :=
  size_writeLE ..

@[simp] theorem size_uwriteFloat (bs : ByteArray) (off : USize) (x : Float)
    (h : off.toNat + 8 ≤ bs.size) : (uwriteFloat bs off x h).size = bs.size :=
  size_writeFloat ..

end NumLean.Bytes
