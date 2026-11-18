module

public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.BufferOps
public import NumLean.Storage.BufferOpsLemmas
public import NumLean.Storage.BufferBuild
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Storage.Buffer
public meta import NumLean.Storage.BufferLemmas
public meta import NumLean.Storage.BufferOps
public meta import NumLean.Storage.BufferOpsLemmas
public meta import NumLean.Storage.BufferBuild
public meta import NumLean.Meta.CodegenCheck

/-!
# `Buffer.usize` and `Buffer.pushAt`

Values and IR of the `USize` number of elements and of the push at a `USize` position
(`NumLean/Storage/Buffer.lean`, `NumLean/Storage/BufferOps.lean`):

* `usize` of `UInt32` and `UInt64` buffers, of byte arrays with trailing bytes (a byte size that is
  not a multiple of the element size, built with `Buffer.ofByteArray`), and of a 3-byte element
  (`UInt8 × UInt8 × UInt8`, whose size does not divide `2 ^ 32`: the `Nat` branch `usizeCold`).
* `pushAt` agrees with `push`, on shared and fresh buffers, with trailing bytes, at the 3-byte element,
  and in a loop that copies a buffer by pushing.
* IR: the copy loop `copyByPush` (`usize` of the source, then `pushAt` of each element into a
  `Buffer UInt64`) and the read `usizeProbe` pass the hot-path preset of `NumLean.CodegenCheck`, so they
  have no `Nat` operation (no `Nat.mul`, no `Nat.shiftRight`). At the literal element size the tests on
  `n` fold away: `usizeProbe` is `ByteArray.usize` and a `USize.shiftRight`, with no call of `usizeCold`.
-/

@[expose] public section

namespace NumLean.Tests.BufferUSize

open NumLean NumLean.CodegenCheck

variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

/-! ### `usize` -/

/-- `usize` agrees with `size`. -/
def usizeOk (b : Buffer K) : Bool := b.usize.toNat == b.size

#guard (Buffer.ofArray #[(1 : UInt32), 2, 3]).usize == 3
#guard (Buffer.ofArray (#[] : Array UInt32)).usize == 0
#guard (Buffer.ofArray #[(1 : UInt64), 2, 3, 4, 5]).usize == 5
#guard (Buffer.ofArray (#[] : Array UInt64)).usize == 0
#guard ((Buffer.ofArray #[(1 : UInt64), 2]).push 3).usize == 3
#guard usizeOk (Buffer.ofUFn 1000 fun i _ => (i.toUInt32 : UInt32))
#guard usizeOk (Buffer.ofUFn 1000 fun i _ => (i.toUInt64 : UInt64))
-- trailing bytes: 11 bytes are 2 `UInt32`s or 1 `UInt64`
#guard (Buffer.ofByteArray ⟨#[1, 0, 0, 0, 2, 0, 0, 0, 9, 9, 9]⟩ : Buffer UInt32).usize == 2
#guard (Buffer.ofByteArray ⟨#[1, 0, 0, 0, 2, 0, 0, 0, 9, 9, 9]⟩ : Buffer UInt64).usize == 1
#guard (Buffer.ofByteArray ⟨#[9, 9, 9]⟩ : Buffer UInt32).usize == 0
-- a 3-byte element: the `Nat` branch
#guard ByteRepr.byteSize (UInt8 × UInt8 × UInt8) == 3
#guard (Buffer.ofArray #[((1 : UInt8), (2 : UInt8), (3 : UInt8)), (4, 5, 6)]).usize == 2
#guard (Buffer.ofByteArray ⟨#[1, 2, 3, 4, 5, 6, 7, 8]⟩ : Buffer (UInt8 × UInt8 × UInt8)).usize == 2

/-! ### `pushAt` -/

/-- `b.pushAt k _ x` with `k` the number of elements, written with a `Nat` test for the hypothesis. -/
def pushAtD (b : Buffer K) (x : K) : Buffer K :=
  let k := b.size.toUSize
  if hk : k.toNat = b.size then b.pushAt k hk x else b

/-- `pushAt` and `push` give the same elements, and `b` keeps its elements. -/
def pushAtOk [BEq K] (b : Buffer K) (x : K) : Bool :=
  let before := b.toArray
  let p := pushAtD b x
  p.toArray == (b.push x).toArray && p.toArray == before.push x && b.toArray == before &&
    p.size == b.size + 1

#guard pushAtOk (Buffer.ofArray (#[] : Array UInt64)) 7
#guard pushAtOk (Buffer.ofArray #[(1 : UInt64), 2, 3]) 7
#guard pushAtOk (Buffer.ofArray #[(1 : UInt32), 2, 3]) 7
#guard pushAtOk (Buffer.ofArray #[(1.5 : Float), -2]) 0.25
#guard pushAtOk (Buffer.ofArray #[((1 : UInt8), (2 : UInt8), (3 : UInt8))]) (4, 5, 6)
-- trailing bytes
#guard pushAtOk (Buffer.ofByteArray ⟨#[1, 0, 0, 0, 2, 0, 0, 0, 9, 9, 9]⟩ : Buffer UInt32) 7
#guard (pushAtD (Buffer.ofByteArray ⟨#[1, 0, 0, 0, 2, 0, 0, 0, 9, 9, 9]⟩ : Buffer UInt32) 7).toArray
  == #[1, 2, 7]
#guard pushAtOk (Buffer.ofByteArray ⟨#[1, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9]⟩ : Buffer UInt64) 7
#guard pushAtOk (Buffer.ofByteArray ⟨#[9, 9, 9]⟩ : Buffer UInt64) 7
#guard pushAtOk (Buffer.ofByteArray ⟨#[1, 2, 3, 4, 5, 6, 7, 8]⟩ : Buffer (UInt8 × UInt8 × UInt8))
  (9, 9, 9)
-- repeated pushes onto an exclusive buffer with trailing bytes
#guard ((pushAtD (pushAtD (Buffer.ofByteArray ⟨#[5, 0, 0, 0, 9]⟩ : Buffer UInt32) 6) 7).toArray)
  == #[5, 6, 7]

/-! ### A copy loop: `usize` and `pushAt` -/

/-- The elements `k, k + 1, …` below `m` of `src` pushed onto `dst`, which has `k` elements. -/
def copyByPush.loop (src : Buffer UInt64) (m : USize) (hm : m.toNat ≤ src.size) (k : USize)
    (dst : Buffer UInt64) (hk : k.toNat = dst.size) : Buffer UInt64 :=
  if h : k < m then
    have hkm := USize.lt_iff_toNat_lt.mp h
    copyByPush.loop src m hm (k + 1) (dst.pushAt k hk (src.uget k (by omega)))
      (by rw [Buffer.size_pushAt, USize.toNat_add_one_of_lt h, hk])
  else dst
termination_by m.toNat - k.toNat
decreasing_by
  rw [USize.toNat_add_one_of_lt h]
  omega

/-- A copy of `src`, element by element with `pushAt`, up to `src.usize`. -/
@[noinline] def copyByPush (src : Buffer UInt64) : Buffer UInt64 :=
  copyByPush.loop src src.usize (Buffer.toNat_usize_le src) 0 (Buffer.emptyWithCapacity 0)
    (by simp [Buffer.emptyWithCapacity])

/-- The number of elements of a `Buffer UInt64`, as a `USize`. -/
@[noinline] def usizeProbe (xs : Buffer UInt64) : USize := xs.usize

#guard (copyByPush (Buffer.ofUFn 1000 fun i _ => i.toUInt64 * 3)).toArray
  == (Buffer.ofUFn 1000 fun i _ => i.toUInt64 * 3 : Buffer UInt64).toArray
#guard (copyByPush (Buffer.ofArray #[])).size == 0
#guard (copyByPush (Buffer.ofByteArray ⟨#[1, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9]⟩)).toArray == #[1]
#guard usizeProbe (Buffer.ofUFn 17 fun i _ => i.toUInt64) == 17

run_meta do
  assertHotPath ``copyByPush.loop
  assertHotPath ``copyByPush
  assertHotPath ``usizeProbe
  assertIRHas ``copyByPush.loop ["NumLean.Bytes.pushZeros", "NumLean.Bytes.uwriteUInt64"] (family := true)
  assertIRHas ``usizeProbe ["ByteArray.usize", "USize.shiftRight"] (family := true)
  assertIRLacks ``usizeProbe ["usizeCold"] (family := true)
  assertIRLacks ``copyByPush ["usizeCold"] (family := true)

end NumLean.Tests.BufferUSize
