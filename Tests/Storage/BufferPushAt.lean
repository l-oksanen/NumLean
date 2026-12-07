/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.Buffer.OpsLemmas
public import NumLean.Storage.Buffer.BuildLemmas
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Storage.Buffer
public meta import NumLean.Storage.BufferLemmas
public meta import NumLean.Storage.Buffer.OpsLemmas
public meta import NumLean.Storage.Buffer.BuildLemmas
public meta import NumLean.Meta.CodegenCheck

/-!
# `Buffer.pushAt`

Values and IR of the push at a `USize` position (`NumLean/Storage/Buffer/Ops.lean`):

* `pushAt` agrees with `push`, on shared and fresh buffers, with trailing bytes, at the 3-byte element,
  and in a loop that copies a buffer by pushing.
* IR: the copy loop `copyByPush.loop` (`pushAt` of each element into a `Buffer UInt64`) passes the
  hot-path preset of `NumLean.CodegenCheck`, so it has no `Nat` operation (no `Nat.mul`, no
  `Nat.shiftRight`).
-/

@[expose] public section

namespace NumLean.Tests.BufferPushAt

open NumLean NumLean.CodegenCheck

variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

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

/-! ### A copy loop with `pushAt` -/

/-- The elements `k, k + 1, …` below `m` of `src` pushed onto `dst`, which has `k` elements. -/
def copyByPush.loop (src : Buffer UInt64) (m : USize) (hm : m.toNat ≤ src.size) (k : USize)
    (dst : Buffer UInt64) (hk : k.toNat = dst.size) : Buffer UInt64 :=
  if h : k < m then
    have hkm := USize.lt_iff_toNat_lt.mp h
    copyByPush.loop src m hm (k + 1) (dst.pushAt k hk (src.uget k (by omega)))
      (by rw [Buffer.Lemmas.size_pushAt, USize.toNat_add_one_of_lt h, hk])
  else dst
termination_by m.toNat - k.toNat
decreasing_by
  rw [USize.toNat_add_one_of_lt h]
  omega

/-- A copy of `src`, element by element with `pushAt`, up to `src.size.toUSize`. -/
@[noinline] def copyByPush (src : Buffer UInt64) : Buffer UInt64 :=
  copyByPush.loop src src.size.toUSize
    (by rw [Nat.toUSize_eq, USize.toNat_ofNat']; exact Nat.mod_le _ _) 0 (Buffer.emptyWithCapacity 0)
    (by simp [Buffer.emptyWithCapacity])

#guard (copyByPush (Buffer.ofUFn 1000 fun i _ => i.toUInt64 * 3)).toArray
  == (Buffer.ofUFn 1000 fun i _ => i.toUInt64 * 3 : Buffer UInt64).toArray
#guard (copyByPush (Buffer.ofArray #[])).size == 0
#guard (copyByPush (Buffer.ofByteArray ⟨#[1, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9]⟩)).toArray == #[1]

run_meta do
  assertHotPath ``copyByPush.loop
  assertIRHas ``copyByPush.loop ["NumLean.Bytes.pushZeros", "NumLean.Bytes.uwriteUInt64"] (family := true)

end NumLean.Tests.BufferPushAt
