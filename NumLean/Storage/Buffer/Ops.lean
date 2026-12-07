/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.Internal.BufferOps

/-!
# `Buffer K`: updates and size-changing operations

`set`, `uset` and `swap` write through `ByteRepr.write`/`ByteRepr.uwriteElem`. At run time the write is
in place when the buffer is exclusive and copies the bytes otherwise. Respect of `Buffer.Rel`
follows from `size_write`, `read_write`, the frame law and `read_congr` of the class
(`Buffer.Lemmas.rel_write` in `NumLean/Storage/Internal/BufferOps.lean`).

`push`, `pushAt`, `pop` and `append` change the size, through the native helpers
`Bytes.shrink` and `Bytes.pushZeros` (`replicate` is in `NumLean/Storage/Buffer/Build.lean`): `push` is
amortised `O(1)` and `pop` is in place on an exclusive buffer. `pushAt` is `push` given the number of
elements as a `USize`, so the byte offset is a `USize` product and the call has no `Nat` arithmetic.
`append` concatenates bytes, which relies on `read_congr_offset` (a read does not depend on the offset
of its bytes).

`copyRange` replaces `len` elements of a destination by `len` elements of a source: one `memcpy`
(`Bytes.copyRange`), in place when the destination is exclusive. It is lifted over both quotients
with the bound proofs (`liftSize`); the relation is respected because an element read depends only
on its `n` bytes (`read_congr`, `read_congr_offset`).

The bodies are in `NumLean/Storage/Internal/BufferOps.lean` (the byte helpers and `setBangImpl`),
on the type of `NumLean/Storage/Buffer.lean`. The laws are in `NumLean/Storage/Buffer/OpsLemmas.lean`.
The theorem `Buffer.Lemmas.set_ofByteArray` is here because the body of `swap` uses it.
-/

@[expose] public section

namespace NumLean

open ByteRepr

namespace Buffer

open NumLean.Buffer.Lemmas
variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

/-- Replace element `i` by `x`. -/
@[inline] def set (xs : Buffer K) (i : Nat) (x : K) (h : i < xs.size) : Buffer K :=
  liftIdx (ι := Nat × K) Prod.fst
    (fun bs p h => ofByteArray (writeElem bs p.1 p.2 (Nat.mul_add_le_of_lt_div h)))
    (fun _ _ hab p _ _ => Quot.sound (rel_write hab p.1 p.2 _ _)) xs (i, x) h

/-- Replace element `i` by `x`, or return `xs` when `i` is out of bounds. The counterpart of
`Buffer.get!` and of core's `FloatArray.set!`: no panic message, and in place when `xs` is
exclusive. -/
@[implemented_by setBangImpl] def set! (xs : Buffer K) (i : Nat) (x : K) : Buffer K :=
  if h : i < xs.size then xs.set i x h else xs

/-- Replace element `i` by `x`, with a `USize` index. -/
@[inline] def uset (xs : Buffer K) (i : USize) (x : K) (h : i.toNat < xs.size) : Buffer K :=
  liftIdx (ι := USize × K) (fun p => p.1.toNat)
    (fun bs p h => ofByteArray (uwriteElem bs p.1 p.2 (Nat.mul_add_le_of_lt_div h)))
    (fun _ _ hab p _ _ => Quot.sound (by
      simp only [uwriteElem_eq]
      exact rel_write hab p.1.toNat p.2 _ _)) xs (i, x) h

theorem Lemmas.set_ofByteArray (bs : ByteArray) (i : Nat) (x : K)
    (h : i < (ofByteArray bs : Buffer K).size) :
    (ofByteArray bs : Buffer K).set i x h =
      ofByteArray (write bs (i * n) x (Nat.mul_add_le_of_lt_div h)) :=
  rfl

/-- Exchange elements `i` and `j`: both are read, then both are written. -/
@[inline] def swap (xs : Buffer K) (i j : Nat) (hi : i < xs.size) (hj : j < xs.size) : Buffer K :=
  let a := xs.get i hi
  let b := xs.get j hj
  (xs.set i b hi).set j a (by
    have : (xs.set i b hi).size = xs.size := by
      induction xs using Buffer.Lemmas.ind with | _ bs => ?_
      simp [set_ofByteArray]
    rw [this]; exact hj)

/-- Append `x`. Amortised `O(1)`: the bytes grow in place when the buffer is exclusive. -/
@[inline] def push (xs : Buffer K) (x : K) : Buffer K :=
  Quot.lift (fun bs => ofByteArray (pushBytes bs x)) (fun a b hab => Quot.sound (by
    have hs := hab.1
    refine ⟨by rw [size_pushBytes_div, size_pushBytes_div, hs], fun i ha hb => ?_⟩
    have := size_pushBytes_div a x
    have := size_pushBytes_div b x
    by_cases hi : i < a.size / n
    · rw [read_pushBytes_lt _ _ hi, read_pushBytes_lt _ _ (hab.1 ▸ hi)]
      exact hab.2 i hi (hab.1 ▸ hi)
    · rw [read_pushBytes_eq _ _ (by omega), read_pushBytes_eq _ _ (by omega)])) xs

/-- Append `x` as element `k`, where `k` is the number of elements (`hk`): `push` with the byte offset of
the new element formed as the `USize` product `k * n`, so the call has no `Nat` division or
multiplication (a loop that pushes knows how many elements it has written). Equal to `push`
(`pushAt_eq`); amortised `O(1)`, in place when the buffer is exclusive. Trailing bytes of the
representing byte array are not cut: the new element is written over them. Safe: the branch for a
product that wraps in `USize` (no buffer at run time has that many bytes) is `push`, through the
out-of-line byte helpers `growCold` and `endCold`, which take the element size and not the instance, so that
the branch adds no `Nat` operation, instance object or boxed element to the caller. -/
@[inline] def pushAt (xs : Buffer K) (k : USize) (hk : k.toNat = xs.size) (x : K) : Buffer K :=
  liftSize (fun s => k.toNat = s) (fun bs h => pushAtBody bs k x h)
    (fun a b hab ha hb => by
      rw [pushAtBody_eq, pushAtBody_eq]
      have hab' : (ofByteArray a : Buffer K) = ofByteArray b := Quot.sound hab
      exact congrArg (fun ys : Buffer K => ys.push x) hab')
    xs hk

/-- Room for at least `m` elements, the elements unchanged. In place when the buffer is exclusive
and has the capacity, otherwise one allocation and a `memcpy`. -/
@[inline] def reserve (xs : Buffer K) (m : Nat) : Buffer K :=
  Quot.lift (fun bs => ofByteArray (Bytes.reserve bs (m * n)))
    (fun _ _ hab => Quot.sound hab) xs

/-- Remove the last element (nothing if empty). In place when the buffer is exclusive. -/
@[inline] def pop (xs : Buffer K) : Buffer K :=
  Quot.lift (fun bs => ofByteArray (popBytes n bs)) (fun a b hab => Quot.sound (by
    have hs := hab.1
    refine ⟨by rw [size_popBytes_div, size_popBytes_div, hs], fun i ha hb => ?_⟩
    have := size_popBytes_div (n := n) a
    have := size_popBytes_div (n := n) b
    rw [read_popBytes _ (by omega), read_popBytes _ (by omega)]
    exact hab.2 i (by omega) (by omega))) xs

/-- The elements of `xs` followed by the elements of `ys`. -/
@[inline] def append (xs ys : Buffer K) : Buffer K :=
  Quot.lift (fun a => Quot.lift (fun b => ofByteArray (appendBytes n a b))
    (fun b b' hb => Quot.sound (by
      have hs := hb.1
      refine ⟨by rw [size_appendBytes_div, size_appendBytes_div, hs], fun i hi hi' => ?_⟩
      have := size_appendBytes_div (n := n) a b
      have := size_appendBytes_div (n := n) a b'
      by_cases h₁ : i < a.size / n
      · rw [read_appendBytes_left _ _ h₁, read_appendBytes_left _ _ h₁]
      · rw [read_appendBytes_right _ _ (by omega) (by omega),
          read_appendBytes_right _ _ (by omega) (by omega)]
        exact hb.2 _ (by omega) (by omega))) ys)
    (fun a a' ha => by
      induction ys using Buffer.Lemmas.ind with | _ b => ?_
      exact Quot.sound (by
        have hs := ha.1
        refine ⟨by rw [size_appendBytes_div, size_appendBytes_div, hs], fun i hi hi' => ?_⟩
        have := size_appendBytes_div (n := n) a b
        have := size_appendBytes_div (n := n) a' b
        by_cases h₁ : i < a.size / n
        · rw [read_appendBytes_left _ _ h₁, read_appendBytes_left _ _ (ha.1 ▸ h₁)]
          exact ha.2 i h₁ (ha.1 ▸ h₁)
        · rw [read_appendBytes_right _ _ (by omega) (by omega),
            read_appendBytes_right _ _ (by omega) (by omega)]
          simp only [hs])) xs

/-- The elements `start ≤ i < stop` of `xs` (those below `xs.size`): one byte copy. -/
@[inline] def extract (xs : Buffer K) (start stop : Nat) : Buffer K :=
  Quot.lift (fun bs => ofByteArray (extractBytes n bs start stop)) (fun a b hab => Quot.sound (by
    have hs := hab.1
    refine ⟨by rw [size_extractBytes_div, size_extractBytes_div, hs], fun i ha hb => ?_⟩
    have := size_extractBytes_div (n := n) a start stop
    have := size_extractBytes_div (n := n) b start stop
    rw [read_extractBytes a start stop (by omega), read_extractBytes b start stop (by omega)]
    exact hab.2 (start + i) (by omega) (by omega))) xs

/-- `dst` with the `len` elements at `dstOff` replaced by the `len` elements of `src` at `srcOff`
(`get_copyRange`, `toArray_copyRange`). At run time one `memcpy` of `len * n` bytes, in place when
`dst` is exclusive; a shared `dst` is copied first. -/
@[inline] def copyRange (src : Buffer K) (srcOff : Nat) (dst : Buffer K) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (hdst : dstOff + len ≤ dst.size) : Buffer K :=
  liftSize (fun s => dstOff + len ≤ s)
    (fun d hd => liftSize (fun s => srcOff + len ≤ s)
      (fun s hs => ofByteArray (copyRangeBytes n s srcOff d dstOff len hs hd))
      (fun _ _ hs _ _ => Quot.sound (rel_copyRangeBytes_src hs ..)) src hsrc)
    (fun _ _ hd _ _ => by
      induction src using Buffer.Lemmas.ind with | _ s => ?_
      exact Quot.sound (rel_copyRangeBytes_dst s srcOff hd ..)) dst hdst

end Buffer

end NumLean
