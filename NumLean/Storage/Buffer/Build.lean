/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Storage.Internal.BufferReplicate

/-!
# `Buffer K`: uninitialised memory and in-place construction

A common pattern is to allocate a block of memory and then write every element once. With pure
`ByteArray`s that forces a zero fill first. Here the quotient does the work: the bytes of a buffer
that are not decoded elements are invisible, so a buffer of `Uninitialized n` elements is
determined by its size alone (`uninit_ext`), and its memory can be reused or freshly allocated
without initialisation. A buffer is built into uninitialised memory, never filled and then
overwritten.

* `toUninit` gives up the elements of a buffer and keeps its memory (free at run time);
  `uninit m` allocates `m` elements without writing them.
* `ofUFnInPlace` / `ofFnInPlace` fill an uninitialised buffer (in its memory when it is exclusive,
  otherwise in a fresh uninitialised allocation: the old bytes are never copied); `ofFn`,
  `replicateInPlace` is built on it, and so is `replicate` of few elements; `replicate` of many is one
  `memset` (a value encoded as zero bytes) or block copies (`Storage/Internal/BufferReplicate.lean`).
* `mapUIdxInPlace` / `mapIdxInPlace` replace each element of a buffer by a function of it and its
  index, writing an element of another type of the same byte size at the same bytes (in place when
  the buffer is exclusive; otherwise reading the old and writing a fresh uninitialised buffer).
  `mapInPlace` and `zipWithInPlace` are built on it; `map` and `zipWith` allocate.
* `ofFnBlocksInPlace` / `ofFnBlocks` build `m` blocks of `w` elements: element `i * w + j` is
  `g (f i) j`. A nested loop evaluates the block value `f i` once per block and the component
  extraction `g` once per element (for elements that are products or nested tensors).

The loops, their invariants and the `unsafe` implementations are in
`NumLean/Storage/Internal/BufferBuild.lean`, `NumLean/Storage/Internal/BufferBuildMap.lean` and
`NumLean/Storage/Internal/BufferBuildBlocks.lean`; the laws (`uninit_ext`, `size_ofFnInPlace`, `get_map`,
`toArray_replicate`, `toArray_ofFnBlocks`, …) are in `NumLean/Storage/Buffer/BuildLemmas.lean`. The
wrappers are `@[inline]`.
-/

@[expose] public section

namespace NumLean

open ByteRepr

namespace Buffer

open NumLean.Buffer.Lemmas
variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

/-- Gives up the elements of `xs` and keeps its memory: the same bytes, as a buffer of the same
number of uninitialised elements. Free at run time. -/
@[inline] def toUninit (xs : Buffer K) : Buffer (Uninitialized n) :=
  Quot.lift (fun bs => (ofByteArray bs : Buffer (Uninitialized n)))
    (fun _ _ h => Quot.sound ⟨h.1, fun _ _ _ => rfl⟩) xs

/-- `m` uninitialised elements. At run time one allocation of `m * n` bytes, which are not
written; logically the bytes are zeros, which no operation can tell apart. -/
@[implemented_by uninitImpl] def uninit (m : Nat) : Buffer (Uninitialized n) :=
  ofByteArray (Bytes.zeros (m * n))

@[simp] theorem Lemmas.size_uninit (m : Nat) : (uninit m : Buffer (Uninitialized n)).size = m := by
  simp [uninit, Nat.mul_div_cancel _ (Nat.pos_of_neZero n)]

/-- Fills the uninitialised buffer `xs` of `m` elements with `f 0, …, f (m - 1)` (`USize`
indices), in the memory of `xs` when it is exclusive. -/
@[inline] def ofUFnInPlace (xs : Buffer (Uninitialized n)) {m : Nat}
    (f : (i : USize) → i.toNat < m → K) (h : xs.size = m) : Buffer K :=
  ofFnInPlaceGen xs f (fun i => f (USize.ofNat i) (by
    rw [USize.toNat_ofNat']; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) i.2)) h

/-- Fills the uninitialised buffer `xs` of `m` elements with `f 0, …, f (m - 1)`, in the memory of
`xs` when it is exclusive. -/
@[inline] def ofFnInPlace (xs : Buffer (Uninitialized n)) {m : Nat} (f : Fin m → K)
    (h : xs.size = m) : Buffer K :=
  ofFnInPlaceGen xs (fun i hi => f ⟨i.toNat, hi⟩) f h

/-- `f 0, …, f (m - 1)` with `USize` indices: one uninitialised allocation, each element written
once. -/
@[inline] def ofUFn (m : Nat) (f : (i : USize) → i.toNat < m → K) : Buffer K :=
  ofUFnInPlace (uninit m) f (size_uninit m)

/-- `f 0, …, f (m - 1)`: one uninitialised allocation, each element written once. -/
@[inline] def ofFn (m : Nat) (f : Fin m → K) : Buffer K :=
  ofFnInPlace (uninit m) f (size_uninit m)

/-- `xs.size` copies of `x`, in the memory of `xs` when it is exclusive. -/
@[inline] def replicateInPlace (xs : Buffer (Uninitialized n)) (x : K) : Buffer K :=
  ofFnInPlace xs (fun _ => x) rfl

/-! ### Element-wise maps that reuse the memory -/

section MapInPlace

variable {L : Type} [ByteRepr L n]

/-- Replaces each element `x` at index `i` (a `USize`) by `f i x`, writing the `L` at the bytes of
the `K`: in place when `xs` is exclusive. -/
@[inline] def mapUIdxInPlace (xs : Buffer K) (f : (i : USize) → i.toNat < xs.size → K → L) :
    Buffer L :=
  mapIdxInPlaceGen xs f (fun i => f (USize.ofNat i) (by
      rw [USize.toNat_ofNat']; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) i.2))
    (fun _ _ _ => by congr 1; exact USize.ofNat_toNat.symm) rfl

/-- Replaces each element `x` at index `i` by `f i x`, writing the `L` at the bytes of the `K`:
in place when `xs` is exclusive. -/
@[inline] def mapIdxInPlace (xs : Buffer K) (f : Fin xs.size → K → L) : Buffer L :=
  mapIdxInPlaceGen xs (fun i hi => f ⟨i.toNat, hi⟩) f (fun _ _ _ => rfl) rfl

/-- `f` applied to every element, writing the `L` at the bytes of the `K`: in place when `xs` is
exclusive. -/
@[inline] def mapInPlace (f : K → L) (xs : Buffer K) : Buffer L :=
  mapUIdxInPlace xs fun _ _ x => f x

/-- `f xs[i] ys[i]`, written at the bytes of `xs`: in place when `xs` is exclusive. -/
@[inline] def zipWithInPlace {K' : Type} {n' : Nat} [ByteRepr K' n'] [NeZero n'] (f : K → K' → L)
    (xs : Buffer K) (ys : Buffer K') (h : ys.size = xs.size) : Buffer L :=
  mapIdxInPlaceGen xs (fun i hi x => f x (ys.uget i (by rw [h]; exact hi)))
    (fun i x => f x (ys.get i (by rw [h]; exact i.2))) (fun _ _ _ => by rw [uget_eq_get]) rfl

end MapInPlace

/-! ### Allocating maps (any element sizes) and `replicate` -/

/-- `f` applied to every element, into a fresh uninitialised buffer (for `L` of the same byte size,
`mapInPlace` reuses the memory). -/
@[inline] def map {L : Type} {nL : Nat} [ByteRepr L nL] [NeZero nL] (f : K → L) (xs : Buffer K) :
    Buffer L :=
  ofFnInPlaceGen (uninit xs.size) (fun i hi => f (xs.uget i hi)) (fun i => f (xs.get i i.2))
    (size_uninit _)

/-- `f xs[i] ys[i]` for `i < min xs.size ys.size`, into a fresh uninitialised buffer. -/
@[inline] def zipWith {K' L : Type} {n' nL : Nat} [ByteRepr K' n'] [NeZero n'] [ByteRepr L nL]
    [NeZero nL] (f : K → K' → L) (xs : Buffer K) (ys : Buffer K') : Buffer L :=
  ofFnInPlaceGen (uninit (min xs.size ys.size))
    (fun i hi => f (xs.uget i (by omega)) (ys.uget i (by omega)))
    (fun i => f (xs.get i (by omega)) (ys.get i (by omega))) (size_uninit _)

/-- `m ≥ 256` copies of `x` (`replicate`): `m * n` zero bytes, one `memset`, when `x` is encoded as zeros
(`zeroEncoded`: `0` of the floats), and otherwise a block of copies appended whole, one `memcpy` per block
(`replicateBlocks`, `Storage/Internal/BufferReplicate.lean`). A function of its own (specialised, not inlined):
the code of a caller holds the test of `replicate` and one call. -/
@[specialize] def replicateMany (m : Nat) (x : K) : Buffer K :=
  if zeroEncoded x then ofByteArray (Bytes.zeros (m * n))
  else if m < 2 * replicateBlock then replicateInPlace (uninit m) x
  else replicateBlocks m x

/-- `m` copies of `x`. Few copies (below `256`): one uninitialised allocation and one write per element. Many:
`replicateMany` (one `memset` for a value encoded as zero bytes, block copies otherwise). -/
@[inline] def replicate (m : Nat) (x : K) : Buffer K :=
  if m < 256 then replicateInPlace (uninit m) x else replicateMany m x

/-- Fills the uninitialised buffer `xs` of `m * w` elements block-wise: element `i * w + j` is
`g (f i) j`, in the memory of `xs` when it is exclusive. `f i` is evaluated once per block, `g`
once per element. -/
@[implemented_by ofFnBlocksInPlaceImpl] def ofFnBlocksInPlace (xs : Buffer (Uninitialized n))
    {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K) (_h : xs.size = m * w) :
    Buffer K :=
  ofFnBlocksInPlaceCore xs f g

/-- `m` blocks of width `w`: element `i * w + j` is `g (f i) j`, component `j` of the block value
`f i`. One uninitialised allocation, each element written once; `f i` is evaluated once per block,
`g` once per element. -/
@[inline] def ofFnBlocks (m w : Nat) {α : Type} (f : Fin m → α) (g : α → Fin w → K) : Buffer K :=
  ofFnBlocksInPlace (uninit (m * w)) f g (size_uninit _)

end Buffer

end NumLean
