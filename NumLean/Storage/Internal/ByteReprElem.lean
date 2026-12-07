/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.ByteRepr
public import NumLean.Storage.Internal.Native

/-!
# Element access of `ByteRepr`

The access to element `i` of a byte array that `Buffer` uses: `ByteRepr.ureadElem` and
`ByteRepr.uwriteElem` at a `USize` index, `ByteRepr.readElem` and `ByteRepr.writeElem` at a `Nat`
index, with their `unsafe` implementations (`ByteRepr.ureadElemImpl`, …) and the lemmas
`ByteRepr.ureadElem_eq`, `ByteRepr.uwriteElem_eq` and `ByteRepr.size_uwriteElem`. The logical
definitions use `Nat` offsets; the implementations compute the offsets in `USize` (see the section
below for why that is sound). It serves the class `ByteRepr` in `NumLean/Storage/ByteRepr.lean`.
-/

@[expose] public section

namespace NumLean

namespace ByteRepr

/-! ### `USize` offsets at run time

The logic has no bound on `ByteArray.size`, so `USize` offset arithmetic (`off + c`, `i * n`)
cannot be proved not to wrap. At run time it cannot wrap: a byte array has fewer than
`USize.size` bytes, and every offset below is at most its size. As in core's `Array.forIn'Unsafe`,
the `USize` arithmetic therefore lives in `unsafe` implementations (`implemented_by`, with
`lcProof` for the bounds), and the logical definitions use `Nat` offsets. -/

/-- `uread` at byte offset `i * n`, computed in `USize`.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so
`nUSize` is `n` (`nUSize_eq`) and the `USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def ureadElemImpl {X : Type} {n : Nat} [ByteRepr X n] (bs : ByteArray) (i : USize)
    (_h : i.toNat * n + n ≤ bs.size) : X :=
  uread bs (i * nUSize (X := X)) lcProof

/-- Element `i`: the `n` bytes at `i * n`. -/
@[implemented_by ureadElemImpl] def ureadElem {X : Type} {n : Nat} [ByteRepr X n] (bs : ByteArray)
    (i : USize) (h : i.toNat * n + n ≤ bs.size) : X :=
  read bs (i.toNat * n) h

/-- `uwrite` at byte offset `i * n`, computed in `USize`.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so
`nUSize` is `n` (`nUSize_eq`) and the `USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def uwriteElemImpl {X : Type} {n : Nat} [ByteRepr X n] (bs : ByteArray) (i : USize)
    (x : X) (_h : i.toNat * n + n ≤ bs.size) : ByteArray :=
  uwrite bs (i * nUSize (X := X)) x lcProof

/-- Write element `i`: the `n` bytes at `i * n`. -/
@[implemented_by uwriteElemImpl] def uwriteElem {X : Type} {n : Nat} [ByteRepr X n] (bs : ByteArray)
    (i : USize) (x : X) (h : i.toNat * n + n ≤ bs.size) : ByteArray :=
  write bs (i.toNat * n) x h

theorem ureadElem_eq {X : Type} {n : Nat} [ByteRepr X n] {bs : ByteArray} {i : USize}
    {h : i.toNat * n + n ≤ bs.size} : ureadElem (X := X) bs i h = read bs (i.toNat * n) h :=
  rfl

theorem uwriteElem_eq {X : Type} {n : Nat} [ByteRepr X n] {bs : ByteArray} {i : USize} {x : X}
    {h : i.toNat * n + n ≤ bs.size} : uwriteElem bs i x h = write bs (i.toNat * n) x h :=
  rfl

/-- `ureadElem` at a `Nat` index: one conversion to `USize`, then the `USize` path. The conversion
is `lean_unbox` (`Bytes.unboxIndex`), as in core's `lean_float_array_fget`: by `_h`, `i` is below
the size of a byte array, so a scalar at run time (with `n = 0` the index does not matter).
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def readElemImpl {X : Type} {n : Nat} [ByteRepr X n] (bs : ByteArray) (i : Nat)
    (_h : i * n + n ≤ bs.size) : X :=
  ureadElem bs (NumLean.Bytes.unboxIndex i) lcProof

/-- Element `i` (a `Nat` index): the `n` bytes at `i * n`. -/
@[implemented_by readElemImpl] def readElem {X : Type} {n : Nat} [ByteRepr X n] (bs : ByteArray)
    (i : Nat) (h : i * n + n ≤ bs.size) : X :=
  read bs (i * n) h

/-- `uwriteElem` at a `Nat` index: one conversion to `USize` (`lean_unbox`, as in
`readElemImpl`), then the `USize` path.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def writeElemImpl {X : Type} {n : Nat} [ByteRepr X n] (bs : ByteArray) (i : Nat)
    (x : X) (_h : i * n + n ≤ bs.size) : ByteArray :=
  uwriteElem bs (NumLean.Bytes.unboxIndex i) x lcProof

/-- Write element `i` (a `Nat` index): the `n` bytes at `i * n`. -/
@[implemented_by writeElemImpl] def writeElem {X : Type} {n : Nat} [ByteRepr X n] (bs : ByteArray)
    (i : Nat) (x : X) (h : i * n + n ≤ bs.size) : ByteArray :=
  write bs (i * n) x h

@[simp] theorem size_uwriteElem {X : Type} {n : Nat} [ByteRepr X n] {bs : ByteArray} {i : USize}
    {x : X} {h : i.toNat * n + n ≤ bs.size} : (uwriteElem bs i x h).size = bs.size :=
  size_write

end ByteRepr

end NumLean
