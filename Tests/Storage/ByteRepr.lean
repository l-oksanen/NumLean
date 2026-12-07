/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.ByteRepr
public import NumLean.Storage.ByteReprLemmas
public import NumLean.Storage.Internal.ByteReprElem
public import NumLean.Storage.ByteRepr.Instances
public import NumLean.Storage.Internal.Native
public meta import NumLean.Storage.Internal.Native
public meta import NumLean.Storage.ByteRepr.Instances

@[expose] public section

namespace NumLean.Tests.ByteRepr

open NumLean

-- sizes and alignments of the C layout
example : ByteRepr.byteSize (Uninitialized 3) = 3 := rfl
example : ByteRepr.byteSize (Uninitialized 3 × Uninitialized 8) = 11 := rfl
example : ByteRepr.alignOf (Uninitialized 3) = 1 := rfl
example : ByteRepr.alignOf (Uninitialized 3 × Uninitialized 8) = 1 := rfl
example : ByteRepr.prodSize 8 8 1 1 = 16 := rfl
example : ByteRepr.prodSize 1 1 8 8 = 16 := rfl
example : ByteRepr.prodSize 4 4 1 1 = 8 := rfl
example : ByteRepr.prodSize 1 1 2 2 = 4 := rfl
example : ByteRepr.prodSize 2 1 1 1 = 3 := rfl
-- nested products are nested structs
example : ByteRepr.byteSize (Uninitialized 1 × Uninitialized 2 × Uninitialized 3) = 6 := rfl

-- `roundUp`
example : ByteRepr.roundUp 5 0 = 5 := rfl
example : ByteRepr.roundUp 5 4 = 8 := rfl
example : ByteRepr.roundUp 8 4 = 8 := rfl
example : ByteRepr.roundUp 0 4 = 0 := rfl

-- `NeZero` of a product
example : NeZero (ByteRepr.byteSize (Uninitialized 3 × Uninitialized 8)) := inferInstance

-- a round trip on `Uninitialized`
example : ByteRepr.read (n := 3) (ByteRepr.write (ByteArray.mk #[1, 2, 3, 4]) 1 (default : Uninitialized 3)
    (by decide)) 1 (by decide) = (default : Uninitialized 3) := rfl
example : (ByteRepr.write (ByteArray.mk #[1, 2, 3, 4]) 1 (default : Uninitialized 3) (by decide)).data
    = #[1, 2, 3, 4] := rfl
example (bs : ByteArray) (x : Uninitialized 3 × Uninitialized 8)
    (h : 0 + ByteRepr.byteSize (Uninitialized 3 × Uninitialized 8) ≤ bs.size) :
    ByteRepr.read (ByteRepr.write bs 0 x h) 0 (by rw [ByteRepr.size_write]; exact h) = x :=
  ByteRepr.read_write

-- the `USize` fast paths agree with `read`/`write`
example (bs : ByteArray) (off : USize) (h : off.toNat + 3 ≤ bs.size) :
    ByteRepr.uread (X := Uninitialized 3) bs off h = ByteRepr.read bs off.toNat h :=
  ByteRepr.uread_eq
example (bs : ByteArray) (i : USize) (h : i.toNat * 3 + 3 ≤ bs.size) :
    ByteRepr.ureadElem (X := Uninitialized 3) bs i h = ByteRepr.read bs (i.toNat * 3) h :=
  ByteRepr.ureadElem_eq

/-! ### Native scalar access (`NumLean/Storage/Internal/Native.lean`)

Write then read at an unaligned offset, compared bit for bit (`toBits` for floats), and the native
memcpy against the logical little-endian codec `readLE`/`writeLE`. -/

open NumLean.Bytes

/-- 32 zero bytes. -/
def zeros : ByteArray := ⟨Array.replicate 32 0⟩

/-- 32 bytes without structure. -/
def noise : ByteArray := ⟨(Array.range 32).map fun i => (i * 37 + 11).toUInt8⟩

/-- Write `x` at `off`, read it back, as bits. -/
def rtUInt16 (bs : ByteArray) (off : Nat) (x : UInt16) : Option UInt16 :=
  if h : off + 2 ≤ bs.size then
    some (readUInt16 (writeUInt16 bs off x h) off (by simpa using h))
  else none

/-- Same through the `USize`-offset functions at byte offset `off`. -/
def urtUInt16 (bs : ByteArray) (off : USize) (x : UInt16) : Option UInt16 :=
  if h : off.toNat + 2 ≤ bs.size then
    some (ureadUInt16 (uwriteUInt16 bs off x h) off (by simpa using h))
  else none

/-- The native read agrees with the logical codec. -/
def agreeReadUInt16 (bs : ByteArray) (off : Nat) : Bool :=
  if h : off + 2 ≤ bs.size then
    readUInt16 bs off h == UInt16.ofNat (readLE bs off 2 h)
  else false

/-- The native write agrees with the logical codec. -/
def agreeWriteUInt16 (bs : ByteArray) (off : Nat) (x : UInt16) : Bool :=
  if h : off + 2 ≤ bs.size then
    (writeUInt16 bs off x h).data == (writeLE bs off 2 (x.toNat) h).data
  else false

/-- Write `x` at `off`, read it back, as bits. -/
def rtUInt32 (bs : ByteArray) (off : Nat) (x : UInt32) : Option UInt32 :=
  if h : off + 4 ≤ bs.size then
    some (readUInt32 (writeUInt32 bs off x h) off (by simpa using h))
  else none

/-- Same through the `USize`-offset functions at byte offset `off`. -/
def urtUInt32 (bs : ByteArray) (off : USize) (x : UInt32) : Option UInt32 :=
  if h : off.toNat + 4 ≤ bs.size then
    some (ureadUInt32 (uwriteUInt32 bs off x h) off (by simpa using h))
  else none

/-- The native read agrees with the logical codec. -/
def agreeReadUInt32 (bs : ByteArray) (off : Nat) : Bool :=
  if h : off + 4 ≤ bs.size then
    readUInt32 bs off h == UInt32.ofNat (readLE bs off 4 h)
  else false

/-- The native write agrees with the logical codec. -/
def agreeWriteUInt32 (bs : ByteArray) (off : Nat) (x : UInt32) : Bool :=
  if h : off + 4 ≤ bs.size then
    (writeUInt32 bs off x h).data == (writeLE bs off 4 (x.toNat) h).data
  else false

/-- Write `x` at `off`, read it back, as bits. -/
def rtUInt64 (bs : ByteArray) (off : Nat) (x : UInt64) : Option UInt64 :=
  if h : off + 8 ≤ bs.size then
    some (readUInt64 (writeUInt64 bs off x h) off (by simpa using h))
  else none

/-- Same through the `USize`-offset functions at byte offset `off`. -/
def urtUInt64 (bs : ByteArray) (off : USize) (x : UInt64) : Option UInt64 :=
  if h : off.toNat + 8 ≤ bs.size then
    some (ureadUInt64 (uwriteUInt64 bs off x h) off (by simpa using h))
  else none

/-- The native read agrees with the logical codec. -/
def agreeReadUInt64 (bs : ByteArray) (off : Nat) : Bool :=
  if h : off + 8 ≤ bs.size then
    readUInt64 bs off h == UInt64.ofNat (readLE bs off 8 h)
  else false

/-- The native write agrees with the logical codec. -/
def agreeWriteUInt64 (bs : ByteArray) (off : Nat) (x : UInt64) : Bool :=
  if h : off + 8 ≤ bs.size then
    (writeUInt64 bs off x h).data == (writeLE bs off 8 (x.toNat) h).data
  else false

/-- Write `x` at `off`, read it back, as bits. -/
def rtFloat32 (bs : ByteArray) (off : Nat) (x : Float32) : Option UInt32 :=
  if h : off + 4 ≤ bs.size then
    some ((readFloat32 (writeFloat32 bs off x h) off (by simpa using h)).toBits)
  else none

/-- Same through the `USize`-offset functions at byte offset `off`. -/
def urtFloat32 (bs : ByteArray) (off : USize) (x : Float32) : Option UInt32 :=
  if h : off.toNat + 4 ≤ bs.size then
    some ((ureadFloat32 (uwriteFloat32 bs off x h) off (by simpa using h)).toBits)
  else none

/-- The native read agrees with the logical codec. -/
def agreeReadFloat32 (bs : ByteArray) (off : Nat) : Bool :=
  if h : off + 4 ≤ bs.size then
    (readFloat32 bs off h).toBits == UInt32.ofNat (readLE bs off 4 h)
  else false

/-- The native write agrees with the logical codec. -/
def agreeWriteFloat32 (bs : ByteArray) (off : Nat) (x : Float32) : Bool :=
  if h : off + 4 ≤ bs.size then
    (writeFloat32 bs off x h).data == (writeLE bs off 4 (x.toBits.toNat) h).data
  else false

/-- Write `x` at `off`, read it back, as bits. -/
def rtFloat (bs : ByteArray) (off : Nat) (x : Float) : Option UInt64 :=
  if h : off + 8 ≤ bs.size then
    some ((readFloat (writeFloat bs off x h) off (by simpa using h)).toBits)
  else none

/-- Same through the `USize`-offset functions at byte offset `off`. -/
def urtFloat (bs : ByteArray) (off : USize) (x : Float) : Option UInt64 :=
  if h : off.toNat + 8 ≤ bs.size then
    some ((ureadFloat (uwriteFloat bs off x h) off (by simpa using h)).toBits)
  else none

/-- The native read agrees with the logical codec. -/
def agreeReadFloat (bs : ByteArray) (off : Nat) : Bool :=
  if h : off + 8 ≤ bs.size then
    (readFloat bs off h).toBits == UInt64.ofNat (readLE bs off 8 h)
  else false

/-- The native write agrees with the logical codec. -/
def agreeWriteFloat (bs : ByteArray) (off : Nat) (x : Float) : Bool :=
  if h : off + 8 ≤ bs.size then
    (writeFloat bs off x h).data == (writeLE bs off 8 (x.toBits.toNat) h).data
  else false

#guard rtUInt16 zeros 3 0xBEEF == some 0xBEEF
#guard rtUInt32 zeros 3 0xDEADBEEF == some 0xDEADBEEF
#guard rtUInt64 zeros 3 0x0123456789ABCDEF == some 0x0123456789ABCDEF
#guard urtUInt16 zeros 5 0xBEEF == some 0xBEEF
#guard urtUInt32 zeros 5 0xDEADBEEF == some 0xDEADBEEF
#guard urtUInt64 zeros 3 0x0123456789ABCDEF == some 0x0123456789ABCDEF
#guard rtUInt32 zeros 28 1 == some 1
#guard rtUInt32 zeros 29 1 == none

-- `Float`: ordinary values, `-0`, `+∞`, `NaN`
#guard rtFloat zeros 3 1.5 == some (1.5 : Float).toBits
#guard rtFloat zeros 3 (-0.0) == some 0x8000000000000000
#guard rtFloat zeros 3 0.0 == some 0
#guard rtFloat zeros 3 (1.0 / 0.0) == some 0x7FF0000000000000
#guard rtFloat zeros 3 (-1.0 / 0.0) == some 0xFFF0000000000000
#guard urtFloat zeros 1 (-0.0) == some 0x8000000000000000
#guard match rtFloat zeros 3 (0.0 / 0.0) with
  | some b => (Float.ofBits b).isNaN
  | none => false
#guard match urtFloat zeros 3 (0.0 / 0.0) with
  | some b => (Float.ofBits b).isNaN
  | none => false

-- `Float32`
#guard rtFloat32 zeros 3 1.5 == some (1.5 : Float32).toBits
#guard rtFloat32 zeros 3 (-0.0) == some 0x80000000
#guard rtFloat32 zeros 3 (1.0 / 0.0) == some 0x7F800000
#guard urtFloat32 zeros 7 (-0.0) == some 0x80000000
#guard match rtFloat32 zeros 3 (0.0 / 0.0) with
  | some b => (Float32.ofBits b).isNaN
  | none => false

-- native access agrees with the logical codec
#guard (List.range 31).all (agreeReadUInt16 noise)
#guard (List.range 29).all (agreeReadUInt32 noise)
#guard (List.range 25).all (agreeReadUInt64 noise)
#guard (List.range 29).all (agreeReadFloat32 noise)
#guard (List.range 25).all (agreeReadFloat noise)
#guard (List.range 31).all fun off => agreeWriteUInt16 noise off 0xA1B2
#guard (List.range 29).all fun off => agreeWriteUInt32 noise off 0xA1B2C3D4
#guard (List.range 25).all fun off => agreeWriteUInt64 noise off 0xA1B2C3D4E5F60718
#guard (List.range 29).all fun off => agreeWriteFloat32 noise off (-2.5)
#guard (List.range 25).all fun off => agreeWriteFloat noise off 3.25

-- byte order is little endian
#guard readUInt32 ⟨#[1, 0, 0, 0]⟩ 0 (by decide) == 1
#guard readUInt32 ⟨#[0, 0, 0, 1]⟩ 0 (by decide) == 0x01000000
#guard readUInt16 ⟨#[0xAA, 0x01, 0x02]⟩ 1 (by decide) == 0x0201
#guard (writeUInt32 ⟨#[0, 0, 0, 0, 0]⟩ 1 0x04030201 (by decide)).data == #[0, 1, 2, 3, 4]
#guard (writeUInt64 ⟨Array.replicate 8 0⟩ 0 0x0807060504030201 (by decide)).data
  == #[1, 2, 3, 4, 5, 6, 7, 8]

-- `ureadElem` after `uwriteElem` at two element indices (byte offsets `4 * i`, `4 * j`)
def uTwo (bs : ByteArray) (i j : USize) : Option (UInt32 × UInt32) :=
  if h : i.toNat * 4 + 4 ≤ bs.size ∧ j.toNat * 4 + 4 ≤ bs.size then
    let b := ByteRepr.uwriteElem (ByteRepr.uwriteElem bs i (7 : UInt32) h.1) j (9 : UInt32)
      (by rw [ByteRepr.size_uwriteElem]; exact h.2)
    have hb : b.size = bs.size := by
      simp only [b, ByteRepr.size_uwriteElem]
    some (ByteRepr.ureadElem (X := UInt32) b i (by rw [hb]; exact h.1),
      ByteRepr.ureadElem (X := UInt32) b j (by rw [hb]; exact h.2))
  else none

#guard uTwo zeros 1 2 == some (7, 9)
#guard uTwo zeros 3 3 == some (9, 9)
#guard uTwo zeros 7 8 == none

-- copy-on-write: writing into an array that is still used afterwards leaves the original intact
def cowTest (bs : ByteArray) : Option (Bool × Bool × Bool) :=
  if h : 3 + 4 ≤ bs.size then
    let b := writeUInt32 bs 3 0xDEADBEEF h
    if h' : (0 : USize).toNat + 8 ≤ bs.size then
      let c := uwriteUInt64 bs 0 0x0102030405060708 h'
      some (bs.data == zeros.data, b.data != bs.data, c.data != bs.data)
    else none
  else none

#guard cowTest zeros == some (true, true, true)
-- a fresh (exclusive) array is updated in place and still holds the right contents
#guard rtUInt32 ⟨Array.replicate 32 0⟩ 3 0xDEADBEEF == some 0xDEADBEEF

/-! ### Scalar instances -/

example : ByteRepr.byteSize (Float × Int8) = 16 := rfl
example : ByteRepr.byteSize (Int8 × Float) = 16 := rfl
example : ByteRepr.byteSize Complex64 = 16 := rfl
example : ByteRepr.byteSize Complex32 = 8 := rfl
example : ByteRepr.byteSize (Float32 × Int8) = 8 := rfl
example : ByteRepr.byteSize (Int8 × Int16 × Int32) = 12 := rfl
example : ByteRepr.alignOf (Float × Int8) = 8 := rfl
example : ByteRepr.alignOf Complex32 = 4 := rfl

/-- Write `x` at `off` through the class, read it back. -/
def rtClass {X : Type} {n : Nat} [ByteRepr X n] (bs : ByteArray) (off : Nat) (x : X) : Option X :=
  if h : off + n ≤ bs.size then
    some (ByteRepr.read (ByteRepr.write bs off x h) off (by simpa using h))
  else none

/-- Same through the `USize`-offset `uwrite`/`uread` at byte offset `off`. -/
def urtClass {X : Type} {n : Nat} [ByteRepr X n] (bs : ByteArray) (off : USize) (x : X) :
    Option X :=
  if h : off.toNat + n ≤ bs.size then
    some (ByteRepr.uread (ByteRepr.uwrite bs off x h) off (by simpa using h))
  else none

/-- Same through the element-indexed `uwriteElem`/`ureadElem` at element `i`. -/
def urtElem {X : Type} {n : Nat} [ByteRepr X n] (bs : ByteArray) (i : USize) (x : X) :
    Option X :=
  if h : i.toNat * n + n ≤ bs.size then
    some (ByteRepr.ureadElem (ByteRepr.uwriteElem bs i x h) i (by simpa using h))
  else none

#guard rtClass zeros 3 (0xAB : UInt8) == some 0xAB
#guard rtClass zeros 3 (0xBEEF : UInt16) == some 0xBEEF
#guard rtClass zeros 3 (0xDEADBEEF : UInt32) == some 0xDEADBEEF
#guard rtClass zeros 3 (0x0123456789ABCDEF : UInt64) == some 0x0123456789ABCDEF
#guard rtClass zeros 3 (-1 : Int8) == some (-1)
#guard rtClass zeros 3 (-128 : Int8) == some (-128)
#guard rtClass zeros 3 (127 : Int8) == some 127
#guard rtClass zeros 3 (-2 : Int16) == some (-2)
#guard rtClass zeros 3 (-32768 : Int16) == some (-32768)
#guard rtClass zeros 3 (32767 : Int16) == some 32767
#guard rtClass zeros 3 (-123456 : Int32) == some (-123456)
#guard rtClass zeros 3 (-2147483648 : Int32) == some (-2147483648)
#guard rtClass zeros 3 (2147483647 : Int32) == some 2147483647
#guard rtClass zeros 3 (-9007199254740993 : Int64) == some (-9007199254740993)
#guard rtClass zeros 3 (-9223372036854775808 : Int64) == some (-9223372036854775808)
#guard rtClass zeros 3 (9223372036854775807 : Int64) == some 9223372036854775807
#guard rtClass zeros 3 (1.5 : Float) == some 1.5
#guard rtClass zeros 3 (-1.5 : Float32) == some (-1.5)
#guard (rtClass zeros 3 (-0.0 : Float)).map (·.toBits) == some 0x8000000000000000
#guard (rtClass zeros 3 (0.0 / 0.0 : Float32)).any (·.isNaN)

#guard urtClass zeros 1 (0xAB : UInt8) == some 0xAB
#guard urtClass zeros 5 (0xBEEF : UInt16) == some 0xBEEF
#guard urtClass zeros 5 (-7 : Int8) == some (-7)
#guard urtClass zeros 5 (-7 : Int16) == some (-7)
#guard urtClass zeros 5 (-7 : Int32) == some (-7)
#guard urtClass zeros 3 (-7 : Int64) == some (-7)
#guard urtClass zeros 3 (2.5 : Float) == some 2.5
#guard urtClass zeros 3 (-2.5 : Float32) == some (-2.5)
#guard urtClass zeros 25 (-2 : Int64) == none
#guard urtClass zeros 24 (-2 : Int64) == some (-2)
-- element-indexed: element `i` at byte `i * n`
#guard urtElem zeros 3 (-7 : Int64) == some (-7)
#guard urtElem zeros 4 (-2 : Int64) == none
#guard urtElem zeros 7 (0xDEADBEEF : UInt32) == some 0xDEADBEEF

-- complex numbers
#guard (rtClass zeros 3 (Complex64.mk 1.5 (-2.5))).map (fun z => (z.re, z.im))
  == some (1.5, -2.5)
#guard (rtClass zeros 3 (Complex32.mk 1.5 (-2.5))).map (fun z => (z.re, z.im))
  == some (1.5, -2.5)
#guard (urtClass zeros 1 (Complex64.mk 1.5 (-2.5))).map (fun z => (z.re, z.im))
  == some (1.5, -2.5)
#guard (urtClass zeros 2 (Complex32.mk 1.5 (-2.5))).map (fun z => (z.re, z.im))
  == some (1.5, -2.5)
#guard (urtElem zeros 1 (Complex64.mk 1.5 (-2.5))).map (fun z => (z.re, z.im))
  == some (1.5, -2.5)
#guard (urtElem zeros 3 (Complex32.mk 1.5 (-2.5))).map (fun z => (z.re, z.im))
  == some (1.5, -2.5)
#guard (urtElem zeros 2 (Complex64.mk 1.5 (-2.5))).isNone
-- the fast path writes the same bytes as `write` (re at `off`, im at `off + 8`)
#guard (if h : (3 : USize).toNat + 16 ≤ zeros.size then
    (ByteRepr.uwrite zeros 3 (Complex64.mk 1.5 (-2.5)) h).data ==
      (ByteRepr.write zeros 3 (Complex64.mk 1.5 (-2.5)) (by decide)).data else false)
#guard (rtClass zeros 3 (Complex64.mk (-0.0) (1.0 / 0.0))).map (fun z => (z.re.toBits, z.im.toBits))
  == some (0x8000000000000000, 0x7FF0000000000000)
-- the complex layout is `re`, `im` side by side, little endian
#guard (ByteRepr.write zeros 0 (Complex32.mk 1.0 2.0) (by decide : 0 + 8 ≤ zeros.size)).data.extract 0 8
  == #[0, 0, 0x80, 0x3F, 0, 0, 0, 0x40]

-- products with padding
#guard rtClass zeros 3 ((1.5 : Float), (-100 : Int8)) == some (1.5, -100)
#guard rtClass zeros 3 ((-100 : Int8), (1.5 : Float)) == some (-100, 1.5)
#guard rtClass zeros 3 ((1.5 : Float32), (-100 : Int8)) == some (1.5, -100)
#guard rtClass zeros 3 ((7 : Int8), (-300 : Int16), (-70000 : Int32)) == some (7, -300, -70000)
#guard urtClass zeros 1 ((1.5 : Float), (-100 : Int8)) == some (1.5, -100)
#guard urtClass zeros 5 ((7 : Int8), (-300 : Int16), (-70000 : Int32)) == some (7, -300, -70000)
#guard urtElem zeros 1 ((1.5 : Float), (-100 : Int8)) == some (1.5, -100)
#guard urtElem zeros 1 ((7 : Int8), (-300 : Int16), (-70000 : Int32)) == some (7, -300, -70000)
#guard urtElem zeros 2 ((7 : Int8), (-300 : Int16), (-70000 : Int32)) == none
#guard urtElem zeros 2 ((1.5 : Float), (-100 : Int8)) == none
-- the fast path writes the same bytes as `write`, padding untouched
#guard (if h : (16 : USize).toNat + 16 ≤ zeros.size then
    (ByteRepr.uwrite zeros 16 ((1.5 : Float), (-1 : Int8)) h).data ==
      (ByteRepr.write zeros 16 ((1.5 : Float), (-1 : Int8)) (by decide)).data else false)
-- the padding of `Float × Int8` is untouched: the array is zero outside the written bytes
#guard (ByteRepr.write zeros 0 ((1.5 : Float), (-1 : Int8)) (by decide : 0 + 16 ≤ zeros.size)).data.extract 8 16
  == #[0xFF, 0, 0, 0, 0, 0, 0, 0]

-- native allocation helpers: `zeros`, `shrink`, `pushZeros`
def shrinkList (bs : ByteArray) (m : Nat) : Option (List UInt8) :=
  if h : m ≤ bs.size then some (Bytes.shrink bs m h).toList else none

/-- Shrinks a freshly built (exclusive) array, then grows it again. -/
def shrinkFresh (k m : Nat) : Option (List UInt8) :=
  let bs := (List.range k).foldl (fun b i => b.push i.toUInt8) ByteArray.empty
  if h : m ≤ bs.size then some (Bytes.pushZeros (Bytes.shrink bs m h) 2).toList else none

/-- Repeated `pushZeros` and `push` on an exclusive array. -/
def pushZerosLoop (k : Nat) : ByteArray :=
  (List.range k).foldl (fun b i => (Bytes.pushZeros b 3).push i.toUInt8) ByteArray.empty

#guard (Bytes.zeros 5).toList == [0, 0, 0, 0, 0]
#guard (Bytes.zeros 0).size == 0
#guard shrinkList noise 5 == some (noise.toList.take 5)
#guard shrinkList noise 32 == some noise.toList
#guard shrinkList noise 0 == some []
#guard shrinkList noise 33 == none
#guard shrinkFresh 10 4 == some [0, 1, 2, 3, 0, 0]
#guard shrinkFresh 10 10 == some [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 0]
#guard (Bytes.pushZeros noise 4).toList == noise.toList ++ [0, 0, 0, 0]
#guard (Bytes.pushZeros noise 0).toList == noise.toList
#guard (Bytes.pushZeros ByteArray.empty 3).toList == [0, 0, 0]
#guard (pushZerosLoop 3).toList == [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2]
#guard (pushZerosLoop 1000).size == 4000
#guard (pushZerosLoop 1000)[3999]! == (999 : Nat).toUInt8
-- copy-on-write: the shared `noise` is unchanged after `shrink` and `pushZeros`
#guard
  let a := Bytes.pushZeros noise 4
  let b := shrinkList noise 3
  a.size == 36 && b == some (noise.toList.take 3) && noise.size == 32 &&
    noise.toList == ((Array.range 32).map fun i => (i * 37 + 11).toUInt8).toList

end NumLean.Tests.ByteRepr
