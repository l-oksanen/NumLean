module

public import NumLean.Interfaces.ByteRepr
public import NumLean.Data.ByteRepr.Lemmas
public import NumLean.Data.Scalars.Complex64.Basic
public import NumLean.Data.Scalars.Complex32.Basic

/-!
# `ByteRepr` instances for the scalar types

* `UInt8` through core's `ByteArray.get/set` and `uget/uset`.
* `UInt16/32/64`, `Float32`, `Float64` through the native inline-C accessors of
  `NumLean.Data.ByteRepr.Native`, which also provide `uread`/`uwrite`.
* `Int8/16/32/64` through the unsigned accessors; `IntN.ofUIntN`/`toUIntN` are the identity at
  run time.
* `Complex64` (`re` at `off`, `im` at `off + 8`) and `Complex32` (`re` at `off`, `im` at
  `off + 4`) read and write their components through `Float64`/`Float32`; their `uread`/`uwrite`
  use the components' inline accessors at `off` and `off + 8` (`+ 4`) in `USize` (`unsafe`
  implementations, see `ByteRepr.ureadElemImpl` for why that is sound at run time).

For all of them the alignment is the size (a complex number aligns like its component). The
instances are `@[inline]`, so that loops over a `Buffer` see the fields (inline-C accessors,
literal sizes and alignments) instead of calling them through the instance structure.
-/

@[expose] public section

namespace NumLean

open Bytes

private theorem congrArgTwo {α β γ : Type} (f : α → β → γ) {a a' : α} {b b' : β} (ha : a = a')
    (hb : b = b') : f a b = f a' b' := by
  subst ha hb; rfl

@[inline] instance : ByteRepr UInt8 1 where
  align := 1
  read bs off h := bs[off]'(by omega)
  write bs off x h := bs.set off x (by omega)
  size_write := by intros; simp [ByteArray.set_eq_set!]
  read_write := by
    intro bs off x h
    have : off < bs.size := by omega
    simp [ByteArray.set_eq_set!, this]
  getElem?_write_of_disjoint := by
    intro bs off x h j hj
    rw [ByteArray.getElem?_set_of_ne _ _ _ _ _ (by omega)]
  read_congr_offset := by
    intro bs bs' off off' h h' hj
    have := hj 0 (by omega)
    simp only [Nat.add_zero] at this
    rw [getElem?_pos _ _ (by omega), getElem?_pos _ _ (by omega)] at this
    exact Option.some.inj this
  uread bs i h := bs.uget i (by omega)
  uread_eq := by
    intros
    simp [ByteArray.uget, ByteArray.getElem_eq_getElem_data]
  uwrite bs i x h := bs.uset i x (by omega)
  uwrite_eq := by
    intros
    apply ByteArray.ext
    simp [ByteArray.uset, ByteArray.set, Array.uset]

@[inline] instance : ByteRepr UInt16 2 where
  align := 2
  read := readUInt16
  write := writeUInt16
  size_write := size_writeUInt16 ..
  read_write := readUInt16_writeUInt16
  getElem?_write_of_disjoint := getElem?_writeUInt16_of_disjoint
  read_congr_offset := readUInt16_congr_offset
  uread := ureadUInt16
  uwrite := uwriteUInt16

@[inline] instance : ByteRepr UInt32 4 where
  align := 4
  read := readUInt32
  write := writeUInt32
  size_write := size_writeUInt32 ..
  read_write := readUInt32_writeUInt32
  getElem?_write_of_disjoint := getElem?_writeUInt32_of_disjoint
  read_congr_offset := readUInt32_congr_offset
  uread := ureadUInt32
  uwrite := uwriteUInt32

@[inline] instance : ByteRepr UInt64 8 where
  align := 8
  read := readUInt64
  write := writeUInt64
  size_write := size_writeUInt64 ..
  read_write := readUInt64_writeUInt64
  getElem?_write_of_disjoint := getElem?_writeUInt64_of_disjoint
  read_congr_offset := readUInt64_congr_offset
  uread := ureadUInt64
  uwrite := uwriteUInt64

@[inline] instance : ByteRepr Float32 4 where
  align := 4
  read := readFloat32
  write := writeFloat32
  size_write := size_writeFloat32 ..
  read_write := readFloat32_writeFloat32
  getElem?_write_of_disjoint := getElem?_writeFloat32_of_disjoint
  read_congr_offset := readFloat32_congr_offset
  uread := ureadFloat32
  uwrite := uwriteFloat32

@[inline] instance : ByteRepr Float64 8 where
  align := 8
  read := readFloat
  write := writeFloat
  size_write := size_writeFloat ..
  read_write := readFloat_writeFloat
  getElem?_write_of_disjoint := getElem?_writeFloat_of_disjoint
  read_congr_offset := readFloat_congr_offset
  uread := ureadFloat
  uwrite := uwriteFloat

@[inline] instance : ByteRepr Int8 1 where
  align := 1
  read bs off h := Int8.ofUInt8 (ByteRepr.read (X := UInt8) bs off h)
  write bs off x h := ByteRepr.write bs off x.toUInt8 h
  size_write := by intros; simp
  read_write := by
    intro bs off x h
    show Int8.ofUInt8 _ = x
    rw [ByteRepr.read_write]
  getElem?_write_of_disjoint := by
    intro bs off x h j hj
    exact ByteRepr.getElem?_write_of_disjoint (X := UInt8) hj
  read_congr_offset := by
    intro bs bs' off off' h h' hj
    exact congrArg Int8.ofUInt8 (ByteRepr.read_congr_offset (X := UInt8) hj)
  uread bs i h := Int8.ofUInt8 (ByteRepr.uread (X := UInt8) bs i h)
  uwrite bs i x h := ByteRepr.uwrite bs i x.toUInt8 h
  uread_eq := by
    intros
    exact congrArg Int8.ofUInt8 ByteRepr.uread_eq
  uwrite_eq := by
    intros
    exact ByteRepr.uwrite_eq

@[inline] instance : ByteRepr Int16 2 where
  align := 2
  read bs off h := Int16.ofUInt16 (ByteRepr.read (X := UInt16) bs off h)
  write bs off x h := ByteRepr.write bs off x.toUInt16 h
  size_write := by intros; simp
  read_write := by
    intro bs off x h
    show Int16.ofUInt16 _ = x
    rw [ByteRepr.read_write]
  getElem?_write_of_disjoint := by
    intro bs off x h j hj
    exact ByteRepr.getElem?_write_of_disjoint (X := UInt16) hj
  read_congr_offset := by
    intro bs bs' off off' h h' hj
    exact congrArg Int16.ofUInt16 (ByteRepr.read_congr_offset (X := UInt16) hj)
  uread bs i h := Int16.ofUInt16 (ByteRepr.uread (X := UInt16) bs i h)
  uwrite bs i x h := ByteRepr.uwrite bs i x.toUInt16 h
  uread_eq := by
    intros
    exact congrArg Int16.ofUInt16 ByteRepr.uread_eq
  uwrite_eq := by
    intros
    exact ByteRepr.uwrite_eq

@[inline] instance : ByteRepr Int32 4 where
  align := 4
  read bs off h := Int32.ofUInt32 (ByteRepr.read (X := UInt32) bs off h)
  write bs off x h := ByteRepr.write bs off x.toUInt32 h
  size_write := by intros; simp
  read_write := by
    intro bs off x h
    show Int32.ofUInt32 _ = x
    rw [ByteRepr.read_write]
  getElem?_write_of_disjoint := by
    intro bs off x h j hj
    exact ByteRepr.getElem?_write_of_disjoint (X := UInt32) hj
  read_congr_offset := by
    intro bs bs' off off' h h' hj
    exact congrArg Int32.ofUInt32 (ByteRepr.read_congr_offset (X := UInt32) hj)
  uread bs i h := Int32.ofUInt32 (ByteRepr.uread (X := UInt32) bs i h)
  uwrite bs i x h := ByteRepr.uwrite bs i x.toUInt32 h
  uread_eq := by
    intros
    exact congrArg Int32.ofUInt32 ByteRepr.uread_eq
  uwrite_eq := by
    intros
    exact ByteRepr.uwrite_eq

@[inline] instance : ByteRepr Int64 8 where
  align := 8
  read bs off h := Int64.ofUInt64 (ByteRepr.read (X := UInt64) bs off h)
  write bs off x h := ByteRepr.write bs off x.toUInt64 h
  size_write := by intros; simp
  read_write := by
    intro bs off x h
    show Int64.ofUInt64 _ = x
    rw [ByteRepr.read_write]
  getElem?_write_of_disjoint := by
    intro bs off x h j hj
    exact ByteRepr.getElem?_write_of_disjoint (X := UInt64) hj
  read_congr_offset := by
    intro bs bs' off off' h h' hj
    exact congrArg Int64.ofUInt64 (ByteRepr.read_congr_offset (X := UInt64) hj)
  uread bs i h := Int64.ofUInt64 (ByteRepr.uread (X := UInt64) bs i h)
  uwrite bs i x h := ByteRepr.uwrite bs i x.toUInt64 h
  uread_eq := by
    intros
    exact congrArg Int64.ofUInt64 ByteRepr.uread_eq
  uwrite_eq := by
    intros
    exact ByteRepr.uwrite_eq

/-- `re` and `im` through `ureadFloat` at `off` and `off + 8`, in `USize`.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def Complex64.ureadImpl (bs : ByteArray) (off : USize) (_h : off.toNat + 16 ≤ bs.size) :
    Complex64 :=
  ⟨ureadFloat bs off lcProof, ureadFloat bs (off + 8) lcProof⟩

/-- `uread` of `Complex64`: logically the two `Float64` reads at `off.toNat` and `off.toNat + 8`. -/
@[implemented_by Complex64.ureadImpl] def Complex64.uread (bs : ByteArray) (off : USize)
    (h : off.toNat + 16 ≤ bs.size) : Complex64 :=
  ⟨ByteRepr.read (X := Float64) bs off.toNat (by omega),
    ByteRepr.read (X := Float64) bs (off.toNat + 8) (by omega)⟩

/-- `re` and `im` through `uwriteFloat` at `off` and `off + 8`, in `USize`.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def Complex64.uwriteImpl (bs : ByteArray) (off : USize) (x : Complex64)
    (_h : off.toNat + 16 ≤ bs.size) : ByteArray :=
  uwriteFloat (uwriteFloat bs off x.re lcProof) (off + 8) x.im lcProof

/-- `uwrite` of `Complex64`: logically the two `Float64` writes at `off.toNat` and `off.toNat + 8`. -/
@[implemented_by Complex64.uwriteImpl] def Complex64.uwrite (bs : ByteArray) (off : USize) (x : Complex64)
    (h : off.toNat + 16 ≤ bs.size) : ByteArray :=
  ByteRepr.write (ByteRepr.write bs off.toNat x.re (by omega)) (off.toNat + 8) x.im (by simp; omega)

/-- `Complex64.uread` at `off.toUSize`: one conversion, then `USize` offsets.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def Complex64.readImpl (bs : ByteArray) (off : Nat) (_h : off + 16 ≤ bs.size) : Complex64 :=
  Complex64.uread bs off.toUSize lcProof

/-- `read` of `Complex64` at a `Nat` offset: `re` at `off`, `im` at `off + 8`. -/
@[implemented_by Complex64.readImpl] def Complex64.read (bs : ByteArray) (off : Nat)
    (h : off + 16 ≤ bs.size) : Complex64 :=
  ⟨ByteRepr.read (X := Float64) bs off (by omega), ByteRepr.read (X := Float64) bs (off + 8) (by omega)⟩

/-- `Complex64.uwrite` at `off.toUSize`: one conversion, then `USize` offsets.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def Complex64.writeImpl (bs : ByteArray) (off : Nat) (x : Complex64)
    (_h : off + 16 ≤ bs.size) : ByteArray :=
  Complex64.uwrite bs off.toUSize x lcProof

/-- `write` of `Complex64` at a `Nat` offset. -/
@[implemented_by Complex64.writeImpl] def Complex64.write (bs : ByteArray) (off : Nat) (x : Complex64)
    (h : off + 16 ≤ bs.size) : ByteArray :=
  ByteRepr.write (ByteRepr.write bs off x.re (by omega)) (off + 8) x.im (by simp; omega)

@[inline] instance : ByteRepr Complex64 16 where
  align := 8
  read := Complex64.read
  write := Complex64.write
  uread := Complex64.uread
  uwrite := Complex64.uwrite
  size_write := by intros; simp [Complex64.write]
  read_write := by
    intro bs off x h
    cases x with
    | mk re im =>
      have h₁ : ByteRepr.read (X := Float64) (ByteRepr.write (ByteRepr.write bs off re (by omega))
          (off + 8) im (by simp; omega)) off (by simp; omega) = re :=
        Eq.trans (ByteRepr.read_write_of_disjoint (W := Float64) _ _ (Or.inl (by omega)))
          ByteRepr.read_write
      exact congrArgTwo Complex64.mk h₁ ByteRepr.read_write
  getElem?_write_of_disjoint := by
    intro bs off x h j hj
    exact (ByteRepr.getElem?_write_of_disjoint (X := Float64) (by omega)).trans
      (ByteRepr.getElem?_write_of_disjoint (X := Float64) (by omega))
  read_congr_offset := by
    intro bs bs' off off' h h' hj
    exact congrArgTwo Complex64.mk
      (ByteRepr.read_congr_offset (X := Float64) fun j hj' => hj j (by omega))
      (ByteRepr.read_congr_offset (X := Float64) fun j hj' => by
        have := hj (8 + j) (by omega)
        rwa [← Nat.add_assoc, ← Nat.add_assoc] at this)

/-- `re` and `im` through `ureadFloat32` at `off` and `off + 4`, in `USize`.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def Complex32.ureadImpl (bs : ByteArray) (off : USize) (_h : off.toNat + 8 ≤ bs.size) :
    Complex32 :=
  ⟨ureadFloat32 bs off lcProof, ureadFloat32 bs (off + 4) lcProof⟩

/-- `uread` of `Complex32`: logically the two `Float32` reads at `off.toNat` and `off.toNat + 4`. -/
@[implemented_by Complex32.ureadImpl] def Complex32.uread (bs : ByteArray) (off : USize)
    (h : off.toNat + 8 ≤ bs.size) : Complex32 :=
  ⟨ByteRepr.read (X := Float32) bs off.toNat (by omega),
    ByteRepr.read (X := Float32) bs (off.toNat + 4) (by omega)⟩

/-- `re` and `im` through `uwriteFloat32` at `off` and `off + 4`, in `USize`.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def Complex32.uwriteImpl (bs : ByteArray) (off : USize) (x : Complex32)
    (_h : off.toNat + 8 ≤ bs.size) : ByteArray :=
  uwriteFloat32 (uwriteFloat32 bs off x.re lcProof) (off + 4) x.im lcProof

/-- `uwrite` of `Complex32`: logically the two `Float32` writes at `off.toNat` and `off.toNat + 4`. -/
@[implemented_by Complex32.uwriteImpl] def Complex32.uwrite (bs : ByteArray) (off : USize) (x : Complex32)
    (h : off.toNat + 8 ≤ bs.size) : ByteArray :=
  ByteRepr.write (ByteRepr.write bs off.toNat x.re (by omega)) (off.toNat + 4) x.im (by simp; omega)

/-- `Complex32.uread` at `off.toUSize`: one conversion, then `USize` offsets.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def Complex32.readImpl (bs : ByteArray) (off : Nat) (_h : off + 8 ≤ bs.size) : Complex32 :=
  Complex32.uread bs off.toUSize lcProof

/-- `read` of `Complex32` at a `Nat` offset: `re` at `off`, `im` at `off + 4`. -/
@[implemented_by Complex32.readImpl] def Complex32.read (bs : ByteArray) (off : Nat)
    (h : off + 8 ≤ bs.size) : Complex32 :=
  ⟨ByteRepr.read (X := Float32) bs off (by omega), ByteRepr.read (X := Float32) bs (off + 4) (by omega)⟩

/-- `Complex32.uwrite` at `off.toUSize`: one conversion, then `USize` offsets.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def Complex32.writeImpl (bs : ByteArray) (off : Nat) (x : Complex32)
    (_h : off + 8 ≤ bs.size) : ByteArray :=
  Complex32.uwrite bs off.toUSize x lcProof

/-- `write` of `Complex32` at a `Nat` offset. -/
@[implemented_by Complex32.writeImpl] def Complex32.write (bs : ByteArray) (off : Nat) (x : Complex32)
    (h : off + 8 ≤ bs.size) : ByteArray :=
  ByteRepr.write (ByteRepr.write bs off x.re (by omega)) (off + 4) x.im (by simp; omega)

@[inline] instance : ByteRepr Complex32 8 where
  align := 4
  read := Complex32.read
  write := Complex32.write
  uread := Complex32.uread
  uwrite := Complex32.uwrite
  size_write := by intros; simp [Complex32.write]
  read_write := by
    intro bs off x h
    cases x with
    | mk re im =>
      have h₁ : ByteRepr.read (X := Float32) (ByteRepr.write (ByteRepr.write bs off re (by omega))
          (off + 4) im (by simp; omega)) off (by simp; omega) = re :=
        Eq.trans (ByteRepr.read_write_of_disjoint (W := Float32) _ _ (Or.inl (by omega)))
          ByteRepr.read_write
      exact congrArgTwo Complex32.mk h₁ ByteRepr.read_write
  getElem?_write_of_disjoint := by
    intro bs off x h j hj
    exact (ByteRepr.getElem?_write_of_disjoint (X := Float32) (by omega)).trans
      (ByteRepr.getElem?_write_of_disjoint (X := Float32) (by omega))
  read_congr_offset := by
    intro bs bs' off off' h h' hj
    exact congrArgTwo Complex32.mk
      (ByteRepr.read_congr_offset (X := Float32) fun j hj' => hj j (by omega))
      (ByteRepr.read_congr_offset (X := Float32) fun j hj' => by
        have := hj (4 + j) (by omega)
        rwa [← Nat.add_assoc, ← Nat.add_assoc] at this)

end NumLean
