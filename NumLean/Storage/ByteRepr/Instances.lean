/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.ByteRepr
public import NumLean.Storage.ByteReprLemmas
public import NumLean.Storage.Internal.ByteReprElem
public import NumLean.Storage.Internal.ByteReprProd
public import NumLean.Storage.Internal.NativeLemmas
public import NumLean.Scalar.Complex64
public import NumLean.Scalar.Complex32

/-!
# `ByteRepr` instances: the scalar types and pairs

The instances of the class `ByteRepr` of `NumLean/Storage/ByteRepr.lean` for the scalar types:

* `UInt8` through core's `ByteArray.get/set` and `uget/uset`.
* `UInt16/32/64`, `Float32`, `Float64` through the native inline-C accessors of
  `NumLean/Storage/Internal/Native.lean`, which also provide `uread`/`uwrite`.
* `Int8/16/32/64` through the unsigned accessors, by `ByteRepr.ofEquiv`; `IntN.ofUIntN`/`toUIntN`
  are the identity at run time.
* `Complex64` (`re` at `off`, `im` at `off + 8`) and `Complex32` (`re` at `off`, `im` at
  `off + 4`) by `ByteRepr.ofEquiv` of the pairs `Float64 × Float64` and `Float32 × Float32`
  (the C layout of products): `uread`/`uwrite` are the components' inline accessors at `off` and
  `off + 8` (`+ 4`) in `USize` (the `unsafe` `ByteRepr.prodUreadImpl`/`prodUwriteImpl`, see
  `ByteRepr.ureadElemImpl` for why that is sound at run time).

For all of them the alignment is the size (a complex number aligns like its component). The
instances are `@[inline]`, so that loops over a `Buffer` see the fields (inline-C accessors,
literal sizes and alignments) instead of calling them through the instance structure. The laws
of the instance fields come from `NumLean/Storage/Internal/NativeLemmas.lean`; the pair encoding
is in `NumLean/Storage/Internal/ByteReprProd.lean` and the element access in
`NumLean/Storage/Internal/ByteReprElem.lean`.
-/

@[expose] public section

namespace NumLean

/-! ### Pairs -/

open ByteRepr in
/-- C layout of a pair: `fst` at offset `0`, `snd` at `roundUp nX (alignOf Y)`; padding is never touched
(`Internal/ByteReprProd.lean`). `@[inline]` so that the compiler sees the components' instances and folds
the layout arithmetic into constants. -/
@[inline] instance instByteReprProd (X Y : Type) {nX nY : Nat} [ByteRepr X nX] [ByteRepr Y nY] :
    ByteRepr (X × Y) (ByteRepr.prodSize nX (alignOf X) nY (alignOf Y)) :=
  ByteRepr.Internal.prodByteRepr X Y

open Bytes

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

@[inline] instance : ByteRepr Int8 1 := .ofEquiv Int8.toUInt8 Int8.ofUInt8 (fun _ => rfl)

@[inline] instance : ByteRepr Int16 2 := .ofEquiv Int16.toUInt16 Int16.ofUInt16 (fun _ => rfl)

@[inline] instance : ByteRepr Int32 4 := .ofEquiv Int32.toUInt32 Int32.ofUInt32 (fun _ => rfl)

@[inline] instance : ByteRepr Int64 8 := .ofEquiv Int64.toUInt64 Int64.ofUInt64 (fun _ => rfl)

/-- The pair `(re, im)`: `re` at `off`, `im` at `off + 8`, aligned like `Float64`. -/
@[inline] instance : ByteRepr Complex64 16 :=
  .ofEquiv (U := Float64 × Float64) (fun z => (z.re, z.im)) (fun p => ⟨p.1, p.2⟩) (fun _ => rfl)

/-- The pair `(re, im)`: `re` at `off`, `im` at `off + 4`, aligned like `Float32`. -/
@[inline] instance : ByteRepr Complex32 8 :=
  .ofEquiv (U := Float32 × Float32) (fun z => (z.re, z.im)) (fun p => ⟨p.1, p.2⟩) (fun _ => rfl)

end NumLean
