/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.ByteRepr
public import NumLean.Storage.ByteReprLemmas

/-!
# The `ByteRepr` encoding of products

`X × Y` is laid out like a C struct `{ X fst; Y snd; }`: `fst` at offset `0`, `snd` at
`roundUp nX (alignOf Y)`, alignment `max aX aY`, and the size `ByteRepr.prodSize` is padded to a
multiple of the alignment. The specification (`ByteRepr.prodReadSpec`, `ByteRepr.prodWriteSpec`),
the `USize` fast paths with their `unsafe` implementations (`ByteRepr.prodUread`,
`ByteRepr.prodUwrite`, `ByteRepr.prodRead`, `ByteRepr.prodWrite`) and the instance
`ByteRepr (X × Y)`. It serves the class `ByteRepr` in `NumLean/Storage/ByteRepr.lean`; the lemmas it
uses are in `NumLean/Storage/ByteReprLemmas.lean`.
-/

@[expose] public section

namespace NumLean

namespace ByteRepr

/-! ### Products -/

/-- Size of the C struct `{ X fst; Y snd; }` with fields of sizes `nX`, `nY` and alignments
`aX`, `aY`: `snd` sits at `roundUp nX aY` and the total is padded to `max aX aY`. -/
@[inline] def prodSize (nX aX nY aY : Nat) : Nat :=
  roundUp (roundUp nX aY + nY) (max aX aY)

theorem le_prodSize_fst (nX aX nY aY : Nat) : nX ≤ prodSize nX aX nY aY :=
  Nat.le_trans (le_roundUp nX aY)
    (Nat.le_trans (Nat.le_add_right _ _) (le_roundUp _ _))

theorem le_prodSize_snd (nX aX nY aY : Nat) :
    roundUp nX aY + nY ≤ prodSize nX aX nY aY :=
  le_roundUp _ _

instance (nX aX nY aY : Nat) [NeZero nX] : NeZero (prodSize nX aX nY aY) :=
  ⟨by have := le_prodSize_fst nX aX nY aY; have := NeZero.ne nX; omega⟩

end ByteRepr

namespace ByteRepr

variable {X Y : Type} {nX nY : Nat} [ByteRepr X nX] [ByteRepr Y nY]

/-- `read` of the pair `{ X fst; Y snd; }` at `off`. -/
@[inline] def prodReadSpec (bs : ByteArray) (off : Nat)
    (h : off + prodSize nX (alignOf X) nY (alignOf Y) ≤ bs.size) : X × Y :=
  (read bs off (by have := le_prodSize_fst nX (alignOf X) nY (alignOf Y); omega),
    read bs (off + roundUp nX (alignOf Y))
      (by have := le_prodSize_snd nX (alignOf X) nY (alignOf Y); omega))

/-- `write` of the pair `{ X fst; Y snd; }` at `off`. -/
@[inline] def prodWriteSpec (bs : ByteArray) (off : Nat) (x : X × Y)
    (h : off + prodSize nX (alignOf X) nY (alignOf Y) ≤ bs.size) : ByteArray :=
  write (write bs off x.1 (by have := le_prodSize_fst nX (alignOf X) nY (alignOf Y); omega))
    (off + roundUp nX (alignOf Y)) x.2
    (by have := le_prodSize_snd nX (alignOf X) nY (alignOf Y); simp; omega)

/-- The components' `uread` at `off` and `off + roundUp nX (alignOf Y)`, in `USize`.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def prodUreadImpl (bs : ByteArray) (off : USize)
    (_h : off.toNat + prodSize nX (alignOf X) nY (alignOf Y) ≤ bs.size) : X × Y :=
  (uread bs off lcProof, uread bs (off + (roundUp nX (alignOf Y)).toUSize) lcProof)

/-- `uread` of a pair: logically `prodRead` at `off.toNat`. -/
@[implemented_by prodUreadImpl] def prodUread (bs : ByteArray) (off : USize)
    (h : off.toNat + prodSize nX (alignOf X) nY (alignOf Y) ≤ bs.size) : X × Y :=
  prodReadSpec bs off.toNat h

/-- The components' `uwrite` at `off` and `off + roundUp nX (alignOf Y)`, in `USize`.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def prodUwriteImpl (bs : ByteArray) (off : USize) (x : X × Y)
    (_h : off.toNat + prodSize nX (alignOf X) nY (alignOf Y) ≤ bs.size) : ByteArray :=
  uwrite (uwrite bs off x.1 lcProof) (off + (roundUp nX (alignOf Y)).toUSize) x.2 lcProof

/-- `uwrite` of a pair: logically `prodWrite` at `off.toNat`. -/
@[implemented_by prodUwriteImpl] def prodUwrite (bs : ByteArray) (off : USize) (x : X × Y)
    (h : off.toNat + prodSize nX (alignOf X) nY (alignOf Y) ≤ bs.size) : ByteArray :=
  prodWriteSpec bs off.toNat x h

/-- `prodUread` at `off.toUSize`: one conversion, then `USize` offsets.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def prodReadImpl (bs : ByteArray) (off : Nat)
    (_h : off + prodSize nX (alignOf X) nY (alignOf Y) ≤ bs.size) : X × Y :=
  prodUread bs off.toUSize lcProof

/-- `read` of a pair at a `Nat` offset; at run time `prodUread`. -/
@[implemented_by prodReadImpl] def prodRead (bs : ByteArray) (off : Nat)
    (h : off + prodSize nX (alignOf X) nY (alignOf Y) ≤ bs.size) : X × Y :=
  prodReadSpec bs off h

/-- `prodUwrite` at `off.toUSize`: one conversion, then `USize` offsets.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def prodWriteImpl (bs : ByteArray) (off : Nat) (x : X × Y)
    (_h : off + prodSize nX (alignOf X) nY (alignOf Y) ≤ bs.size) : ByteArray :=
  prodUwrite bs off.toUSize x lcProof

/-- `write` of a pair at a `Nat` offset; at run time `prodUwrite`. -/
@[implemented_by prodWriteImpl] def prodWrite (bs : ByteArray) (off : Nat) (x : X × Y)
    (h : off + prodSize nX (alignOf X) nY (alignOf Y) ≤ bs.size) : ByteArray :=
  prodWriteSpec bs off x h

end ByteRepr

open ByteRepr in
/-- The construction of the instance `ByteRepr (X × Y)` (declared in `Storage/ByteRepr/Instances.lean`).
C layout of a pair: `fst` at offset `0`, `snd` at `roundUp nX (alignOf Y)`. Padding is never
touched. `@[inline]` so that the compiler sees the components' instances and folds the layout
arithmetic into constants. -/
@[inline, instance_reducible] def ByteRepr.Internal.prodByteRepr (X Y : Type) {nX nY : Nat} [ByteRepr X nX]
    [ByteRepr Y nY] : ByteRepr (X × Y) (prodSize nX (alignOf X) nY (alignOf Y)) where
  align := max (alignOf X) (alignOf Y)
  read := prodRead
  write := prodWrite
  uread := prodUread
  uwrite := prodUwrite
  size_write := by simp [prodWrite, prodWriteSpec]
  read_write := by
    intro bs off x h
    refine Prod.ext ?_ ?_
    · have := le_roundUp nX (alignOf Y)
      exact Eq.trans (ByteRepr.read_write_of_disjoint (W := Y) _ _ (Or.inl (by omega)))
        ByteRepr.read_write
    · exact ByteRepr.read_write
  getElem?_write_of_disjoint := by
    intro bs off x h j hj
    have h₁ := le_prodSize_fst nX (alignOf X) nY (alignOf Y)
    have h₂ := le_prodSize_snd nX (alignOf X) nY (alignOf Y)
    exact (ByteRepr.getElem?_write_of_disjoint (by omega)).trans
      (ByteRepr.getElem?_write_of_disjoint (by omega))
  read_congr_offset := by
    intro bs bs' off off' h h' hj
    have h₁ := le_prodSize_fst nX (alignOf X) nY (alignOf Y)
    have h₂ := le_prodSize_snd nX (alignOf X) nY (alignOf Y)
    refine Prod.ext ?_ ?_
    · exact ByteRepr.read_congr_offset fun j hj' => hj j (by omega)
    · exact ByteRepr.read_congr_offset fun j hj' => by
        have := hj (roundUp nX (alignOf Y) + j) (by omega)
        rwa [← Nat.add_assoc, ← Nat.add_assoc] at this

end NumLean
