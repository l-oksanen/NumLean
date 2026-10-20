module

public import NumLean.Interfaces.ByteRepr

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
example (bs : ByteArray) (i : USize) (h : i.toNat * 3 + 3 ≤ bs.size) :
    ByteRepr.uread (X := Uninitialized 3) bs i h = ByteRepr.read bs (i.toNat * 3) h :=
  ByteRepr.uread_eq

end NumLean.Tests.ByteRepr
