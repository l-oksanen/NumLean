/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.ByteArray
public import NumLean.Storage.Internal.Native

/-!
# `ByteRepr`: fixed-size byte encodings of values

`ByteRepr X n` says that a value of `X` is stored in `n` bytes of a `ByteArray`. It is the element
encoding of `Buffer`. The class carries the operations and the laws that make a buffer behave like
an array of `X`:

* `read` / `write` access `n` bytes at a byte offset, with bounds proofs;
* `size_write`, `read_write`, `getElem?_write_of_disjoint`: the size is unchanged, reading what was
  written returns it, and other bytes are unchanged;
* `read_congr_offset`: a read depends only on its `n` bytes, not on their offset (`read_congr` is
  the same-offset case);
* `align`: the alignment of `X`, data used by the C-style layout of products;
* `uread` / `uwrite`: the fast paths at a `USize` byte offset. They default to `read`/`write` at
  `off.toNat`. Scalar instances override them with inline C; products (and the complex types)
  compose their components' fast paths at `USize` offsets, so no `Nat` arithmetic and no boxing
  happens at run time.

Laws only go in the read-after-write direction. There is deliberately no `write (read bs) = bs`:
padding bytes and non-canonical `NaN` patterns are not preserved by `read`.

`n = 0` is allowed here; `Buffer` additionally requires `[NeZero n]`.

This file also has `byteSize` and `alignOf`, the rounding `roundUp` (with `roundUpImpl` and its
`@[csimp]` lemma `roundUp_eq_roundUpImpl`, which must be visible wherever `roundUp` is compiled),
the padding type `Uninitialized k` (`k` bytes, reads give `()`, writes change nothing) and the
builder `ByteRepr.ofEquiv` (an encoding through a left inverse of an encoded type).

## Where the rest is

* The lemmas (`size_uwrite`, `read_congr`, `read_eq_of_offset_eq`, `read_write_of_disjoint` and the
  `roundUp` lemmas) are in `NumLean/Storage/ByteReprLemmas.lean`.
* The element access that `Buffer` uses (`ureadElem`/`uwriteElem` at a `USize` index,
  `readElem`/`writeElem` at a `Nat` index, with their `unsafe` implementations) is in
  `NumLean/Storage/Internal/ByteReprElem.lean`.
* `X × Y` is laid out like a C struct `{ X fst; Y snd; }`: `fst` at offset `0`, `snd` at
  `roundUp nX (alignOf Y)`, alignment `max aX aY`, and the size is padded to a multiple of the
  alignment (`Float64 × Int8` is 16 bytes, `Float32 × Int8` is 8; `Tests/Storage/ByteRepr.lean`). Padding bytes are never written and never read. `X × Y × Z = X × (Y × Z)` is laid out
  as the nested C struct `{ X; struct { Y; Z; } }`, with the inner struct padded to its own
  alignment. The encoding (`prodSize`, `prodRead`, `prodWrite`, the instance `ByteRepr (X × Y)`) is
  in `NumLean/Storage/Internal/ByteReprProd.lean`.
* The scalar instances (`UInt8` to `UInt64`, `Int8` to `Int64`, `Float32`, `Float64`, `Complex32`,
  `Complex64`) are in `NumLean/Storage/ByteRepr/Instances.lean`; the native little-endian
  accessors they use are in `NumLean/Storage/Internal/Native.lean`, with their lemmas in
  `NumLean/Storage/Internal/NativeLemmas.lean`.
-/

@[expose] public section

namespace NumLean

/-- `ByteRepr X n`: values of `X` are encoded in `n` bytes. -/
class ByteRepr (X : Type) (n : outParam Nat) where
  /-- Alignment of `X` in bytes, used by the product layout. -/
  align : Nat
  /-- Decode the `n` bytes at `off`. -/
  read : (bs : ByteArray) → (off : Nat) → off + n ≤ bs.size → X
  /-- Encode `x` into the `n` bytes at `off`. -/
  write : (bs : ByteArray) → (off : Nat) → X → off + n ≤ bs.size → ByteArray
  size_write : ∀ {bs off x h}, (write bs off x h).size = bs.size
  read_write : ∀ {bs off x h},
    read (write bs off x h) off (by simpa [size_write] using h) = x
  getElem?_write_of_disjoint : ∀ {bs off x h j},
    j < off ∨ off + n ≤ j → (write bs off x h)[j]? = bs[j]?
  /-- A read depends only on its `n` bytes, wherever they are: the encoding does not depend on
  the offset. -/
  read_congr_offset : ∀ {bs bs' : ByteArray} {off off' : Nat} {h : off + n ≤ bs.size}
    {h' : off' + n ≤ bs'.size},
    (∀ j, j < n → bs[off + j]? = bs'[off' + j]?) → read bs off h = read bs' off' h'
  /-- `read` at a `USize` byte offset. -/
  uread : (bs : ByteArray) → (off : USize) → off.toNat + n ≤ bs.size → X :=
    fun bs off h => read bs off.toNat h
  uread_eq : ∀ {bs off h}, uread bs off h = read bs off.toNat h := by intros; rfl
  /-- `write` at a `USize` byte offset. -/
  uwrite : (bs : ByteArray) → (off : USize) → X → off.toNat + n ≤ bs.size → ByteArray :=
    fun bs off x h => write bs off.toNat x h
  uwrite_eq : ∀ {bs off x h}, uwrite bs off x h = write bs off.toNat x h := by intros; rfl
  /-- `n` as a `USize`, for the offset arithmetic and the bounds tests of the `unsafe` run-time
  implementations (`ureadElem`, `Buffer.getD`, `Buffer` loops): `Bytes.wordOf n`, which is `n` when
  `n < USize.size` and `0` otherwise (`nUSize_eq`), so the bounds test `i < size / nUSize` of
  compiled code is the logical `i < size / n` on every byte array in memory (a larger `n` has no
  element in one, and `0` makes the test fail). Being a field of the (inlined) instance, it is a
  literal in specialised loops, where `n` itself is a run-time `Nat` argument. -/
  nUSize : USize := Bytes.wordOf n
  nUSize_eq : nUSize = Bytes.wordOf n := by rfl

namespace ByteRepr

attribute [simp] size_write

/-- Size in bytes of an element of `X`. -/
abbrev byteSize (X : Type) {n : Nat} [ByteRepr X n] : Nat := n

/-- Alignment in bytes of `X`. -/
abbrev alignOf (X : Type) {n : Nat} [ByteRepr X n] : Nat := align (X := X)

/-! ### Rounding up to a multiple -/

/-- Round `a` up to the next multiple of `b`; `roundUp a 0 = a`. -/
@[inline] def roundUp (a b : Nat) : Nat := a + (b - a % b) % b

/-- `roundUp` without `%` (`a % b = a - b * (a / b)`): the compiler folds `+`, `-`, `*`, `/` of
literals but not `%`, so with this form a layout offset such as `roundUp 8 (alignOf Int8)` is a
constant in the generated code. -/
@[inline] def roundUpImpl (a b : Nat) : Nat :=
  let m := b - (a - b * (a / b))
  a + (m - b * (m / b))

@[csimp] theorem roundUp_eq_roundUpImpl : @roundUp = @roundUpImpl := by
  funext a b
  simp only [roundUp, roundUpImpl, Nat.mod_eq_sub_mul_div]

end ByteRepr

set_option linter.unusedVariables false in
/-- `k` bytes of padding: reads give `()`, writes change nothing. -/
def Uninitialized (k : Nat) := Unit

instance (k : Nat) : Inhabited (Uninitialized k) := inferInstanceAs (Inhabited Unit)
instance (k : Nat) : DecidableEq (Uninitialized k) := inferInstanceAs (DecidableEq Unit)
instance (k : Nat) : Repr (Uninitialized k) := ⟨fun _ _ => "Uninitialized"⟩

@[inline] instance (k : Nat) : ByteRepr (Uninitialized k) k where
  align := 1
  read _ _ _ := ()
  write bs _ _ _ := bs
  size_write := rfl
  read_write := rfl
  getElem?_write_of_disjoint _ := rfl
  read_congr_offset _ := rfl

/-! ### Builders -/

namespace ByteRepr

section OfEquiv

variable {X U : Type} {n : Nat} [ByteRepr U n]

/-- `X` stored as its image under `to` in the encoding of `U`: `read` is `of ∘ read`, `write` is
`write ∘ to`, and the fast paths are those of `U`. `of_to` makes it a left inverse, which is all the
read-after-write law needs. For `Int8/16/32/64` through `UInt8/16/32/64`, where `to` and `of` are
the identity at run time, and for `Complex64`/`Complex32` through the pairs `Float64 × Float64` and
`Float32 × Float32` (`re` at `0`, `im` at the size of the component, by the C layout of products).
`@[inline]`, so that an instance built with it unfolds to `U`'s accessors in a loop. -/
@[instance_reducible, inline] def ofEquiv (to : X → U) (of : U → X) (of_to : ∀ x, of (to x) = x) :
    ByteRepr X n where
  align := alignOf U
  read bs off h := of (read bs off h)
  write bs off x h := write bs off (to x) h
  size_write := size_write (X := U)
  read_write := by
    intro bs off x h
    show of (read _ _ _) = x
    rw [read_write, of_to]
  getElem?_write_of_disjoint hj := getElem?_write_of_disjoint (X := U) hj
  read_congr_offset hj := congrArg of (read_congr_offset (X := U) hj)
  uread bs off h := of (uread bs off h)
  uread_eq := congrArg of (uread_eq (X := U))
  uwrite bs off x h := uwrite bs off (to x) h
  uwrite_eq := uwrite_eq (X := U)

end OfEquiv

end ByteRepr

end NumLean
