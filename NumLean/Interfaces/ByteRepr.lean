module

public import Init.Data.ByteArray
public import NumLean.Data.ByteRepr.Native

@[expose] public section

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
  happens at run time;
* `ureadElem` / `uwriteElem`: element `i`, i.e. `uread`/`uwrite` at byte offset `i * n`, the
  access used by `Buffer`.

Laws only go in the read-after-write direction. There is deliberately no `write (read bs) = bs`:
padding bytes and non-canonical `NaN` patterns are not preserved by `read`.

`n = 0` is allowed here; `Buffer` additionally requires `[NeZero n]`.

## Products

`X × Y` is laid out like a C struct `{ X fst; Y snd; }`: `fst` at offset `0`, `snd` at
`roundUp nX (alignOf Y)`, alignment `max aX aY`, and the size is padded to a multiple of the
alignment. Padding bytes are never written and never read. `X × Y × Z = X × (Y × Z)` is laid out
as the nested C struct `{ X; struct { Y; Z; } }`, with the inner struct padded to its own alignment.
-/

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
  /-- `n` as a `USize`, for the offset arithmetic of the `unsafe` run-time implementations
  (`ureadElem`, `Buffer` loops). It is data with no law; instances keep the default. Being a field
  of the (inlined) instance, it is a literal in specialised loops, where `n` itself is a run-time
  `Nat` argument. -/
  nUSize : USize := n.toUSize

namespace ByteRepr

attribute [simp] size_write

@[simp] theorem size_uwrite {X : Type} {n : Nat} [ByteRepr X n] {bs : ByteArray} {off : USize}
    {x : X} {h : off.toNat + n ≤ bs.size} : (uwrite bs off x h).size = bs.size := by
  rw [uwrite_eq, size_write]

/-! ### `USize` offsets at run time

The logic has no bound on `ByteArray.size`, so `USize` offset arithmetic (`off + c`, `i * n`)
cannot be proved not to wrap. At run time it cannot wrap: a byte array has fewer than
`USize.size` bytes, and every offset below is at most its size. As in core's `Array.forIn'Unsafe`,
the `USize` arithmetic therefore lives in `unsafe` implementations (`implemented_by`, with
`lcProof` for the bounds), and the logical definitions use `Nat` offsets. -/

/-- `uread` at byte offset `i * n`, computed in `USize`.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
@[inline] unsafe def ureadElemImpl {X : Type} {n : Nat} [ByteRepr X n] (bs : ByteArray) (i : USize)
    (_h : i.toNat * n + n ≤ bs.size) : X :=
  uread bs (i * nUSize (X := X)) lcProof

/-- Element `i`: the `n` bytes at `i * n`. -/
@[implemented_by ureadElemImpl] def ureadElem {X : Type} {n : Nat} [ByteRepr X n] (bs : ByteArray)
    (i : USize) (h : i.toNat * n + n ≤ bs.size) : X :=
  read bs (i.toNat * n) h

/-- `uwrite` at byte offset `i * n`, computed in `USize`.
Sound at run time: `_h` bounds the access by the byte size, which is below `USize.size`, so the
`USize` offsets do not wrap (`lcProof`). -/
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

/-- Size in bytes of an element of `X`. -/
abbrev byteSize (X : Type) {n : Nat} [ByteRepr X n] : Nat := n

/-- Alignment in bytes of `X`. -/
abbrev alignOf (X : Type) {n : Nat} [ByteRepr X n] : Nat := align (X := X)

section Laws

variable {X : Type} {n : Nat} [ByteRepr X n]

/-- A read depends only on its `n` bytes. -/
theorem read_congr {bs bs' : ByteArray} {off : Nat} {h : off + n ≤ bs.size}
    {h' : off + n ≤ bs'.size} (hj : ∀ j, off ≤ j → j < off + n → bs[j]? = bs'[j]?) :
    read (X := X) bs off h = read bs' off h' :=
  read_congr_offset fun j hj' => hj (off + j) (Nat.le_add_right _ _) (Nat.add_lt_add_left hj' _)

/-- Reading at equal offsets gives equal values. -/
theorem read_eq_of_offset_eq {bs : ByteArray} {off off' : Nat} (e : off = off')
    (h : off + n ≤ bs.size) (h' : off' + n ≤ bs.size) :
    read (X := X) bs off h = read bs off' h' := by
  subst e; rfl

/-- Reading outside the range written by `write` is unaffected by the write. The written value
may have a different type `W`, encoded in `m` bytes. -/
theorem read_write_of_disjoint {W : Type} {m : Nat} [ByteRepr W m] {bs : ByteArray}
    {off off' : Nat} {w : W}
    (h : off + m ≤ bs.size) (h' : off' + n ≤ bs.size)
    (hd : off' + n ≤ off ∨ off + m ≤ off') :
    read (X := X) (n := n) (write bs off w h) off' (by simpa using h') = read bs off' h' := by
  apply read_congr
  intro j hj₁ hj₂
  apply getElem?_write_of_disjoint
  omega

end Laws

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

@[simp] theorem roundUp_zero_right (a : Nat) : roundUp a 0 = a := by
  simp [roundUp]

theorem le_roundUp (a b : Nat) : a ≤ roundUp a b := by
  unfold roundUp; omega

theorem roundUp_lt (a : Nat) {b : Nat} (hb : 0 < b) : roundUp a b < a + b := by
  unfold roundUp
  have := Nat.mod_lt (b - a % b) hb
  omega

theorem roundUp_le_add (a b : Nat) : roundUp a b ≤ a + b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · exact Nat.le_of_lt (roundUp_lt a hb)

theorem dvd_roundUp (a : Nat) {b : Nat} (hb : 0 < b) : b ∣ roundUp a b := by
  have h₁ := Nat.div_add_mod a b
  have h₂ := Nat.mod_lt a hb
  by_cases hr : a % b = 0
  · unfold roundUp
    simp [hr]
    exact Nat.dvd_of_mod_eq_zero hr
  · refine ⟨a / b + 1, ?_⟩
    unfold roundUp
    rw [Nat.mod_eq_of_lt (by omega), Nat.mul_add, Nat.mul_one]
    omega

theorem roundUp_of_dvd {a b : Nat} (h : b ∣ a) : roundUp a b = a := by
  unfold roundUp
  rw [Nat.mod_eq_zero_of_dvd h]
  simp

/-! ### `Uninitialized` -/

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
/-- C layout of a pair: `fst` at offset `0`, `snd` at `roundUp nX (alignOf Y)`. Padding is never
touched. `@[inline]` so that the compiler sees the components' instances and folds the layout
arithmetic into constants. -/
@[inline] instance (X Y : Type) {nX nY : Nat} [ByteRepr X nX] [ByteRepr Y nY] :
    ByteRepr (X × Y) (prodSize nX (alignOf X) nY (alignOf Y)) where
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
