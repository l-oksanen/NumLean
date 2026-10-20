module

public import Init.Data.ByteArray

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
* `uread` / `uwrite`: element-indexed `USize` fast paths. They default to `read`/`write` at
  `i * n`. Scalar instances override them with inline C.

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
  /-- Read element `i`, i.e. the bytes at `i * n`. -/
  uread : (bs : ByteArray) → (i : USize) → i.toNat * n + n ≤ bs.size → X :=
    fun bs i h => read bs (i.toNat * n) h
  uread_eq : ∀ {bs i h}, uread bs i h = read bs (i.toNat * n) h := by intros; rfl
  /-- Write element `i`, i.e. the bytes at `i * n`. -/
  uwrite : (bs : ByteArray) → (i : USize) → X → i.toNat * n + n ≤ bs.size → ByteArray :=
    fun bs i x h => write bs (i.toNat * n) x h
  uwrite_eq : ∀ {bs i x h}, uwrite bs i x h = write bs (i.toNat * n) x h := by intros; rfl

namespace ByteRepr

attribute [simp] size_write

@[simp] theorem size_uwrite {X : Type} {n : Nat} [ByteRepr X n] {bs : ByteArray} {i : USize} {x : X}
    {h : i.toNat * n + n ≤ bs.size} : (uwrite bs i x h).size = bs.size := by
  rw [uwrite_eq, size_write]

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
def roundUp (a b : Nat) : Nat := a + (b - a % b) % b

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

instance (k : Nat) : ByteRepr (Uninitialized k) k where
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
def prodSize (nX aX nY aY : Nat) : Nat :=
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

open ByteRepr in
/-- C layout of a pair: `fst` at offset `0`, `snd` at `roundUp nX (alignOf Y)`. Padding is never
touched. -/
instance (X Y : Type) {nX nY : Nat} [ByteRepr X nX] [ByteRepr Y nY] :
    ByteRepr (X × Y) (prodSize nX (alignOf X) nY (alignOf Y)) where
  align := max (alignOf X) (alignOf Y)
  read bs off h := (ByteRepr.read bs off (by have := le_prodSize_fst nX (alignOf X) nY (alignOf Y); omega),
    ByteRepr.read bs (off + roundUp nX (alignOf Y))
      (by have := le_prodSize_snd nX (alignOf X) nY (alignOf Y); omega))
  write bs off x h :=
    ByteRepr.write
      (ByteRepr.write bs off x.1 (by have := le_prodSize_fst nX (alignOf X) nY (alignOf Y); omega))
      (off + roundUp nX (alignOf Y)) x.2
      (by have := le_prodSize_snd nX (alignOf X) nY (alignOf Y); simp; omega)
  size_write := by simp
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
