/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# Compiled storage code against its logical definitions

The inputs on which the adversarial project NumLeanNativeFalse found the compiled storage code to
disagree with the logical definitions (so that `native_decide` could prove `False`). Every check
compares the compiled code with a plain copy of the logical body, both at elaboration (`#guard`, the
interpreter, which calls the compiled library) and in the test executable (`run`). Two of them are
not closed; their disagreement is pinned, so that a change of either side shows here.

* **The bytes of a `NaN`** (`Bytes.writeFloat`, `Bytes.writeFloat32` and their `USize` variants):
  not closed. Logically the bytes of `toBits`, the canonical `NaN` for every `NaN`; at run time a
  memcpy, which keeps the sign of a negated `NaN` (the module docstring of
  `NumLean/Storage/Internal/Native.lean` says why). Pinned; every other value agrees, and a
  `Buffer`, which decodes its bytes as floats, agrees on the `NaN`s too.
* **The element size of a `ByteRepr`** (`ByteRepr.nUSize`): an instance whose `nUSize` is not its
  size does not elaborate (`nUSize_eq`), and an element larger than half the address space gives
  no element in a byte array: `Buffer.getD` gives the default.
* **A storage in no memory** (`fitsWord`): not closed; `fitsWord` is trusted to be `true` for every
  storage that compiled code reads, and the docstring of `fitsWord` says why the lazy `ArrayType`
  here (a number `n` standing for `n` units) breaks it. The disagreement is pinned.
* **A block written past its function or its storage** (`HasFlatRepr.writeFlat`): positions past
  the domain of the block function or past the storage are skipped; `SmallTensor.writeFlat` takes
  the bound of its block.
-/

@[expose] public section

namespace NumLean.Tests.CompiledAgreement

open NumLean

/-! ### Bytes of a `NaN` -/

def bytes8 : ByteArray := ⟨Array.replicate 8 0⟩
def bytes4 : ByteArray := ⟨Array.replicate 4 0⟩
theorem size_bytes8 : bytes8.size = 8 := rfl
theorem size_bytes4 : bytes4.size = 4 := rfl

/-- A `NaN` with the sign bit set: core's `NaN`, negated at run time. -/
@[noinline] def negNaN64 (u : Unit) : Float :=
  -(Float.ofBits (0x7ff8000000000000 + (if u == () then 0 else 1)))
@[noinline] def negNaN32 (u : Unit) : Float32 :=
  -(Float32.ofBits (0x7fc00000 + (if u == () then 0 else 1)))
/-- A `NaN` with a payload, from its bits. -/
@[noinline] def payloadNaN64 (u : Unit) : Float := Float.ofBits (0xfff0000000000123 + (if u == () then 0 else 1))
@[noinline] def payloadNaN32 (u : Unit) : Float32 := Float32.ofBits (0xff800123 + (if u == () then 0 else 1))

/-- The 8 bytes stored by `writeFloat` read back as a `UInt64`, against `toBits`. -/
def agree64 (x : Float) : Bool :=
  Bytes.readUInt64 (Bytes.writeFloat bytes8 0 x (by rw [size_bytes8])) 0
      (by rw [Bytes.size_writeFloat, size_bytes8]) == x.toBits &&
  Bytes.ureadUInt64 (Bytes.uwriteFloat bytes8 0 x (by rw [size_bytes8]; decide)) 0
      (by rw [Bytes.size_uwriteFloat, size_bytes8]; decide) == x.toBits

/-- The 4 bytes stored by `writeFloat32` read back as a `UInt32`, against `toBits`. -/
def agree32 (x : Float32) : Bool :=
  Bytes.readUInt32 (Bytes.writeFloat32 bytes4 0 x (by rw [size_bytes4])) 0
      (by rw [Bytes.size_writeFloat32, size_bytes4]) == x.toBits &&
  Bytes.ureadUInt32 (Bytes.uwriteFloat32 bytes4 0 x (by rw [size_bytes4]; decide)) 0
      (by rw [Bytes.size_uwriteFloat32, size_bytes4]; decide) == x.toBits

/-- The values that agree: the canonical `NaN`, signed zeros, infinities, a normal and a subnormal
number. -/
def floats64 (u : Unit) : List Float :=
  [Float.ofBits (0x7ff8000000000000 + (if u == () then 0 else 1)), -0.0, 0.0, 1.0 / 0.0,
    -1.0 / 0.0, 1.5, Float.ofBits 1]
def floats32 (u : Unit) : List Float32 :=
  [Float32.ofBits (0x7fc00000 + (if u == () then 0 else 1)), -0.0, 0.0, 1.0 / 0.0, -1.0 / 0.0, 1.5,
    Float32.ofBits 1]

/-- Through a buffer, a `NaN` with the sign bit set or with a payload: the decoded element has the
bits of `toBits` of the value written. -/
def bufferAgree64 (u : Unit) : Bool :=
  [negNaN64 u, payloadNaN64 u].all fun x =>
    let xs : Buffer Float64 := (Buffer.ofArray #[(0 : Float64)]).set! 0 x
    xs.toArray.map Float.toBits == #[x.toBits]

def bufferAgree32 (u : Unit) : Bool :=
  [negNaN32 u, payloadNaN32 u].all fun x =>
    let xs : Buffer Float32 := (Buffer.ofArray #[(0 : Float32)]).set! 0 x
    xs.toArray.map Float32.toBits == #[x.toBits]

#guard (floats64 ()).all agree64
#guard (floats32 ()).all agree32
#guard (negNaN64 ()).toBits == 0x7ff8000000000000
#guard bufferAgree64 ()
#guard bufferAgree32 ()

/-! Not closed (the trusted assumption of `Bytes.writeFloat`): in compiled code the bytes of a `NaN`
with the sign bit set or with a payload, read back as an integer, are not those of `toBits` (`run`
checks it). -/

/-! ### The element size of a `ByteRepr` -/

/-- A byte. -/
structure B where
  v : UInt8
  deriving DecidableEq, Repr, Inhabited

-- An instance whose `nUSize`, the element size of the compiled reads, is not its size: it does
-- not elaborate, since `nUSize_eq` fixes `nUSize`.
/--
error: Type mismatch
  ByteRepr.nUSize_eq
has type
  ByteRepr.nUSize B = Bytes.wordOf 1
but is expected to have type
  0 = Bytes.wordOf 1
-/
#guard_msgs in
example : ByteRepr B 1 :=
  { ByteRepr.ofEquiv B.v B.mk (fun _ => rfl) with nUSize := 0 }

instance instByteReprB : ByteRepr B 1 := ByteRepr.ofEquiv B.v B.mk (fun _ => rfl)

def twoBytes : Buffer B := Buffer.ofArray #[⟨1⟩, ⟨2⟩]

#guard (twoBytes.getD 1 ⟨0⟩).v == 2
#guard (twoBytes.get! 1).v == 2

/-- An element of `2 ^ 64 + 1` bytes: no byte array in memory holds one, so a buffer of one byte has
no element and `getD` gives the default (an element size taken modulo the word size would be `1`). -/
def hugeElem : Buffer (UInt8 × Uninitialized (2 ^ 64)) := Buffer.ofByteArray ⟨#[7]⟩

#guard (hugeElem.getD 0 (3, ())).1 == 3
#guard hugeElem.size == 0

/-! ### A storage in no memory -/

/-- An `ArrayType` from an equivalence with `Array`: every operation through the array, every law
from the round trip, and `size` given with its proof (so that it need not build the array). -/
@[reducible] def arrayTypeOfEquiv {Ks K : Type} (toA : Ks → Array K) (ofA : Array K → Ks)
    (to_of : ∀ a, toA (ofA a) = a) (of_to : ∀ xs, ofA (toA xs) = xs) (size : Ks → Nat)
    (size_eq : ∀ xs, size xs = (toA xs).size) : ArrayType Ks K where
  toArray := toA
  ofArray := ofA
  toArray_ofArray := to_of
  ofArray_toArray := of_to
  size := size
  size_eq := size_eq
  get xs i h := (toA xs)[i]'(by rw [← size_eq]; exact h)
  get_eq _ _ _ := rfl
  uget xs i h := (toA xs)[i.toNat]'(by rw [← size_eq]; exact h)
  uget_eq _ _ _ := rfl
  set xs i x h := ofA ((toA xs).set i x (by rw [← size_eq]; exact h))
  toArray_set _ _ _ _ := to_of _
  uset xs i x h := ofA ((toA xs).set i.toNat x (by rw [← size_eq]; exact h))
  uset_eq _ _ _ _ := rfl
  push xs x := ofA ((toA xs).push x)
  toArray_push _ _ := to_of _
  pop xs := ofA (toA xs).pop
  toArray_pop _ := to_of _
  append xs ys := ofA (toA xs ++ toA ys)
  toArray_append _ _ := to_of _
  swap xs i j hi hj := ofA ((toA xs).swap i j (by rw [← size_eq]; exact hi) (by rw [← size_eq]; exact hj))
  toArray_swap _ _ _ _ _ := to_of _
  replicate m x := ofA (Array.replicate m x)
  toArray_replicate _ _ := to_of _
  emptyWithCapacity _ := ofA #[]
  toArray_emptyWithCapacity _ := to_of _
  copyRange src srcOff dst dstOff len _ _ :=
    ofA ((toA dst).extract 0 dstOff ++ (toA src).extract srcOff (srcOff + len) ++
      (toA dst).extract (dstOff + len) (size dst))
  toArray_copyRange _ _ _ _ _ _ _ := to_of _
  ofFn m f := ofA (Array.ofFn f)
  toArray_ofFn _ _ := to_of _
  toArray_ofFnBlocks_size := by intros; simp [to_of]
  getElem_toArray_ofFnBlocks _ _ _ f g i j := by
    simp only [to_of, Array.getElem_ofFn]; exact ArrayType.flatten_block_index f g i j

/-- **A lazy array of units**: the number `n` is the array of `n` units. Lawful; it holds any
length without memory. -/
instance instArrayTypeLazy : ArrayType Nat Unit :=
  arrayTypeOfEquiv (fun n => Array.replicate n ()) Array.size
    (fun a => by ext i h₁ h₂; simp)
    (fun n => by simp) id (fun n => by simp)

/-- `fitsWord` of an array in memory, at run time, against its logical definition. -/
def fitsAgree (n : Nat) : Bool :=
  fitsWord (Array.replicate n (0 : Nat)) == decide (n < USize.size / 2)

#guard fitsAgree 0
#guard fitsAgree 5

/-! Not closed, and documented as the assumption of `fitsWord`: on the lazy storage of `2 ^ 64`
units the run-time `fitsWord` is `true` and the logical one `false`. Pinned, so that a change of
either side shows here. -/
#guard fitsWord (K := Unit) (2 ^ 64 : Nat) == true
example : fitsWord (K := Unit) (2 ^ 64 : Nat) = false := by
  simp only [fitsWord, ArrayType.size, id]
  rcases USize.size_eq with h | h <;> rw [h] <;> decide

/-! ### `uninit/through-fits-word` (NumLeanNativeFalse): the same belief, through `withUninit`

`Buffer.withUninit m f hf` runs `f` on memory that is not initialised when `f` does not depend on the contents
for the logic. `peek` is such a function only because of `fitsWord` of the lazy storage, so at run time it reads
the middle entry, which an earlier allocation left (`Storage/Uninit.lean`, "What it rests on besides"). Documented,
not closed (`fitsWord` in `Storage/HasFlatRepr.lean` says what an exact test costs): the input elaborates. -/

/-- The middle entry of the buffer, as bits, if the lazy storage of `2 ^ 64` units fits a word; `0` otherwise. -/
def peek (m : Nat) (xs : Buffer Float32) (_ : xs.size = m) : UInt32 :=
  if fitsWord (K := Unit) (2 ^ 64 : Nat) then (xs.getD (m / 2) 0).toBits else 0

/-- `peek` is constant for the logic: `fitsWord` of the lazy storage is `false`. -/
theorem peek_const (m : Nat) (xs ys : Buffer Float32) (hx : xs.size = m) (hy : ys.size = m) :
    peek m xs hx = peek m ys hy := by
  have h : fitsWord (K := Unit) (2 ^ 64 : Nat) = false := by
    simp only [fitsWord, ArrayType.size, id]
    rcases USize.size_eq with e | e <;> rw [e] <;> decide
  simp only [peek, h]
  rfl

/-- `withUninit` accepts it. -/
example (m : Nat) : UInt32 := Buffer.withUninit (K := Float32) m (peek m) (peek_const m)

/-! ### A block written past its function or its storage -/

/-- The logical body of `HasFlatRepr.writeFlat`, copied. -/
def writeFlatSpec {Ks : Type} {K : Type} [ArrayType Ks K] {n : Nat} (g : Fin n → K) (ks : Ks)
    (off : Nat) : Nat → Ks
  | 0 => ks
  | j + 1 =>
    let ks' := writeFlatSpec g ks off j
    if h : j < n ∧ off + j < ArrayType.size ks' then ArrayType.set ks' (off + j) (g ⟨j, h.1⟩) h.2
    else ks'

/-- The function of the block: its argument's value, plus 5. -/
def g1 (i : Fin 1) : Float := Float.ofNat i.val + 5

def zeros3 (u : Unit) : Array Float := if u == () then #[0, 0, 0] else #[]

/-- `writeFlat` at run time against its logical body, over the offsets and lengths that reach past
the function (`j > 1`) and past the storage (`off + j > 3`). -/
def writeFlatAgrees (u : Unit) : Bool :=
  (List.range 6).all fun off => (List.range 6).all fun j =>
    HasFlatRepr.writeFlat g1 (zeros3 u) off j == writeFlatSpec g1 (zeros3 u) off j

/-- The small tensor `[1, 2]`. -/
def st2 : Float^⟦2⟧ := ⊞ i => (i.val + 1 : Nat).toFloat

/-- `SmallTensor.writeFlat` (straight-line at a covered shape) at every offset where the block is
in range, against its logical body. A block out of range is not expressible: `writeFlat` takes the
bound. -/
def smallWriteFlatAgrees (u : Unit) : Bool :=
  (List.range 2).all fun off =>
    if h : off + 2 ≤ ArrayType.size (zeros3 u) then
      SmallTensor.writeFlat (zeros3 u) off st2 h ==
        writeFlatSpec (SmallTensor.getFlat st2) (zeros3 u) off 2
    else false

#guard writeFlatAgrees ()
#guard smallWriteFlatAgrees ()
#guard HasFlatRepr.writeFlat g1 (zeros3 ()) 0 2 == #[5, 0, 0]

/-! ### The test executable -/

def all : List (String × Bool) := [
  ("float bytes (Float64)", (floats64 ()).all agree64),
  ("float bytes (Float32)", (floats32 ()).all agree32),
  ("NaN bytes through a Buffer", bufferAgree64 () && bufferAgree32 ()),
  ("NaN bytes, the documented disagreement", !(agree64 (negNaN64 ())) && !(agree32 (negNaN32 ()))),
  ("element size: getD", (twoBytes.getD 1 ⟨0⟩).v == 2),
  ("element size: get!", (twoBytes.get! 1).v == 2),
  ("element size past the word", (hugeElem.getD 0 (3, ())).1 == 3),
  ("fitsWord of an array in memory", [0, 5, 1000].all fitsAgree),
  ("fitsWord of the lazy storage, the documented disagreement",
    fitsWord (K := Unit) (2 ^ 64 : Nat) == true),
  ("writeFlat past its function and its storage", writeFlatAgrees ()),
  ("SmallTensor.writeFlat", smallWriteFlatAgrees ())]

def run : IO Unit := do
  for (name, ok) in all do
    unless ok do throw (IO.userError s!"compiled agreement test failed: {name}")
  IO.println "compiled agreement tests passed"

end NumLean.Tests.CompiledAgreement
