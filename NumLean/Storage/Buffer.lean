module

public import NumLean.Storage.ByteRepr
public import NumLean.Storage.ByteReprLemmas
public import NumLean.Storage.Internal.ByteReprElem
public import NumLean.Storage.Internal.ByteReprProd
public import NumLean.Storage.Internal.Native
public import NumLean.Storage.Internal.NativeLemmas
public import NumLean.Storage.Internal.ByteReprScalars
public import NumLean.Mathlib.Data.Nat.Block
public import NumLean.Mathlib.Logic.HEq
public import NumLean.Mathlib.Data.UInt

/-!
# `Buffer K`: packed arrays of fixed-size elements over `ByteArray`

`Buffer K` is the quotient of `ByteArray` by `Buffer.Rel K`: two byte arrays are identified when
they hold the same number of elements and decode to the same element at every index. Trailing
bytes (beyond the last whole element), padding bytes and non-canonical `NaN` patterns are therefore
invisible, so extensionality (`Buffer.ext`) and `ofArray ∘ toArray = id` hold for every `K`.

Quotients are erased at run time, so a `Buffer K` is a `ByteArray`. Element access goes through
`ByteRepr.read` / `ByteRepr.ureadElem` (`uread` at the `USize` byte offset `i * n`), inline-C memcpys
for the scalar types and compositions of them for products and complex numbers. The data of a `ByteArray` is at offset 24 of an
8-byte-aligned object, so a buffer is 8-byte aligned and never more: a kernel must not assume more (it
peels to alignment or uses unaligned loads), and there are no shifted layouts and no external objects.
Absolute 16/32/64-byte alignment would need a core change (aligned scalar-array allocation). There is no
`Buffer K → ByteArray` in the logic; `Buffer.unsafeToByteArray` is the reinterpreting view.

This file has the type, `Buffer.ofByteArray`, `Buffer.size`, its `USize` form `Buffer.usize`, the two lifts of a bounded access on
the bytes (`Buffer.liftIdx`, `Buffer.liftSize`), the access `Buffer.get` and `Buffer.uget`, the
spec views `Buffer.toArray` and `Buffer.ofArray`, `Buffer.emptyWithCapacity`, and the checked
access `Buffer.getD`, `Buffer.get!` and `Buffer.getNat!`. The `unsafe` run-time bodies of the
checked access (`getDImpl`, `getBangImpl`, `getNatBangImpl`) stand directly before their
definitions: they take a `Buffer` and use `unsafeToByteArray`, so no `Internal/` file can sit
between the type and them.

The lemmas (`Buffer.ext`, `Buffer.get_ofArray`, `Buffer.toArray_ofArray`, …) and the `Inhabited`
and `Repr` instances are in `NumLean/Storage/BufferLemmas.lean`. The updates and size-changing
operations are in `NumLean/Storage/BufferOps.lean`, the construction and maps in
`NumLean/Storage/BufferBuild.lean`; the `ArrayType` instance is in
`NumLean/Interface/Host/Internal/Buffer.lean`.
-/

@[expose] public section

namespace NumLean

open ByteRepr

namespace Buffer

/-- Two byte arrays represent the same buffer of `K`: they hold the same number of elements and
the elements decoded at `i * n` agree. -/
def Rel (K : Type) {n : Nat} [ByteRepr K n] (a b : ByteArray) : Prop :=
  a.size / n = b.size / n ∧
    ∀ i (ha : i < a.size / n) (hb : i < b.size / n),
      (read a (i * n) (Nat.mul_add_le_of_lt_div ha) : K) =
        read b (i * n) (Nat.mul_add_le_of_lt_div hb)

end Buffer

/-- Packed array of elements of `K`, each stored in `n` bytes as given by `ByteRepr K n`.
At run time it is a `ByteArray`. -/
def Buffer (K : Type) {n : Nat} [ByteRepr K n] [NeZero n] : Type := Quot (Buffer.Rel K)

namespace Buffer

variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

/-- The buffer whose elements are decoded from `bs`; trailing bytes are ignored. -/
@[inline] def ofByteArray (bs : ByteArray) : Buffer K := Quot.mk _ bs

/-- Number of elements. -/
@[inline] def size (xs : Buffer K) : Nat :=
  Quot.lift (fun bs : ByteArray => bs.size / n) (fun _ _ h => h.1) xs

/-- The number of elements of `bs` as a `USize`, by `Nat` arithmetic: the branch of `Buffer.usize` for an
element size that does not divide `2 ^ 32`. Not inlined, so that the dead branch of a `usize` at a
power-of-two size adds no `Nat` operation to the code of the caller. -/
@[noinline] def usizeCold (n : Nat) (bs : @& ByteArray) : USize := (bs.size / n).toUSize

/-- Number of elements, as a `USize`: the byte count `ByteArray.usize` (a load) divided by the element
size, with no `Nat` arithmetic. A plain definition, run as written.

In the logic the byte count is unbounded and `ByteArray.usize` wraps at `USize.size`. When the element
size `n` divides `2 ^ 32` (hence `USize.size`) the wrap cuts whole elements, so the quotient depends only
on the number of elements and the definition respects `Buffer.Rel`. For another `n` it would not (for
`n = 3`, `2 ^ 64 - 1` and `2 ^ 64 + 1` bytes hold the same number of elements), and the `Nat` quotient
`usizeCold` is taken. At a literal `n` (a buffer of `UInt32`, `UInt64`, `Float64`, …) the compiler folds
the test, which is written with `/` and `*` for that reason, and only one branch is left; in code
specialised over a `ByteRepr` instance, where `n` is a run-time argument, the test is computed.
The laws are `Buffer.toNat_usize_le`, and `Buffer.toNat_usize` and `Buffer.usize_eq` when the bytes of
the elements fit a `USize` (`xs.size * n < USize.size`, which holds at run time). -/
@[inline] def usize (xs : @& Buffer K) : USize :=
  Quot.lift (fun bs : ByteArray =>
      if 2 ^ 32 / n * n = 2 ^ 32 ∧ n.toUSize.toNat = n then bs.usize / n.toUSize else usizeCold n bs)
    (fun a b h => by
      by_cases hn : 2 ^ 32 / n * n = 2 ^ 32 ∧ n.toUSize.toNat = n
      · simp only [hn, and_self, ↓reduceIte]
        have hdvd : n ∣ USize.size := USize.dvd_size_of_div_mul_eq hn.1
        have hlt : n < USize.size := hn.2 ▸ USize.toNat_lt_size n.toUSize
        apply USize.toNat_inj.mp
        rw [ByteArray.usize, ByteArray.usize, USize.toNat_toUSize_div_toUSize _ _ hdvd hlt,
          USize.toNat_toUSize_div_toUSize _ _ hdvd hlt, h.1]
      · simp only [hn, ↓reduceIte, usizeCold, h.1]) xs

/-- Lift a bounded access on the bytes to the buffer. The index `i : ι` is in bounds when
`idx i < size xs`. This is the single dependent lift used by `get` and `uget`; it is erased to
`f bs i h` at run time. -/
@[inline] def liftIdx {ι α : Type} (idx : ι → Nat)
    (f : (bs : ByteArray) → (i : ι) → idx i < bs.size / n → α)
    (hf : ∀ a b, Rel K a b → ∀ i ha hb, f a i ha = f b i hb)
    (xs : Buffer K) : (i : ι) → idx i < xs.size → α :=
  Quot.hrecOn (motive := fun xs : Buffer K => (i : ι) → idx i < xs.size → α) xs f
    (fun a b h => heq_of_forall_lt_eq h.1 (hf a b h))

/-- Lift an operation on the bytes that needs a hypothesis `P` on the number of elements (a bound
such as `off + len ≤ size`) to the buffer. Like `liftIdx`, it is erased to `f bs h` at run time. -/
@[inline] def liftSize {α : Type} (P : Nat → Prop) (f : (bs : ByteArray) → P (bs.size / n) → α)
    (hf : ∀ a b, Rel K a b → ∀ ha hb, f a ha = f b hb)
    (xs : Buffer K) : P xs.size → α :=
  Quot.hrecOn (motive := fun xs : Buffer K => P xs.size → α) xs f
    (fun a b h => heq_of_forall_pred_eq h.1 (hf a b h))

/-- Element `i`. -/
@[inline] def get (xs : Buffer K) (i : Nat) (h : i < xs.size) : K :=
  liftIdx (fun i => i) (fun bs i h => readElem bs i (Nat.mul_add_le_of_lt_div h))
    (fun _ _ hab i ha hb => hab.2 i ha hb) xs i h

/-- Element `i`, with a `USize` index. -/
@[inline] def uget (xs : Buffer K) (i : USize) (h : i.toNat < xs.size) : K :=
  liftIdx USize.toNat (fun bs i h => ureadElem bs i (Nat.mul_add_le_of_lt_div h))
    (fun _ _ hab i ha hb => hab.2 i.toNat ha hb) xs i h

/-- The elements as an `Array`: the spec view. -/
def toArray (xs : Buffer K) : Array K :=
  Array.ofFn fun i : Fin xs.size => xs.get i i.2

/-- Write the elements `a[i], a[i+1], …` at `i * n, (i+1) * n, …` of `bs`. -/
def ofArray.loop (a : Array K) (i : Nat) (bs : ByteArray) (hs : bs.size = a.size * n) :
    ByteArray :=
  if hi : i < a.size then
    loop a (i + 1) (write bs (i * n) a[i] (hs ▸ Nat.mul_add_le_mul_of_lt n hi))
      (by rw [size_write]; exact hs)
  else
    bs
termination_by a.size - i

/-- The buffer with the elements of `a`: `a.size * n` zeroed bytes with each element written. -/
def ofArray (a : Array K) : Buffer K :=
  ofByteArray (ofArray.loop a 0 (Bytes.zeros (a.size * n)) (Bytes.size_zeros _))

/-- Empty buffer with room for `c` elements. -/
@[inline] def emptyWithCapacity (c : Nat) : Buffer K :=
  ofByteArray (ByteArray.emptyWithCapacity (c * n))

/-- The bytes of the buffer, reinterpreted.

The result is not a function of the buffer in the logic, which is why this view is `unsafe`:
* padding bytes and trailing bytes are not part of the buffer and may be uninitialised;
* as for `Float.toBits`, the runtime keeps `NaN` payloads while the logic canonicalises them, so
  the bytes of a `NaN` element may differ between buffers that are equal.
Sound only for callers that decode the bytes with `ByteRepr` reads inside the buffer, or pass them to
a C kernel that computes on the decoded values (so that the `NaN` caveat does not reach the logic)
and keeps the size and layout; it is never used to define a logical value from the raw bytes. -/
unsafe def unsafeToByteArray (xs : Buffer K) : ByteArray := unsafeCast xs

/-! ### Checked access at a `Nat` index

`getD` and `get!` are the counterparts of `FloatArray.getD`/`get!`, at the same cost: one scalar
bounds test (`Bytes.ltSizeDiv`, the test of core's `lean_float_array_get`) and the unchecked read. -/

/-- `getD` at run time. Not inlined by Lean but specialised to `K`: a caller's code calls the
specialisation, which the C compiler inlines (it is in the same C file). Like the extern
`FloatArray.get!`, the call is opaque to the Lean compiler: an inlined bounds branch in a `for`
loop over a tuple of accumulators keeps it from reusing the cells of the loop state, which then
costs an allocation per element.
Sound because `Bytes.ltSizeDiv` has just checked `i < bs.size / n`: the `lcProof` bound of
`ureadElem` holds and the index is a scalar below the byte size, as `Bytes.unboxIndex` needs. -/
@[noinline, specialize] unsafe def getDImpl (xs : Buffer K) (i : Nat) (d : K) : K :=
  let bs := unsafeToByteArray xs
  if Bytes.ltSizeDiv bs i (nUSize (X := K)) then ureadElem bs (Bytes.unboxIndex i) lcProof else d

/-- Element `i`, or `d` when `i` is out of bounds. -/
@[implemented_by getDImpl] def getD (xs : Buffer K) (i : Nat) (d : K) : K :=
  if h : i < xs.size then xs.get i h else d

/-- `get!` at run time: as `getDImpl`, with `default` evaluated only out of bounds (a closed term
such as `default : Float64` passed as the argument `d` would be read from its lazily initialised cell
at every call).
Sound because `Bytes.ltSizeDiv` has just checked `i < bs.size / n`: the `lcProof` bound of
`ureadElem` holds and the index is a scalar below the byte size, as `Bytes.unboxIndex` needs. -/
@[noinline, specialize] unsafe def getBangImpl [Inhabited K] (xs : Buffer K) (i : Nat) : K :=
  let bs := unsafeToByteArray xs
  if Bytes.ltSizeDiv bs i (nUSize (X := K)) then ureadElem bs (Bytes.unboxIndex i) lcProof
  else default

/-- Element `i`, or `default` when `i` is out of bounds. As core's `FloatArray.get!` and
`ByteArray.get!` at run time, an out-of-bounds read returns `default` without a panic message
(no panic path in the caller's loop). -/
@[implemented_by getBangImpl] def get! [Inhabited K] (xs : Buffer K) (i : Nat) : K :=
  xs.getD i default

/-- `getNat!` at run time: the body of `getBangImpl` at `UInt64`, with the conversion to `Nat`.
Inlined, with the `UInt64` read written out here: inside the generic definitions of `Ragged` the
compiler does not specialise `get!`, and a call of it there is a call to the generic `getBangImpl`
that boxes the `UInt64`.
Sound for the reasons of `getBangImpl`. -/
@[inline] unsafe def getNatBangImpl (xs : Buffer UInt64) (i : Nat) : Nat :=
  let bs := unsafeToByteArray xs
  if Bytes.ltSizeDiv bs i (nUSize (X := UInt64)) then
    (ureadElem bs (Bytes.unboxIndex i) lcProof : UInt64).toNat
  else 0

/-- Element `i` of a packed `UInt64` array as a `Nat` (`0` out of bounds): the read of the keys,
permutations and offsets of `Lookup`, `Ragged` and `Bucket`. -/
@[implemented_by getNatBangImpl] def getNat! (xs : Buffer UInt64) (i : Nat) : Nat :=
  (xs.get! i).toNat

end Buffer

end NumLean
