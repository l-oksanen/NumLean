module

public import NumLean.Storage.ByteRepr
public import NumLean.Storage.ByteReprLemmas
public import NumLean.Storage.Internal.ByteReprElem
public import NumLean.Storage.Internal.ByteReprProd
public import NumLean.Data.ByteRepr.Native
public import NumLean.Storage.Internal.NativeLemmas
public import NumLean.Storage.Internal.ByteReprScalars
public import NumLean.Mathlib.Data.Nat.Block
public import NumLean.Mathlib.Logic.HEq

/-!
# `Buffer K`: packed arrays of fixed-size elements over `ByteArray`

`Buffer K` is the quotient of `ByteArray` by `Buffer.Rel K`: two byte arrays are identified when
they hold the same number of elements and decode to the same element at every index. Trailing
bytes (beyond the last whole element), padding bytes and non-canonical `NaN` patterns are therefore
invisible, so extensionality (`Buffer.ext`) and `ofArray ∘ toArray = id` hold for every `K`.

Quotients are erased at run time, so a `Buffer K` is a `ByteArray`. Element access goes through
`ByteRepr.read` / `ByteRepr.ureadElem` (`uread` at the `USize` byte offset `i * n`), inline-C memcpys
for the scalar types and compositions of them for products and complex numbers. There is no
`Buffer K → ByteArray` in the logic; `Buffer.unsafeToByteArray` is the reinterpreting view.

The spec views are `Buffer.toArray` and `Buffer.ofArray`.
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

@[simp] theorem size_ofByteArray (bs : ByteArray) : (ofByteArray bs : Buffer K).size = bs.size / n :=
  rfl

/-- Lift a bounded access on the bytes to the buffer. The index `i : ι` is in bounds when
`idx i < size xs`. This is the single dependent lift used by `get` and `uget`; it is erased to
`f bs i h` at run time. -/
@[inline] def liftIdx {ι α : Type} (idx : ι → Nat)
    (f : (bs : ByteArray) → (i : ι) → idx i < bs.size / n → α)
    (hf : ∀ a b, Rel K a b → ∀ i ha hb, f a i ha = f b i hb)
    (xs : Buffer K) : (i : ι) → idx i < xs.size → α :=
  Quot.hrecOn (motive := fun xs : Buffer K => (i : ι) → idx i < xs.size → α) xs f
    (fun a b h => heq_of_forall_lt_eq h.1 (hf a b h))

@[simp] theorem liftIdx_ofByteArray {ι α : Type} (idx : ι → Nat)
    (f : (bs : ByteArray) → (i : ι) → idx i < bs.size / n → α)
    (hf : ∀ a b, Rel K a b → ∀ i ha hb, f a i ha = f b i hb)
    (bs : ByteArray) (i : ι) (h : idx i < (ofByteArray bs : Buffer K).size) :
    liftIdx idx f hf (ofByteArray bs) i h = f bs i h :=
  rfl

/-- Lift an operation on the bytes that needs a hypothesis `P` on the number of elements (a bound
such as `off + len ≤ size`) to the buffer. Like `liftIdx`, it is erased to `f bs h` at run time. -/
@[inline] def liftSize {α : Type} (P : Nat → Prop) (f : (bs : ByteArray) → P (bs.size / n) → α)
    (hf : ∀ a b, Rel K a b → ∀ ha hb, f a ha = f b hb)
    (xs : Buffer K) : P xs.size → α :=
  Quot.hrecOn (motive := fun xs : Buffer K => P xs.size → α) xs f
    (fun a b h => heq_of_forall_pred_eq h.1 (hf a b h))

@[simp] theorem liftSize_ofByteArray {α : Type} (P : Nat → Prop)
    (f : (bs : ByteArray) → P (bs.size / n) → α) (hf : ∀ a b, Rel K a b → ∀ ha hb, f a ha = f b hb)
    (bs : ByteArray) (h : P (ofByteArray bs : Buffer K).size) :
    liftSize P f hf (ofByteArray bs) h = f bs h :=
  rfl

/-- Element `i`. -/
@[inline] def get (xs : Buffer K) (i : Nat) (h : i < xs.size) : K :=
  liftIdx (fun i => i) (fun bs i h => readElem bs i (Nat.mul_add_le_of_lt_div h))
    (fun _ _ hab i ha hb => hab.2 i ha hb) xs i h

/-- Element `i`, with a `USize` index. -/
@[inline] def uget (xs : Buffer K) (i : USize) (h : i.toNat < xs.size) : K :=
  liftIdx USize.toNat (fun bs i h => ureadElem bs i (Nat.mul_add_le_of_lt_div h))
    (fun _ _ hab i ha hb => hab.2 i.toNat ha hb) xs i h

theorem get_ofByteArray (bs : ByteArray) (i : Nat) (h : i < (ofByteArray bs : Buffer K).size) :
    (ofByteArray bs : Buffer K).get i h = read bs (i * n) (Nat.mul_add_le_of_lt_div h) :=
  rfl

@[simp] theorem uget_eq_get (xs : Buffer K) (i : USize) (h : i.toNat < xs.size) :
    xs.uget i h = xs.get i.toNat h := by
  induction xs using Quot.ind
  exact ureadElem_eq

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

instance : Inhabited (Buffer K) := ⟨emptyWithCapacity 0⟩

instance [Repr K] : Repr (Buffer K) where
  reprPrec xs p := Repr.addAppParen ("NumLean.Buffer.ofArray " ++ reprArg xs.toArray) p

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

/-! ### Laws -/

@[simp] theorem size_toArray (xs : Buffer K) : xs.toArray.size = xs.size :=
  Array.size_ofFn

theorem get_eq_getElem_toArray (xs : Buffer K) (i : Nat) (h : i < xs.size) :
    xs.get i h = xs.toArray[i]'(by simpa using h) := by
  simp [toArray]

@[simp] theorem getElem_toArray (xs : Buffer K) (i : Nat) (h : i < xs.toArray.size) :
    xs.toArray[i] = xs.get i (by simpa using h) :=
  (get_eq_getElem_toArray ..).symm

theorem ext_get {xs ys : Buffer K} (hs : xs.size = ys.size)
    (h : ∀ i (hx : i < xs.size) (hy : i < ys.size), xs.get i hx = ys.get i hy) : xs = ys := by
  induction xs using Quot.ind with | mk a => ?_
  induction ys using Quot.ind with | mk b => ?_
  exact Quot.sound ⟨hs, h⟩

theorem ext {xs ys : Buffer K} (h : xs.toArray = ys.toArray) : xs = ys := by
  have hs : xs.size = ys.size := by simpa using congrArg Array.size h
  refine ext_get hs fun i hx hy => ?_
  rw [get_eq_getElem_toArray, get_eq_getElem_toArray]
  simp only [h]

theorem toArray_injective : Function.Injective (toArray : Buffer K → Array K) :=
  fun _ _ => ext

@[simp] theorem getD_of_lt (xs : Buffer K) {i : Nat} (d : K) (h : i < xs.size) :
    xs.getD i d = xs.get i h := by
  simp [getD, h]

@[simp] theorem getD_of_le (xs : Buffer K) {i : Nat} (d : K) (h : xs.size ≤ i) :
    xs.getD i d = d := by
  simp [getD, Nat.not_lt.mpr h]

theorem get!_eq_getD [Inhabited K] (xs : Buffer K) (i : Nat) : xs.get! i = xs.getD i default :=
  rfl

theorem getNat!_eq (xs : Buffer UInt64) (i : Nat) : xs.getNat! i = (xs.get! i).toNat :=
  rfl

omit [NeZero n] in
theorem size_ofArray_loop (a : Array K) (i : Nat) (bs : ByteArray) (hs : bs.size = a.size * n) :
    (ofArray.loop a i bs hs).size = bs.size := by
  fun_induction ofArray.loop with
  | case1 i bs hs hi ih => rw [ih, size_write]
  | case2 => rfl

omit [NeZero n] in
/-- `ofArray.loop` from `j` leaves the elements below `j` unchanged. -/
theorem read_ofArray_loop_of_lt (a : Array K) (j : Nat) (bs : ByteArray)
    (hs : bs.size = a.size * n) {i : Nat} (hij : i < j)
    (h : i * n + n ≤ (ofArray.loop a j bs hs).size) (h' : i * n + n ≤ bs.size) :
    (read (ofArray.loop a j bs hs) (i * n) h : K) = read bs (i * n) h' := by
  fun_induction ofArray.loop with
  | case1 j bs hs hj ih =>
    rw [ih (by omega) h (by rw [size_write]; exact h')]
    exact read_write_of_disjoint _ _ (Or.inl (Nat.mul_add_le_mul_of_lt n hij))
  | case2 => rfl

omit [NeZero n] in
/-- `ofArray.loop` from `j ≤ i` writes `a[i]` at element `i`. -/
theorem read_ofArray_loop_of_le (a : Array K) (j : Nat) (bs : ByteArray)
    (hs : bs.size = a.size * n) {i : Nat} (hji : j ≤ i) (hi : i < a.size)
    (h : i * n + n ≤ (ofArray.loop a j bs hs).size) :
    (read (ofArray.loop a j bs hs) (i * n) h : K) = a[i] := by
  fun_induction ofArray.loop with
  | case1 j bs hs hj ih =>
    rcases Nat.lt_or_eq_of_le hji with hlt | rfl
    · exact ih hlt h
    · rw [read_ofArray_loop_of_lt _ _ _ _ (Nat.lt_succ_self _) _
        (by rw [size_write, hs]; exact Nat.mul_add_le_mul_of_lt n hi)]
      exact read_write
  | case2 j bs hs hj => exact absurd (Nat.lt_of_le_of_lt hji hi) hj

@[simp] theorem size_ofArray (a : Array K) : (ofArray a).size = a.size := by
  show (ofArray.loop a 0 _ _).size / n = a.size
  rw [size_ofArray_loop, Bytes.size_zeros, Nat.mul_div_cancel _ (Nat.pos_of_neZero n)]

@[simp] theorem get_ofArray (a : Array K) (i : Nat) (h : i < (ofArray a).size) :
    (ofArray a).get i h = a[i]'(by simpa using h) :=
  read_ofArray_loop_of_le _ _ _ _ (Nat.zero_le i) _ _

@[simp] theorem toArray_ofArray (a : Array K) : (ofArray a).toArray = a := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp [get_ofArray]

@[simp] theorem ofArray_toArray (xs : Buffer K) : ofArray xs.toArray = xs :=
  ext (toArray_ofArray _)

/-- Reading a literal buffer: `simp` turns `(ofArray #[1, 0, 1]).getD 2 d` into a read of the array
literal. -/
@[simp] theorem getD_ofArray (a : Array K) (i : Nat) (d : K) :
    (ofArray a).getD i d = a.getD i d := by
  by_cases h : i < a.size
  · rw [getD_of_lt _ _ (by simpa using h), get_ofArray]
    simp [h]
  · rw [getD_of_le _ _ (by simpa using h)]
    simp [h]

@[simp] theorem get!_ofArray [Inhabited K] (a : Array K) (i : Nat) :
    (ofArray a).get! i = a.getD i default :=
  getD_ofArray ..

@[simp] theorem getNat!_ofArray (a : Array UInt64) (i : Nat) :
    (ofArray a).getNat! i = (a.getD i default).toNat :=
  congrArg UInt64.toNat (get!_ofArray ..)

@[simp] theorem size_emptyWithCapacity (c : Nat) : (emptyWithCapacity c : Buffer K).size = 0 :=
  Nat.zero_div n

@[simp] theorem toArray_emptyWithCapacity (c : Nat) :
    (emptyWithCapacity c : Buffer K).toArray = #[] :=
  Array.size_eq_zero_iff.mp (by simp)

end Buffer

end NumLean
