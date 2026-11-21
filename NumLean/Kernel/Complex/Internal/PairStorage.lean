module

public import NumLean.Kernel.Complex.Pair
public import NumLean.Interface.ArrayType
public import NumLean.Interface.ArrayTypeLemmas
public import NumLean.Interface.Host.Buffer
public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.ByteReprLemmas

/-!
# The storage of complex scalars read as pairs of reals: the constructions

Behind the class `PairStorage` (`Complex/Repr.lean`):

* `Internal.copyToPairs d`, `Internal.copyOfPairs d`: **the specification**, for any two array storages: the
  storage of the parts `re z₀, im z₀, re z₁, …` of the elements of `d`, and the storage of the complex scalars
  `make d₀ d₁, make d₂ d₃, …`. They copy. `Internal.size_copyToPairs`, `get_copyToPairs_re`, `get_copyToPairs_im`,
  `size_copyOfPairs`, `get_copyOfPairs` are their sizes and elements;
* `PairByteRepr R K`: **the assumption under which the bytes can be shared**: an element of `K` is encoded in
  twice the bytes of an element of `R`, and reading it gives the real part from the first half and the imaginary
  part from the second half;
* `Internal.bufferToPairs`, `Internal.bufferOfPairs`: under `PairByteRepr`, the same two maps between
  `Buffer K` and `Buffer R` **on the bytes of the buffer, without a copy**, with the proofs that they are the
  specification (`Internal.bufferToPairs_eq`, `Internal.bufferOfPairs_eq`).

**Why `bufferToPairs` tests the size.** A `Buffer K` is a byte array up to the bytes beyond its last whole
element. A byte array of `24` bytes holds one `Complex64` and three `Float64`: read as it is, it would be a buffer
of three reals, and the map would not be a function of the buffer. So the bytes are shared when their number is a
multiple of the size of an element of `K` (one remainder and one branch at run time; every buffer that the
operations of `Buffer` build is of this kind), and the specification is computed otherwise. In the other
direction no test is needed: the whole complex elements of a byte array are determined by its whole real
elements.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **An element of `K` is stored as its real part followed by its imaginary part**, each in the encoding of
`R`: the assumption under which a buffer of `K` and the buffer of `R` of its parts are the same bytes. -/
class PairByteRepr (R K : Type) {n nK : Nat} [FieldOps R] [RCOps R K] [ByteRepr R n] [ByteRepr K nK] : Prop where
  size_eq : nK = n + n
  re_read : ∀ (bs : ByteArray) (off : Nat) (h : off + nK ≤ bs.size) (h' : off + n ≤ bs.size),
    RCOps.re (ByteRepr.read bs off h : K) = (ByteRepr.read bs off h' : R)
  im_read : ∀ (bs : ByteArray) (off : Nat) (h : off + nK ≤ bs.size) (h' : off + n + n ≤ bs.size),
    RCOps.im (ByteRepr.read bs off h : K) = (ByteRepr.read bs (off + n) h' : R)

namespace Internal

section Copy

variable {R K Rs Ks : Type} [FieldOps R] [RCOps R K] [ArrayType Rs R] [ArrayType Ks K]

/-- The storage of the parts of the elements of `d`: `re d₀, im d₀, re d₁, im d₁, …` (a copy). -/
def copyToPairs (d : Ks) : Rs :=
  ArrayType.ofFnBlocks (ArrayType.size d) 2 (fun i : Fin (ArrayType.size d) => ArrayType.get d i.val i.isLt)
    (fun z j => if j.val = 0 then RCOps.re z else RCOps.im z)

/-- The storage of the complex scalars `make d₀ d₁, make d₂ d₃, …` (a copy). -/
def copyOfPairs (d : Rs) : Ks :=
  ArrayType.ofFn (ArrayType.size d / 2) fun i =>
    RCOps.make (ArrayType.get d (i.val * 2) (by have := i.isLt; omega))
      (ArrayType.get d (i.val * 2 + 1) (by have := i.isLt; omega))

/-- The parts of `m` elements are `2 m` reals. -/
theorem size_copyToPairs (d : Ks) : ArrayType.size (copyToPairs (Rs := Rs) d) = ArrayType.size d * 2 :=
  ArrayType.size_ofFnBlocks _ _ _ _

/-- The real part of the element `i` is at `2 i`. -/
theorem get_copyToPairs_re (d : Ks) (i : Nat) (h : i < ArrayType.size d)
    (h' : i * 2 < ArrayType.size (copyToPairs (Rs := Rs) d)) :
    ArrayType.get (copyToPairs (Rs := Rs) d) (i * 2) h' = RCOps.re (ArrayType.get d i h) :=
  ArrayType.get_ofFnBlocks (Ks := Rs) (ArrayType.size d) 2 _ _ ⟨i, h⟩ ⟨0, by omega⟩ h'

/-- The imaginary part of the element `i` is at `2 i + 1`. -/
theorem get_copyToPairs_im (d : Ks) (i : Nat) (h : i < ArrayType.size d)
    (h' : i * 2 + 1 < ArrayType.size (copyToPairs (Rs := Rs) d)) :
    ArrayType.get (copyToPairs (Rs := Rs) d) (i * 2 + 1) h' = RCOps.im (ArrayType.get d i h) :=
  ArrayType.get_ofFnBlocks (Ks := Rs) (ArrayType.size d) 2 _ _ ⟨i, h⟩ ⟨1, by omega⟩ h'

/-- `m` reals are `m / 2` complex scalars. -/
theorem size_copyOfPairs (d : Rs) : ArrayType.size (copyOfPairs (Ks := Ks) d) = ArrayType.size d / 2 :=
  ArrayType.size_ofFn _ _

/-- The element `i` has the parts at `2 i` and `2 i + 1`. -/
theorem get_copyOfPairs (d : Rs) (i : Nat) (h : i * 2 + 1 < ArrayType.size d)
    (h' : i < ArrayType.size (copyOfPairs (Ks := Ks) d)) :
    ArrayType.get (copyOfPairs (Ks := Ks) d) i h'
      = RCOps.make (ArrayType.get d (i * 2) (by omega)) (ArrayType.get d (i * 2 + 1) h) :=
  ArrayType.get_ofFn _ _ _ _

end Copy

section Buffer

variable {R K : Type} {n nK : Nat} [FieldOps R] [RCOps R K] [ByteRepr R n] [NeZero n] [ByteRepr K nK] [NeZero nK]
  [PairByteRepr R K]

/-- The buffer of reals of a byte array that holds complex scalars: the same bytes when their number is a
multiple of the size of a complex scalar, the specification otherwise. -/
@[inline] def bytesToPairs (bs : ByteArray) : Buffer R :=
  if bs.size % nK = 0 then Buffer.ofByteArray bs else copyToPairs (Buffer.ofByteArray bs : Buffer K)

/-- **Sharing the bytes computes the specification.** -/
theorem bytesToPairs_eq (bs : ByteArray) :
    bytesToPairs (R := R) (K := K) bs = copyToPairs (Buffer.ofByteArray bs : Buffer K) := by
  unfold bytesToPairs
  split
  · rename_i hm
    have hn : nK = n + n := PairByteRepr.size_eq R K
    have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hsz : bs.size = n * (bs.size / nK * 2) := by
      have := Nat.div_add_mod bs.size nK
      rw [hm, Nat.add_zero, hn] at this
      rw [hn]
      calc bs.size = (n + n) * (bs.size / (n + n)) := this.symm
        _ = n * (bs.size / (n + n) * 2) := by ring
    have hdiv : bs.size / n = bs.size / nK * 2 := by
      conv_lhs => rw [hsz]
      exact Nat.mul_div_cancel_left _ hpos
    refine Buffer.Lemmas.ext_get ?_ fun i hx hy => ?_
    · show bs.size / n = ArrayType.size (copyToPairs (Rs := Buffer R) (Buffer.ofByteArray bs : Buffer K))
      rw [size_copyToPairs]
      exact hdiv
    · have hi : i < bs.size / nK * 2 := hdiv ▸ hx
      have hq : i / 2 < ArrayType.size (Buffer.ofByteArray bs : Buffer K) := by
        show i / 2 < bs.size / nK
        omega
      rw [Buffer.Lemmas.get_ofByteArray]
      show _ = ArrayType.get (copyToPairs (Rs := Buffer R) (Buffer.ofByteArray bs : Buffer K)) i hy
      have hK : ArrayType.get (Buffer.ofByteArray bs : Buffer K) (i / 2) hq
          = ByteRepr.read bs (i / 2 * nK) (Nat.mul_add_le_of_lt_div hq) := Buffer.Lemmas.get_ofByteArray _ _ _
      rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
      · have e : i = i / 2 * 2 := by omega
        rw [ArrayType.get_congr _ e hy (e ▸ hy), get_copyToPairs_re _ _ hq, hK]
        have hb : i * n + n ≤ bs.size := Nat.mul_add_le_of_lt_div hx
        have e2 : i / 2 * nK = i * n := by
          calc i / 2 * nK = i / 2 * 2 * n := by rw [hn]; ring
            _ = i * n := by rw [← e]
        rw [PairByteRepr.re_read (R := R) bs (i / 2 * nK) _ (show i / 2 * nK + n ≤ bs.size by rw [e2]; omega)]
        exact ByteRepr.read_eq_of_offset_eq e2.symm _ _
      · have e : i = i / 2 * 2 + 1 := by omega
        rw [ArrayType.get_congr _ e hy (e ▸ hy), get_copyToPairs_im _ _ hq, hK]
        have hb : i * n + n ≤ bs.size := Nat.mul_add_le_of_lt_div hx
        have e2 : i / 2 * nK + n = i * n := by
          calc i / 2 * nK + n = (i / 2 * 2 + 1) * n := by rw [hn]; ring
            _ = i * n := by rw [← e]
        rw [PairByteRepr.im_read (R := R) bs (i / 2 * nK) _ (show i / 2 * nK + n + n ≤ bs.size by rw [e2]; omega)]
        exact ByteRepr.read_eq_of_offset_eq e2.symm _ _
  · rfl

/-- **A buffer of complex scalars as the buffer of their parts, on the same bytes** (when the bytes are whole
elements; see the module documentation). -/
@[inline] def bufferToPairs : Buffer K → Buffer R :=
  Quot.lift (bytesToPairs (R := R) (K := K)) fun a b hab => by
    rw [bytesToPairs_eq, bytesToPairs_eq]
    exact congrArg _ (Quot.sound hab)

/-- `bufferToPairs` is the specification. -/
theorem bufferToPairs_eq (d : Buffer K) : bufferToPairs (R := R) d = copyToPairs d := by
  induction d using Quot.ind with | mk bs => ?_
  exact bytesToPairs_eq bs

/-- The bytes of a buffer of reals, read as complex scalars, are the specification. -/
theorem bytesOfPairs_eq (bs : ByteArray) :
    (Buffer.ofByteArray bs : Buffer K) = copyOfPairs (Buffer.ofByteArray bs : Buffer R) := by
  have hn : nK = n + n := PairByteRepr.size_eq R K
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hdiv : bs.size / nK = bs.size / n / 2 := by
    rw [hn, Nat.div_div_eq_div_mul]
    congr 1
    ring
  refine Buffer.Lemmas.ext_get ?_ fun i hx hy => ?_
  · show bs.size / nK = ArrayType.size (copyOfPairs (Ks := Buffer K) (Buffer.ofByteArray bs : Buffer R))
    rw [size_copyOfPairs]
    exact hdiv
  · have hi : i < bs.size / n / 2 := hdiv ▸ hx
    have h1 : i * 2 + 1 < ArrayType.size (Buffer.ofByteArray bs : Buffer R) := by
      show i * 2 + 1 < bs.size / n
      omega
    rw [Buffer.Lemmas.get_ofByteArray]
    show _ = ArrayType.get (copyOfPairs (Ks := Buffer K) (Buffer.ofByteArray bs : Buffer R)) i hy
    rw [get_copyOfPairs _ _ h1]
    have hb : i * nK + nK ≤ bs.size := Nat.mul_add_le_of_lt_div hx
    have g0 : ArrayType.get (Buffer.ofByteArray bs : Buffer R) (i * 2) (by omega)
        = ByteRepr.read bs (i * 2 * n) (Nat.mul_add_le_of_lt_div (by show i * 2 < bs.size / n; omega)) :=
      Buffer.Lemmas.get_ofByteArray _ _ _
    have g1 : ArrayType.get (Buffer.ofByteArray bs : Buffer R) (i * 2 + 1) h1
        = ByteRepr.read bs ((i * 2 + 1) * n) (Nat.mul_add_le_of_lt_div h1) :=
      Buffer.Lemmas.get_ofByteArray _ _ _
    have e0 : i * nK = i * 2 * n := by rw [hn]; ring
    have e1 : i * nK + n = (i * 2 + 1) * n := by rw [hn]; ring
    rw [g0, g1, ← ByteRepr.read_eq_of_offset_eq e0 (by omega) _,
      ← ByteRepr.read_eq_of_offset_eq e1 (by omega) _,
      ← PairByteRepr.re_read (R := R) (K := K) bs (i * nK) hb,
      ← PairByteRepr.im_read (R := R) (K := K) bs (i * nK) hb]
    exact (RCOps.make_re_im _).symm

/-- **A buffer of reals as the buffer of the complex scalars of its pairs, on the same bytes.** -/
@[inline] def bufferOfPairs : Buffer R → Buffer K :=
  Quot.lift (fun bs => (Buffer.ofByteArray bs : Buffer K)) fun a b hab => by
    rw [bytesOfPairs_eq (R := R) a, bytesOfPairs_eq (R := R) b]
    exact congrArg _ (Quot.sound hab)

/-- `bufferOfPairs` is the specification. -/
theorem bufferOfPairs_eq (d : Buffer R) : bufferOfPairs (K := K) d = copyOfPairs d := by
  induction d using Quot.ind with | mk bs => ?_
  exact bytesOfPairs_eq bs

end Buffer

end Internal

end NumLean.KernelLang
