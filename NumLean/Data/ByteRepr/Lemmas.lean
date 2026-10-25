module

public import NumLean.Data.ByteRepr.Native
public import NumLean.Data.Scalars.Float64.Basic
public import Batteries.Data.Float.Lemmas

/-!
# Lemmas for the little-endian codec and the native scalar accessors

The statements are in the shape of the laws of `NumLean.ByteRepr` (`read_write`,
`getElem?_write_of_disjoint`, `read_congr_offset`), so that every instance field is a one-liner.
-/

@[expose] public section

namespace NumLean.ByteArray

open _root_.ByteArray

theorem set_eq_set! (bs : ByteArray) (i : Nat) (v : UInt8) (h : i < bs.size) :
    bs.set i v h = bs.set! i v := by
  apply ByteArray.ext
  simp only [data_set, ByteArray.set!]
  simp [Array.setIfInBounds_def, h]

theorem getElem?_set!_self (bs : ByteArray) (i : Nat) (v : UInt8) (h : i < bs.size) :
    (bs.set! i v)[i]? = some v := by
  have h' : i < (bs.set! i v).size := by rw [size_set!]; exact h
  rw [getElem?_pos (bs.set! i v) i h', getElem_set!_self _ _ _ h]

theorem getElem?_set!_of_ne (bs : ByteArray) (i j : Nat) (v : UInt8) (hij : i ≠ j) :
    (bs.set! i v)[j]? = bs[j]? := by
  by_cases hj : j < bs.size
  · have hj' : j < (bs.set! i v).size := by rw [size_set!]; exact hj
    rw [getElem?_pos (bs.set! i v) j hj', getElem?_pos bs j hj, getElem_set!_ne _ _ _ _ hij hj]
  · have hj' : ¬ j < (bs.set! i v).size := by rw [size_set!]; exact hj
    rw [getElem?_neg (bs.set! i v) j hj', getElem?_neg bs j hj]

theorem getElem?_set_self (bs : ByteArray) (i : Nat) (v : UInt8) (h : i < bs.size) :
    (bs.set i v h)[i]? = some v := by
  rw [set_eq_set!, getElem?_set!_self _ _ _ h]

theorem getElem?_set_of_ne (bs : ByteArray) (i j : Nat) (v : UInt8) (h : i < bs.size)
    (hij : i ≠ j) : (bs.set i v h)[j]? = bs[j]? := by
  rw [set_eq_set!, getElem?_set!_of_ne _ _ _ _ hij]

theorem getElem?_append_left (a b : ByteArray) {j : Nat} (hj : j < a.size) :
    (a ++ b)[j]? = a[j]? := by
  rw [getElem?_pos (a ++ b) j (by rw [size_append]; omega), getElem?_pos a j hj,
    getElem_append_left hj]

theorem getElem?_append_right (a b : ByteArray) (j : Nat) :
    (a ++ b)[a.size + j]? = b[j]? := by
  by_cases hj : j < b.size
  · rw [getElem?_pos (a ++ b) _ (by rw [size_append]; omega), getElem?_pos b j hj,
      getElem_append_right (by omega)]
    simp
  · rw [getElem?_neg (a ++ b) _ (by rw [size_append]; omega), getElem?_neg b j hj]

theorem getElem?_extract_zero (bs : ByteArray) {m j : Nat} (hj : j < m) :
    (bs.extract 0 m)[j]? = bs[j]? := by
  by_cases hb : j < bs.size
  · rw [getElem?_pos _ j (by rw [size_extract]; omega), getElem?_pos bs j hb, getElem_extract]
    simp
  · rw [getElem?_neg _ j (by rw [size_extract]; omega), getElem?_neg bs j hb]

end NumLean.ByteArray

namespace NumLean.Bytes

/-! ### Zeroed allocation -/

@[simp] theorem size_zeros : ∀ k : Nat, (zeros k).size = k
  | 0 => rfl
  | k + 1 => by rw [zeros, ByteArray.size_push, size_zeros k]

/-! ### `shrink` and `pushZeros` -/

@[simp] theorem size_shrink (bs : ByteArray) (m : Nat) (h : m ≤ bs.size) :
    (shrink bs m h).size = m := by
  simp [shrink, Nat.min_eq_left h]

theorem getElem?_shrink (bs : ByteArray) (m : Nat) (h : m ≤ bs.size) {j : Nat} (hj : j < m) :
    (shrink bs m h)[j]? = bs[j]? :=
  ByteArray.getElem?_extract_zero bs hj

@[simp] theorem size_pushZeros (bs : ByteArray) (k : Nat) : (pushZeros bs k).size = bs.size + k := by
  simp [pushZeros]

theorem getElem?_pushZeros_of_lt (bs : ByteArray) (k : Nat) {j : Nat} (hj : j < bs.size) :
    (pushZeros bs k)[j]? = bs[j]? :=
  ByteArray.getElem?_append_left _ _ hj

/-! ### `copyRange` -/

/-- `copyRange` as three pieces: the bytes of `dst` before `dstOff`, the `len` bytes of `src`, the
bytes of `dst` after `dstOff + len`. -/
theorem copyRange_eq_append (src : ByteArray) (srcOff : Nat) (dst : ByteArray) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (hdst : dstOff + len ≤ dst.size) :
    copyRange src srcOff dst dstOff len hsrc hdst =
      dst.extract 0 dstOff ++ src.extract srcOff (srcOff + len) ++
        dst.extract (dstOff + len) dst.size := by
  have : min len (src.data.size - srcOff) = len := by
    rw [ByteArray.size_data]; omega
  rw [copyRange, ByteArray.copySlice_eq_append, this, ByteArray.size_data]

@[simp] theorem size_copyRange (src : ByteArray) (srcOff : Nat) (dst : ByteArray)
    (dstOff len : Nat) (hsrc : srcOff + len ≤ src.size) (hdst : dstOff + len ≤ dst.size) :
    (copyRange src srcOff dst dstOff len hsrc hdst).size = dst.size := by
  rw [copyRange_eq_append]
  simp only [ByteArray.size_append, ByteArray.size_extract]
  omega

/-- Byte `dstOff + j` of the copy, for `j < len`, is byte `srcOff + j` of `src`. -/
theorem getElem?_copyRange_add (src : ByteArray) (srcOff : Nat) (dst : ByteArray)
    (dstOff len : Nat) (hsrc : srcOff + len ≤ src.size) (hdst : dstOff + len ≤ dst.size)
    {j : Nat} (hj : j < len) :
    (copyRange src srcOff dst dstOff len hsrc hdst)[dstOff + j]? = src[srcOff + j]? := by
  rw [copyRange_eq_append]
  rw [getElem?_pos (dst.extract 0 dstOff ++ src.extract srcOff (srcOff + len) ++
    dst.extract (dstOff + len) dst.size) _ (by simp; omega), getElem?_pos src _ (by omega)]
  congr 1
  rw [ByteArray.getElem_append_left (by simp; omega), ByteArray.getElem_append_right (by simp; omega),
    ByteArray.getElem_extract]
  congr 1
  simp; omega

/-- The bytes of the copy outside `[dstOff, dstOff + len)` are those of `dst`. -/
theorem getElem?_copyRange_of_disjoint (src : ByteArray) (srcOff : Nat) (dst : ByteArray)
    (dstOff len : Nat) (hsrc : srcOff + len ≤ src.size) (hdst : dstOff + len ≤ dst.size)
    {j : Nat} (hj : j < dstOff ∨ dstOff + len ≤ j) :
    (copyRange src srcOff dst dstOff len hsrc hdst)[j]? = dst[j]? := by
  by_cases hjs : j < dst.size
  · rw [getElem?_pos (copyRange src srcOff dst dstOff len hsrc hdst) _ (by simpa using hjs),
      getElem?_pos dst _ hjs]
    congr 1
    simp only [copyRange_eq_append]
    rcases hj with hj | hj
    · rw [ByteArray.getElem_append_left (by simp; omega),
        ByteArray.getElem_append_left (by simp; omega), ByteArray.getElem_extract]
      simp
    · rw [ByteArray.getElem_append_right (by simp; omega), ByteArray.getElem_extract]
      congr 1
      simp; omega
  · rw [getElem?_neg (copyRange src srcOff dst dstOff len hsrc hdst) _ (by simpa using hjs),
      getElem?_neg dst _ hjs]

/-! ### The codec -/

/-- Bytes outside `[off, off + k)` are unchanged by `writeLE`. -/
theorem getElem?_writeLE_of_disjoint :
    ∀ (bs : ByteArray) (off k v : Nat) (h : off + k ≤ bs.size) (j : Nat),
      j < off ∨ off + k ≤ j → (writeLE bs off k v h)[j]? = bs[j]?
  | bs, _, 0, _, _, _, _ => rfl
  | bs, off, k + 1, v, h, j, hj => by
    rw [writeLE, getElem?_writeLE_of_disjoint _ _ _ _ _ j (by omega),
      ByteArray.getElem?_set!_of_ne _ _ _ _ (by omega)]

/-- `readLE` depends only on the bytes `[off, off + k)`. -/
theorem readLE_congr : ∀ (k : Nat) {bs bs' : ByteArray} {off : Nat}
    {h : off + k ≤ bs.size} {h' : off + k ≤ bs'.size},
    (∀ j, off ≤ j → j < off + k → bs[j]? = bs'[j]?) → readLE bs off k h = readLE bs' off k h'
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, bs, bs', off, h, h', hj => by
    have h₀ : bs[off]'(by omega) = bs'[off]'(by omega) := by
      have := hj off (Nat.le_refl _) (by omega)
      rw [getElem?_pos _ _ (by omega), getElem?_pos _ _ (by omega)] at this
      exact Option.some.inj this
    rw [readLE, readLE, h₀,
      readLE_congr k (fun j h₁ h₂ => hj j (by omega) (by omega))]

/-- `readLE` depends only on its `k` bytes, wherever they are. -/
theorem readLE_congr_offset : ∀ (k : Nat) {bs bs' : ByteArray} {off off' : Nat}
    {h : off + k ≤ bs.size} {h' : off' + k ≤ bs'.size},
    (∀ j, j < k → bs[off + j]? = bs'[off' + j]?) → readLE bs off k h = readLE bs' off' k h'
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, bs, bs', off, off', h, h', hj => by
    have h₀ : bs[off]'(by omega) = bs'[off']'(by omega) := by
      have := hj 0 (by omega)
      simp only [Nat.add_zero] at this
      rw [getElem?_pos _ _ (by omega), getElem?_pos _ _ (by omega)] at this
      exact Option.some.inj this
    have ih : readLE bs (off + 1) k (by omega) = readLE bs' (off' + 1) k (by omega) :=
      readLE_congr_offset k fun j hj' => by
        have := hj (j + 1) (by omega)
        have e : off + (j + 1) = off + 1 + j := by omega
        have e' : off' + (j + 1) = off' + 1 + j := by omega
        rwa [e, e'] at this
    rw [readLE, readLE, h₀, ih]

/-- Reading back what `writeLE` wrote gives the value modulo `256 ^ k`. -/
theorem readLE_writeLE : ∀ (k : Nat) (bs : ByteArray) (off v : Nat) (h : off + k ≤ bs.size)
    (h' : off + k ≤ (writeLE bs off k v h).size),
    readLE (writeLE bs off k v h) off k h' = v % 256 ^ k
  | 0, _, _, v, _, _ => by simp [readLE, Nat.mod_one]
  | k + 1, bs, off, v, h, h' => by
    have hlt : off < bs.size := by omega
    have hb : off + 1 + k ≤ (bs.set! off (v % 256).toUInt8).size := by
      rw [ByteArray.size_set!]; omega
    have hw : writeLE bs off (k + 1) v h = writeLE (bs.set! off (v % 256).toUInt8) (off + 1) k
      (v / 256) hb := rfl
    have e : (writeLE bs off (k + 1) v h)[off]? = some (v % 256).toUInt8 := by
      rw [hw, getElem?_writeLE_of_disjoint _ _ _ _ _ _ (Or.inl (by omega)),
        ByteArray.getElem?_set!_self _ _ _ hlt]
    have e' : (writeLE bs off (k + 1) v h)[off]'(by omega) = (v % 256).toUInt8 := by
      have := getElem?_pos (writeLE bs off (k + 1) v h) off (by omega)
      rw [e] at this
      exact (Option.some.inj this).symm
    have ih := readLE_writeLE k (bs.set! off (v % 256).toUInt8) (off + 1) (v / 256) hb
      (by rw [size_writeLE]; exact hb)
    have ih' : readLE (writeLE bs off (k + 1) v h) (off + 1) k (by omega) = v / 256 % 256 ^ k :=
      ih
    show (writeLE bs off (k + 1) v h)[off].toNat +
      256 * readLE (writeLE bs off (k + 1) v h) (off + 1) k (by omega) = _
    rw [e', ih', Nat.pow_succ', Nat.mod_mul]
    simp

/-! ### `UInt16` -/

theorem readUInt16_writeUInt16 {bs : ByteArray} {off : Nat} {x : UInt16}
    {h : off + 2 ≤ bs.size} :
    readUInt16 (writeUInt16 bs off x h) off (by rw [size_writeUInt16]; exact h) = x := by
  have hlt : x.toNat < 256 ^ 2 := by
    have := x.toNat_lt
    simpa using this
  have key := readLE_writeLE 2 bs off x.toNat h (by rw [size_writeLE]; exact h)
  show UInt16.ofNat (readLE (writeLE bs off 2 (x.toNat) h) off 2 (by rw [size_writeLE]; exact h)) = x
  rw [key, Nat.mod_eq_of_lt hlt, UInt16.ofNat_toNat]

theorem getElem?_writeUInt16_of_disjoint {bs : ByteArray} {off : Nat} {x : UInt16}
    {h : off + 2 ≤ bs.size} {j : Nat} (hj : j < off ∨ off + 2 ≤ j) :
    (writeUInt16 bs off x h)[j]? = bs[j]? :=
  getElem?_writeLE_of_disjoint _ _ _ _ _ _ hj

theorem readUInt16_congr {bs bs' : ByteArray} {off : Nat} {h : off + 2 ≤ bs.size}
    {h' : off + 2 ≤ bs'.size}
    (hj : ∀ j, off ≤ j → j < off + 2 → bs[j]? = bs'[j]?) :
    readUInt16 bs off h = readUInt16 bs' off h' := by
  unfold readUInt16
  rw [readLE_congr 2 hj]

theorem readUInt16_congr_offset {bs bs' : ByteArray} {off off' : Nat} {h : off + 2 ≤ bs.size}
    {h' : off' + 2 ≤ bs'.size} (hj : ∀ j, j < 2 → bs[off + j]? = bs'[off' + j]?) :
    readUInt16 bs off h = readUInt16 bs' off' h' := by
  unfold readUInt16
  rw [readLE_congr_offset 2 hj]

/-! ### `UInt32` -/

theorem readUInt32_writeUInt32 {bs : ByteArray} {off : Nat} {x : UInt32}
    {h : off + 4 ≤ bs.size} :
    readUInt32 (writeUInt32 bs off x h) off (by rw [size_writeUInt32]; exact h) = x := by
  have hlt : x.toNat < 256 ^ 4 := by
    have := x.toNat_lt
    simpa using this
  have key := readLE_writeLE 4 bs off x.toNat h (by rw [size_writeLE]; exact h)
  show UInt32.ofNat (readLE (writeLE bs off 4 (x.toNat) h) off 4 (by rw [size_writeLE]; exact h)) = x
  rw [key, Nat.mod_eq_of_lt hlt, UInt32.ofNat_toNat]

theorem getElem?_writeUInt32_of_disjoint {bs : ByteArray} {off : Nat} {x : UInt32}
    {h : off + 4 ≤ bs.size} {j : Nat} (hj : j < off ∨ off + 4 ≤ j) :
    (writeUInt32 bs off x h)[j]? = bs[j]? :=
  getElem?_writeLE_of_disjoint _ _ _ _ _ _ hj

theorem readUInt32_congr {bs bs' : ByteArray} {off : Nat} {h : off + 4 ≤ bs.size}
    {h' : off + 4 ≤ bs'.size}
    (hj : ∀ j, off ≤ j → j < off + 4 → bs[j]? = bs'[j]?) :
    readUInt32 bs off h = readUInt32 bs' off h' := by
  unfold readUInt32
  rw [readLE_congr 4 hj]

theorem readUInt32_congr_offset {bs bs' : ByteArray} {off off' : Nat} {h : off + 4 ≤ bs.size}
    {h' : off' + 4 ≤ bs'.size} (hj : ∀ j, j < 4 → bs[off + j]? = bs'[off' + j]?) :
    readUInt32 bs off h = readUInt32 bs' off' h' := by
  unfold readUInt32
  rw [readLE_congr_offset 4 hj]

/-! ### `UInt64` -/

theorem readUInt64_writeUInt64 {bs : ByteArray} {off : Nat} {x : UInt64}
    {h : off + 8 ≤ bs.size} :
    readUInt64 (writeUInt64 bs off x h) off (by rw [size_writeUInt64]; exact h) = x := by
  have hlt : x.toNat < 256 ^ 8 := by
    have := x.toNat_lt
    simpa using this
  have key := readLE_writeLE 8 bs off x.toNat h (by rw [size_writeLE]; exact h)
  show UInt64.ofNat (readLE (writeLE bs off 8 (x.toNat) h) off 8 (by rw [size_writeLE]; exact h)) = x
  rw [key, Nat.mod_eq_of_lt hlt, UInt64.ofNat_toNat]

theorem getElem?_writeUInt64_of_disjoint {bs : ByteArray} {off : Nat} {x : UInt64}
    {h : off + 8 ≤ bs.size} {j : Nat} (hj : j < off ∨ off + 8 ≤ j) :
    (writeUInt64 bs off x h)[j]? = bs[j]? :=
  getElem?_writeLE_of_disjoint _ _ _ _ _ _ hj

theorem readUInt64_congr {bs bs' : ByteArray} {off : Nat} {h : off + 8 ≤ bs.size}
    {h' : off + 8 ≤ bs'.size}
    (hj : ∀ j, off ≤ j → j < off + 8 → bs[j]? = bs'[j]?) :
    readUInt64 bs off h = readUInt64 bs' off h' := by
  unfold readUInt64
  rw [readLE_congr 8 hj]

theorem readUInt64_congr_offset {bs bs' : ByteArray} {off off' : Nat} {h : off + 8 ≤ bs.size}
    {h' : off' + 8 ≤ bs'.size} (hj : ∀ j, j < 8 → bs[off + j]? = bs'[off' + j]?) :
    readUInt64 bs off h = readUInt64 bs' off' h' := by
  unfold readUInt64
  rw [readLE_congr_offset 8 hj]

/-! ### `Float32` -/

theorem readFloat32_writeFloat32 {bs : ByteArray} {off : Nat} {x : Float32}
    {h : off + 4 ≤ bs.size} :
    readFloat32 (writeFloat32 bs off x h) off (by rw [size_writeFloat32]; exact h) = x := by
  have hlt : x.toBits.toNat < 256 ^ 4 := by
    have := x.toBits.toNat_lt
    simpa using this
  have key := readLE_writeLE 4 bs off x.toBits.toNat h (by rw [size_writeLE]; exact h)
  show Float32.ofBits (UInt32.ofNat (readLE (writeLE bs off 4 (x.toBits.toNat) h) off 4 (by rw [size_writeLE]; exact h))) = x
  rw [key, Nat.mod_eq_of_lt hlt, UInt32.ofNat_toNat, Float32.ofBits_toBits]

theorem getElem?_writeFloat32_of_disjoint {bs : ByteArray} {off : Nat} {x : Float32}
    {h : off + 4 ≤ bs.size} {j : Nat} (hj : j < off ∨ off + 4 ≤ j) :
    (writeFloat32 bs off x h)[j]? = bs[j]? :=
  getElem?_writeLE_of_disjoint _ _ _ _ _ _ hj

theorem readFloat32_congr {bs bs' : ByteArray} {off : Nat} {h : off + 4 ≤ bs.size}
    {h' : off + 4 ≤ bs'.size}
    (hj : ∀ j, off ≤ j → j < off + 4 → bs[j]? = bs'[j]?) :
    readFloat32 bs off h = readFloat32 bs' off h' := by
  unfold readFloat32
  rw [readLE_congr 4 hj]

theorem readFloat32_congr_offset {bs bs' : ByteArray} {off off' : Nat} {h : off + 4 ≤ bs.size}
    {h' : off' + 4 ≤ bs'.size} (hj : ∀ j, j < 4 → bs[off + j]? = bs'[off' + j]?) :
    readFloat32 bs off h = readFloat32 bs' off' h' := by
  unfold readFloat32
  rw [readLE_congr_offset 4 hj]

/-! ### `Float64` -/

theorem readFloat_writeFloat {bs : ByteArray} {off : Nat} {x : Float64}
    {h : off + 8 ≤ bs.size} :
    readFloat (writeFloat bs off x h) off (by rw [size_writeFloat]; exact h) = x := by
  have hlt : x.toBits.toNat < 256 ^ 8 := by
    have := x.toBits.toNat_lt
    simpa using this
  have key := readLE_writeLE 8 bs off x.toBits.toNat h (by rw [size_writeLE]; exact h)
  show Float.ofBits (UInt64.ofNat (readLE (writeLE bs off 8 (x.toBits.toNat) h) off 8 (by rw [size_writeLE]; exact h))) = x
  rw [key, Nat.mod_eq_of_lt hlt, UInt64.ofNat_toNat, Float.ofBits_toBits]

theorem getElem?_writeFloat_of_disjoint {bs : ByteArray} {off : Nat} {x : Float64}
    {h : off + 8 ≤ bs.size} {j : Nat} (hj : j < off ∨ off + 8 ≤ j) :
    (writeFloat bs off x h)[j]? = bs[j]? :=
  getElem?_writeLE_of_disjoint _ _ _ _ _ _ hj

theorem readFloat_congr {bs bs' : ByteArray} {off : Nat} {h : off + 8 ≤ bs.size}
    {h' : off + 8 ≤ bs'.size}
    (hj : ∀ j, off ≤ j → j < off + 8 → bs[j]? = bs'[j]?) :
    readFloat bs off h = readFloat bs' off h' := by
  unfold readFloat
  rw [readLE_congr 8 hj]

theorem readFloat_congr_offset {bs bs' : ByteArray} {off off' : Nat} {h : off + 8 ≤ bs.size}
    {h' : off' + 8 ≤ bs'.size} (hj : ∀ j, j < 8 → bs[off + j]? = bs'[off' + j]?) :
    readFloat bs off h = readFloat bs' off' h' := by
  unfold readFloat
  rw [readLE_congr_offset 8 hj]

end NumLean.Bytes
