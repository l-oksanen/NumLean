/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Buffer

/-!
# Lemmas of `Buffer`

The `Inhabited` and `Repr` instances of `Buffer K` and the theorems about the type of
`NumLean/Storage/Buffer.lean`: induction on the representing bytes (`Buffer.Lemmas.ind`, which the bodies
of the operations in `NumLean/Storage/Buffer/Ops.lean` use), the lifts and the access on `Buffer.ofByteArray`
(`Buffer.Lemmas.size_ofByteArray`, `Buffer.Lemmas.liftIdx_ofByteArray`, `Buffer.Lemmas.get_ofByteArray`,
`Buffer.Lemmas.uget_eq_get`), the spec view (`Buffer.Lemmas.size_toArray`, `Buffer.Lemmas.getElem_toArray`),
extensionality (`Buffer.Lemmas.ext_get`, `Buffer.Lemmas.ext`, `Buffer.Lemmas.toArray_injective`), the checked access
(`Buffer.Lemmas.getD_of_lt`, `Buffer.Lemmas.getD_of_le`, `Buffer.Lemmas.get!_eq_getD`) and `Buffer.ofArray`, with the
invariants of its loop (`Buffer.Lemmas.size_ofArray_loop`, `Buffer.Lemmas.read_ofArray_loop_of_lt`,
`Buffer.Lemmas.read_ofArray_loop_of_le`, `Buffer.Lemmas.get_ofArray`, `Buffer.Lemmas.toArray_ofArray`,
`Buffer.Lemmas.ofArray_toArray`, `Buffer.Lemmas.getD_ofArray`).
-/

@[expose] public section

namespace NumLean

open ByteRepr

namespace Buffer

variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

/-- Induction on the representing byte array. -/
protected theorem Lemmas.ind {motive : Buffer K → Prop} (h : ∀ bs, motive (ofByteArray bs))
    (xs : Buffer K) : motive xs :=
  Quot.ind h xs

open NumLean.Buffer.Lemmas

@[simp] theorem Lemmas.size_ofByteArray (bs : ByteArray) : (ofByteArray bs : Buffer K).size = bs.size / n :=
  rfl

@[simp] theorem Lemmas.liftIdx_ofByteArray {ι α : Type} (idx : ι → Nat)
    (f : (bs : ByteArray) → (i : ι) → idx i < bs.size / n → α)
    (hf : ∀ a b, Rel K a b → ∀ i ha hb, f a i ha = f b i hb)
    (bs : ByteArray) (i : ι) (h : idx i < (ofByteArray bs : Buffer K).size) :
    liftIdx idx f hf (ofByteArray bs) i h = f bs i h :=
  rfl

@[simp] theorem Lemmas.liftSize_ofByteArray {α : Type} (P : Nat → Prop)
    (f : (bs : ByteArray) → P (bs.size / n) → α) (hf : ∀ a b, Rel K a b → ∀ ha hb, f a ha = f b hb)
    (bs : ByteArray) (h : P (ofByteArray bs : Buffer K).size) :
    liftSize P f hf (ofByteArray bs) h = f bs h :=
  rfl

theorem Lemmas.get_ofByteArray (bs : ByteArray) (i : Nat) (h : i < (ofByteArray bs : Buffer K).size) :
    (ofByteArray bs : Buffer K).get i h = read bs (i * n) (Nat.mul_add_le_of_lt_div h) :=
  rfl

@[simp] theorem Lemmas.uget_eq_get (xs : Buffer K) (i : USize) (h : i.toNat < xs.size) :
    xs.uget i h = xs.get i.toNat h := by
  induction xs using Quot.ind
  exact ureadElem_eq

/-! ### Laws -/

@[simp] theorem Lemmas.size_toArray (xs : Buffer K) : xs.toArray.size = xs.size :=
  Array.size_ofFn

theorem Lemmas.get_eq_getElem_toArray (xs : Buffer K) (i : Nat) (h : i < xs.size) :
    xs.get i h = xs.toArray[i]'(by simpa using h) := by
  simp [toArray]

@[simp] theorem Lemmas.getElem_toArray (xs : Buffer K) (i : Nat) (h : i < xs.toArray.size) :
    xs.toArray[i] = xs.get i (by simpa using h) :=
  (get_eq_getElem_toArray ..).symm

theorem Lemmas.ext_get {xs ys : Buffer K} (hs : xs.size = ys.size)
    (h : ∀ i (hx : i < xs.size) (hy : i < ys.size), xs.get i hx = ys.get i hy) : xs = ys := by
  induction xs using Quot.ind with | mk a => ?_
  induction ys using Quot.ind with | mk b => ?_
  exact Quot.sound ⟨hs, h⟩

theorem Lemmas.ext {xs ys : Buffer K} (h : xs.toArray = ys.toArray) : xs = ys := by
  have hs : xs.size = ys.size := by simpa using congrArg Array.size h
  refine ext_get hs fun i hx hy => ?_
  rw [get_eq_getElem_toArray, get_eq_getElem_toArray]
  simp only [h]

theorem Lemmas.toArray_injective : Function.Injective (toArray : Buffer K → Array K) :=
  fun _ _ => ext

@[simp] theorem Lemmas.getD_of_lt (xs : Buffer K) {i : Nat} (d : K) (h : i < xs.size) :
    xs.getD i d = xs.get i h := by
  simp [getD, h]

@[simp] theorem Lemmas.getD_of_le (xs : Buffer K) {i : Nat} (d : K) (h : xs.size ≤ i) :
    xs.getD i d = d := by
  simp [getD, Nat.not_lt.mpr h]

theorem Lemmas.get!_eq_getD [Inhabited K] (xs : Buffer K) (i : Nat) : xs.get! i = xs.getD i default :=
  rfl

theorem Lemmas.getNat!_eq (xs : Buffer UInt64) (i : Nat) : xs.getNat! i = (xs.get! i).toNat :=
  rfl

omit [NeZero n] in
theorem Lemmas.size_ofArray_loop (a : Array K) (i : Nat) (bs : ByteArray) (hs : bs.size = a.size * n) :
    (ofArray.loop a i bs hs).size = bs.size := by
  fun_induction ofArray.loop with
  | case1 i bs hs hi ih => rw [ih, size_write]
  | case2 => rfl

omit [NeZero n] in
/-- `ofArray.loop` from `j` leaves the elements below `j` unchanged. -/
theorem Lemmas.read_ofArray_loop_of_lt (a : Array K) (j : Nat) (bs : ByteArray)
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
theorem Lemmas.read_ofArray_loop_of_le (a : Array K) (j : Nat) (bs : ByteArray)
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

@[simp] theorem Lemmas.size_ofArray (a : Array K) : (ofArray a).size = a.size := by
  show (ofArray.loop a 0 _ _).size / n = a.size
  rw [size_ofArray_loop, Bytes.size_zeros, Nat.mul_div_cancel _ (Nat.pos_of_neZero n)]

@[simp] theorem Lemmas.get_ofArray (a : Array K) (i : Nat) (h : i < (ofArray a).size) :
    (ofArray a).get i h = a[i]'(by simpa using h) :=
  read_ofArray_loop_of_le _ _ _ _ (Nat.zero_le i) _ _

@[simp] theorem Lemmas.toArray_ofArray (a : Array K) : (ofArray a).toArray = a := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp [get_ofArray]

@[simp] theorem Lemmas.ofArray_toArray (xs : Buffer K) : ofArray xs.toArray = xs :=
  ext (toArray_ofArray _)

/-- Reading a literal buffer: `simp` turns `(ofArray #[1, 0, 1]).getD 2 d` into a read of the array
literal. -/
@[simp] theorem Lemmas.getD_ofArray (a : Array K) (i : Nat) (d : K) :
    (ofArray a).getD i d = a.getD i d := by
  by_cases h : i < a.size
  · rw [getD_of_lt _ _ (by simpa using h), get_ofArray]
    simp [h]
  · rw [getD_of_le _ _ (by simpa using h)]
    simp [h]

@[simp] theorem Lemmas.get!_ofArray [Inhabited K] (a : Array K) (i : Nat) :
    (ofArray a).get! i = a.getD i default :=
  getD_ofArray ..

@[simp] theorem Lemmas.getNat!_ofArray (a : Array UInt64) (i : Nat) :
    (ofArray a).getNat! i = (a.getD i default).toNat :=
  congrArg UInt64.toNat (get!_ofArray ..)

@[simp] theorem Lemmas.size_emptyWithCapacity (c : Nat) : (emptyWithCapacity c : Buffer K).size = 0 :=
  Nat.zero_div n

@[simp] theorem Lemmas.toArray_emptyWithCapacity (c : Nat) :
    (emptyWithCapacity c : Buffer K).toArray = #[] :=
  Array.size_eq_zero_iff.mp (by simp)

end Buffer

end NumLean
