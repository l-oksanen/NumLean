module

public import NumLean.Data.Buffer.Basic

/-!
# `Buffer K`: in-place updates

`set`, `uset` and `swap` write through `ByteRepr.write`/`ByteRepr.uwrite`. At run time the write is
in place when the buffer is exclusive and copies the bytes otherwise. Respect of `Buffer.Rel`
follows from `size_write`, `read_write`, the frame law and `read_congr` of the class.
-/

@[expose] public section

namespace NumLean

open ByteRepr

namespace Buffer

variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

/-- Distinct elements occupy disjoint byte ranges. -/
theorem mul_add_le_or {i k : Nat} (n : Nat) (h : k ≠ i) :
    k * n + n ≤ i * n ∨ i * n + n ≤ k * n := by
  rcases Nat.lt_or_gt_of_ne h with hk | hk
  · exact Or.inl (mul_add_le_mul n hk)
  · exact Or.inr (mul_add_le_mul n hk)

omit [NeZero n] in
/-- Writing the same element at the same index respects `Rel`. -/
theorem rel_write {a b : ByteArray} (hab : Rel K a b) (i : Nat) (x : K)
    (ha : i * n + n ≤ a.size) (hb : i * n + n ≤ b.size) :
    Rel K (write a (i * n) x ha) (write b (i * n) x hb) := by
  refine ⟨by simpa using hab.1, fun k hka hkb => ?_⟩
  have hka' : k < a.size / n := by simpa using hka
  have hkb' : k < b.size / n := by simpa using hkb
  by_cases hki : k = i
  · subst hki
    rw [read_write, read_write]
  · have hd := mul_add_le_or n hki
    rw [read_write_of_disjoint (W := K) _ _ hd, read_write_of_disjoint (W := K) _ _ hd]
    exact hab.2 k hka' hkb'

/-- Induction on the representing byte array. -/
protected theorem ind {motive : Buffer K → Prop} (h : ∀ bs, motive (ofByteArray bs))
    (xs : Buffer K) : motive xs :=
  Quot.ind h xs

/-- Replace element `i` by `x`. -/
@[inline] def set (xs : Buffer K) (i : Nat) (x : K) (h : i < xs.size) : Buffer K :=
  liftIdx (ι := Nat × K) Prod.fst
    (fun bs p h => ofByteArray (write bs (p.1 * n) p.2 (mul_add_le_of_lt_div h)))
    (fun _ _ hab p _ _ => Quot.sound (rel_write hab p.1 p.2 _ _)) xs (i, x) h

/-- Replace element `i` by `x`, with a `USize` index. -/
@[inline] def uset (xs : Buffer K) (i : USize) (x : K) (h : i.toNat < xs.size) : Buffer K :=
  liftIdx (ι := USize × K) (fun p => p.1.toNat)
    (fun bs p h => ofByteArray (uwrite bs p.1 p.2 (mul_add_le_of_lt_div h)))
    (fun _ _ hab p _ _ => Quot.sound (by
      simp only [uwrite_eq]
      exact rel_write hab p.1.toNat p.2 _ _)) xs (i, x) h

theorem set_ofByteArray (bs : ByteArray) (i : Nat) (x : K)
    (h : i < (ofByteArray bs : Buffer K).size) :
    (ofByteArray bs : Buffer K).set i x h =
      ofByteArray (write bs (i * n) x (mul_add_le_of_lt_div h)) :=
  rfl

theorem uset_ofByteArray (bs : ByteArray) (i : USize) (x : K)
    (h : i.toNat < (ofByteArray bs : Buffer K).size) :
    (ofByteArray bs : Buffer K).uset i x h =
      ofByteArray (uwrite bs i x (mul_add_le_of_lt_div h)) :=
  rfl

/-- Exchange elements `i` and `j`: both are read, then both are written. -/
@[inline] def swap (xs : Buffer K) (i j : Nat) (hi : i < xs.size) (hj : j < xs.size) : Buffer K :=
  let a := xs.get i hi
  let b := xs.get j hj
  (xs.set i b hi).set j a (by
    have : (xs.set i b hi).size = xs.size := by
      induction xs using Buffer.ind with | _ bs => ?_
      simp [set_ofByteArray]
    rw [this]; exact hj)

/-! ### Laws -/

@[simp] theorem size_set (xs : Buffer K) (i : Nat) (x : K) (h : i < xs.size) :
    (xs.set i x h).size = xs.size := by
  induction xs using Buffer.ind with | _ bs => ?_
  simp [set_ofByteArray]

@[simp] theorem size_uset (xs : Buffer K) (i : USize) (x : K) (h : i.toNat < xs.size) :
    (xs.uset i x h).size = xs.size := by
  induction xs using Buffer.ind with | _ bs => ?_
  simp [uset_ofByteArray]

theorem uset_eq_set (xs : Buffer K) (i : USize) (x : K) (h : i.toNat < xs.size) :
    xs.uset i x h = xs.set i.toNat x h := by
  induction xs using Buffer.ind with | _ bs => ?_
  exact congrArg ofByteArray uwrite_eq

@[simp] theorem get_set_eq (xs : Buffer K) (i : Nat) (x : K) (h : i < xs.size)
    (h' : i < (xs.set i x h).size) : (xs.set i x h).get i h' = x := by
  induction xs using Buffer.ind with | _ bs => ?_
  exact read_write

theorem get_set_ne (xs : Buffer K) (i j : Nat) (x : K) (h : i < xs.size) (hij : j ≠ i)
    (hj : j < (xs.set i x h).size) :
    (xs.set i x h).get j hj = xs.get j (by simpa using hj) := by
  induction xs using Buffer.ind with | _ bs => ?_
  exact read_write_of_disjoint (W := K) _ _ (mul_add_le_or n hij)

theorem toArray_set (xs : Buffer K) (i : Nat) (x : K) (h : i < xs.size) :
    (xs.set i x h).toArray = xs.toArray.set i x (by simpa using h) := by
  apply Array.ext
  · simp
  · intro j hj₁ hj₂
    simp only [getElem_toArray, Array.getElem_set]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      rw [get_set_ne _ _ _ _ _ (Ne.symm hij)]

@[simp] theorem size_swap (xs : Buffer K) (i j : Nat) (hi : i < xs.size) (hj : j < xs.size) :
    (xs.swap i j hi hj).size = xs.size := by
  simp [swap]

theorem toArray_swap (xs : Buffer K) (i j : Nat) (hi : i < xs.size) (hj : j < xs.size) :
    (xs.swap i j hi hj).toArray =
      xs.toArray.swap i j (by simpa using hi) (by simpa using hj) := by
  simp only [swap, toArray_set, Array.swap, get_eq_getElem_toArray]

end Buffer

end NumLean
