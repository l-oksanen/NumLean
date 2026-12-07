/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Buffer.Ops

/-!
# Lemmas of the `Buffer` operations

The laws of the operations of `NumLean/Storage/Buffer/Ops.lean`: the sizes and elements after an
update (`Buffer.Lemmas.size_set`, `Buffer.Lemmas.get_set_eq`, `Buffer.Lemmas.get_set_ne`, `Buffer.Lemmas.toArray_set`,
`Buffer.Lemmas.set!_eq_set`, `Buffer.Lemmas.uset_eq_set`, `Buffer.Lemmas.get_uset_eq_ite`, `Buffer.Lemmas.toArray_swap`), after the size-changing
operations (`Buffer.Lemmas.size_push`, `Buffer.Lemmas.get_push_lt`, `Buffer.Lemmas.toArray_push`, `Buffer.Lemmas.pushAt_eq`, `Buffer.Lemmas.size_pushAt`, `Buffer.Lemmas.reserve_eq`,
`Buffer.Lemmas.get_pop`, `Buffer.Lemmas.toArray_append`, `Buffer.Lemmas.get_extract`, `Buffer.Lemmas.toArray_extract`) and after
`Buffer.copyRange` (`Buffer.Lemmas.size_copyRange`, `Buffer.Lemmas.get_copyRange`, `Buffer.Lemmas.toArray_copyRange`),
with the equations of each operation on `Buffer.ofByteArray` (`Buffer.Lemmas.uset_ofByteArray`,
`Buffer.Lemmas.push_ofByteArray`, `Buffer.Lemmas.pushAt_ofByteArray`, …).
-/

@[expose] public section

namespace NumLean

open ByteRepr

namespace Buffer

open NumLean.Buffer.Lemmas
variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

theorem Lemmas.uset_ofByteArray (bs : ByteArray) (i : USize) (x : K)
    (h : i.toNat < (ofByteArray bs : Buffer K).size) :
    (ofByteArray bs : Buffer K).uset i x h =
      ofByteArray (uwriteElem bs i x (Nat.mul_add_le_of_lt_div h)) :=
  rfl

/-! ### Laws -/

@[simp] theorem Lemmas.size_set (xs : Buffer K) (i : Nat) (x : K) (h : i < xs.size) :
    (xs.set i x h).size = xs.size := by
  induction xs using Buffer.Lemmas.ind with | _ bs => ?_
  simp [set_ofByteArray]

theorem Lemmas.set!_eq_set (xs : Buffer K) (i : Nat) (x : K) (h : i < xs.size) :
    xs.set! i x = xs.set i x h := by
  simp [set!, h]

theorem Lemmas.set!_of_le (xs : Buffer K) (i : Nat) (x : K) (h : xs.size ≤ i) : xs.set! i x = xs := by
  simp [set!, Nat.not_lt.mpr h]

@[simp] theorem Lemmas.size_set! (xs : Buffer K) (i : Nat) (x : K) : (xs.set! i x).size = xs.size := by
  by_cases h : i < xs.size
  · rw [set!_eq_set _ _ _ h]; simp
  · rw [set!_of_le _ _ _ (Nat.not_lt.mp h)]

@[simp] theorem Lemmas.size_uset (xs : Buffer K) (i : USize) (x : K) (h : i.toNat < xs.size) :
    (xs.uset i x h).size = xs.size := by
  induction xs using Buffer.Lemmas.ind with | _ bs => ?_
  simp [uset_ofByteArray]

theorem Lemmas.uset_eq_set (xs : Buffer K) (i : USize) (x : K) (h : i.toNat < xs.size) :
    xs.uset i x h = xs.set i.toNat x h := by
  induction xs using Buffer.Lemmas.ind with | _ bs => ?_
  exact congrArg ofByteArray uwriteElem_eq

@[simp] theorem Lemmas.get_set_eq (xs : Buffer K) (i : Nat) (x : K) (h : i < xs.size)
    (h' : i < (xs.set i x h).size) : (xs.set i x h).get i h' = x := by
  induction xs using Buffer.Lemmas.ind with | _ bs => ?_
  exact read_write

theorem Lemmas.get_set_ne (xs : Buffer K) (i j : Nat) (x : K) (h : i < xs.size) (hij : j ≠ i)
    (hj : j < (xs.set i x h).size) :
    (xs.set i x h).get j hj = xs.get j (by simpa using hj) := by
  induction xs using Buffer.Lemmas.ind with | _ bs => ?_
  exact read_write_of_disjoint (W := K) _ _ (Nat.mul_add_le_or_mul_add_le_of_ne n hij)

/-- Reading a slot of a buffer after a write: the written value at the written slot, the old one elsewhere. -/
theorem Lemmas.get_uset_eq_ite (xs : Buffer K) (u : USize) (v : K)
    (h : u.toNat < xs.size) (q : Nat) (hq : q < (xs.uset u v h).size) :
    (xs.uset u v h).get q hq = if u.toNat = q then v else xs.get q (by simpa using hq) := by
  simp only [uset_eq_set]
  by_cases e : u.toNat = q
  · subst e
    simp
  · simp only [e, ↓reduceIte]
    exact get_set_ne _ _ _ _ _ (Ne.symm e) _

theorem Lemmas.toArray_set (xs : Buffer K) (i : Nat) (x : K) (h : i < xs.size) :
    (xs.set i x h).toArray = xs.toArray.set i x (by simpa using h) := by
  apply Array.ext
  · simp
  · intro j hj₁ hj₂
    simp only [getElem_toArray, Array.getElem_set]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      rw [get_set_ne _ _ _ _ _ (Ne.symm hij)]

theorem Lemmas.toArray_set! (xs : Buffer K) (i : Nat) (x : K) :
    (xs.set! i x).toArray = xs.toArray.setIfInBounds i x := by
  by_cases h : i < xs.size
  · rw [set!_eq_set _ _ _ h, toArray_set, Array.setIfInBounds, dite_eq_left (by simpa using h)]
  · rw [set!_of_le _ _ _ (Nat.not_lt.mp h), Array.setIfInBounds, dite_eq_right (by simpa using h)]

@[simp] theorem Lemmas.size_swap (xs : Buffer K) (i j : Nat) (hi : i < xs.size) (hj : j < xs.size) :
    (xs.swap i j hi hj).size = xs.size := by
  simp [swap]

theorem Lemmas.toArray_swap (xs : Buffer K) (i j : Nat) (hi : i < xs.size) (hj : j < xs.size) :
    (xs.swap i j hi hj).toArray =
      xs.toArray.swap i j (by simpa using hi) (by simpa using hj) := by
  simp only [swap, toArray_set, Array.swap, get_eq_getElem_toArray]

theorem Lemmas.push_ofByteArray (bs : ByteArray) (x : K) :
    (ofByteArray bs : Buffer K).push x = ofByteArray (pushBytes bs x) :=
  rfl

theorem Lemmas.pushAt_ofByteArray (bs : ByteArray) (k : USize)
    (hk : k.toNat = (ofByteArray bs : Buffer K).size) (x : K) :
    (ofByteArray bs : Buffer K).pushAt k hk x = pushAtBody bs k x hk :=
  rfl

/-- `pushAt` is `push`. -/
theorem Lemmas.pushAt_eq (xs : Buffer K) (k : USize) (hk : k.toNat = xs.size) (x : K) :
    xs.pushAt k hk x = xs.push x := by
  induction xs using Buffer.Lemmas.ind with | _ bs => ?_
  exact pushAtBody_eq bs k x hk

@[simp] theorem Lemmas.reserve_eq (xs : Buffer K) (m : Nat) : xs.reserve m = xs := by
  induction xs using Buffer.Lemmas.ind with | _ bs => ?_
  rfl

theorem Lemmas.pop_ofByteArray (bs : ByteArray) :
    (ofByteArray bs : Buffer K).pop = ofByteArray (popBytes n bs) :=
  rfl

theorem Lemmas.append_ofByteArray (a b : ByteArray) :
    (ofByteArray a : Buffer K).append (ofByteArray b) = ofByteArray (appendBytes n a b) :=
  rfl

theorem Lemmas.extract_ofByteArray (bs : ByteArray) (start stop : Nat) :
    (ofByteArray bs : Buffer K).extract start stop = ofByteArray (extractBytes n bs start stop) :=
  rfl

theorem Lemmas.copyRange_ofByteArray (src : ByteArray) (srcOff : Nat) (dst : ByteArray) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ (ofByteArray src : Buffer K).size)
    (hdst : dstOff + len ≤ (ofByteArray dst : Buffer K).size) :
    (ofByteArray src : Buffer K).copyRange srcOff (ofByteArray dst) dstOff len hsrc hdst =
      ofByteArray (copyRangeBytes n src srcOff dst dstOff len hsrc hdst) :=
  rfl

/-! ### Laws of the size-changing operations -/

@[simp] theorem Lemmas.size_push (xs : Buffer K) (x : K) : (xs.push x).size = xs.size + 1 := by
  induction xs using Buffer.Lemmas.ind with | _ bs => ?_
  exact size_pushBytes_div bs x

@[simp] theorem Lemmas.size_pushAt (xs : Buffer K) (k : USize) (hk : k.toNat = xs.size) (x : K) :
    (xs.pushAt k hk x).size = xs.size + 1 := by
  rw [pushAt_eq]; exact size_push xs x

theorem Lemmas.get_push_lt (xs : Buffer K) (x : K) {i : Nat} (hi : i < xs.size)
    (h : i < (xs.push x).size) : (xs.push x).get i h = xs.get i hi := by
  induction xs using Buffer.Lemmas.ind with | _ bs => ?_
  exact read_pushBytes_lt bs x hi _

@[simp] theorem Lemmas.get_push_eq (xs : Buffer K) (x : K) (h : xs.size < (xs.push x).size) :
    (xs.push x).get xs.size h = x := by
  induction xs using Buffer.Lemmas.ind with | _ bs => ?_
  exact read_pushBytes_eq bs x rfl _

theorem Lemmas.toArray_push (xs : Buffer K) (x : K) : (xs.push x).toArray = xs.toArray.push x := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp only [getElem_toArray, Array.getElem_push, size_toArray]
    split
    · exact get_push_lt _ _ _ _
    · have : i = xs.size := by simp at h₁; omega
      subst this; simp

theorem Lemmas.toArray_reserve (xs : Buffer K) (m : Nat) : (xs.reserve m).toArray = xs.toArray := by
  rw [reserve_eq]

@[simp] theorem Lemmas.size_pop (xs : Buffer K) : xs.pop.size = xs.size - 1 := by
  induction xs using Buffer.Lemmas.ind with | _ bs => ?_
  exact size_popBytes_div bs

theorem Lemmas.get_pop (xs : Buffer K) {i : Nat} (h : i < xs.pop.size) :
    xs.pop.get i h = xs.get i (by simp at h; omega) := by
  induction xs using Buffer.Lemmas.ind with | _ bs => ?_
  exact read_popBytes bs (by simpa using h) _

theorem Lemmas.toArray_pop (xs : Buffer K) : xs.pop.toArray = xs.toArray.pop := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp only [getElem_toArray, Array.getElem_pop]
    exact get_pop _ _

@[simp] theorem Lemmas.size_extract (xs : Buffer K) (start stop : Nat) :
    (xs.extract start stop).size = min stop xs.size - start := by
  induction xs using Buffer.Lemmas.ind with | _ bs => ?_
  exact size_extractBytes_div bs start stop

theorem Lemmas.get_extract (xs : Buffer K) (start stop : Nat) {i : Nat}
    (h : i < (xs.extract start stop).size) :
    (xs.extract start stop).get i h = xs.get (start + i) (by simp at h; omega) := by
  induction xs using Buffer.Lemmas.ind with | _ bs => ?_
  exact read_extractBytes bs start stop (by simpa using h) _

theorem Lemmas.toArray_extract (xs : Buffer K) (start stop : Nat) :
    (xs.extract start stop).toArray = xs.toArray.extract start stop := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp only [getElem_toArray, Array.getElem_extract]
    exact get_extract _ _ _ _

@[simp] theorem Lemmas.size_append (xs ys : Buffer K) : (xs.append ys).size = xs.size + ys.size := by
  induction xs using Buffer.Lemmas.ind with | _ a => ?_
  induction ys using Buffer.Lemmas.ind with | _ b => ?_
  exact size_appendBytes_div a b

theorem Lemmas.get_append_left (xs ys : Buffer K) {i : Nat} (hi : i < xs.size)
    (h : i < (xs.append ys).size) : (xs.append ys).get i h = xs.get i hi := by
  induction xs using Buffer.Lemmas.ind with | _ a => ?_
  induction ys using Buffer.Lemmas.ind with | _ b => ?_
  exact read_appendBytes_left a b hi _

theorem Lemmas.get_append_right (xs ys : Buffer K) {i : Nat} (hi : xs.size ≤ i)
    (h : i < (xs.append ys).size) :
    (xs.append ys).get i h = ys.get (i - xs.size) (by simp at h; omega) := by
  induction xs using Buffer.Lemmas.ind with | _ a => ?_
  induction ys using Buffer.Lemmas.ind with | _ b => ?_
  have := size_appendBytes_div (n := n) a b
  exact read_appendBytes_right a b hi
    (by simp only [append_ofByteArray, size_ofByteArray] at h hi ⊢; omega) _

theorem Lemmas.toArray_append (xs ys : Buffer K) :
    (xs.append ys).toArray = xs.toArray ++ ys.toArray := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp only [getElem_toArray, Array.getElem_append, size_toArray]
    split
    · exact get_append_left _ _ _ _
    · exact get_append_right _ _ (by omega) _

@[simp] theorem Lemmas.size_copyRange (src : Buffer K) (srcOff : Nat) (dst : Buffer K) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (hdst : dstOff + len ≤ dst.size) :
    (src.copyRange srcOff dst dstOff len hsrc hdst).size = dst.size := by
  induction src using Buffer.Lemmas.ind with | _ s => ?_
  induction dst using Buffer.Lemmas.ind with | _ d => ?_
  exact congrArg (· / n) (size_copyRangeBytes s srcOff d dstOff len hsrc hdst)

/-- Element `i` of the copy: element `i - dstOff + srcOff` of `src` in the copied range, element `i`
of `dst` elsewhere. -/
theorem Lemmas.get_copyRange (src : Buffer K) (srcOff : Nat) (dst : Buffer K) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (hdst : dstOff + len ≤ dst.size) (i : Nat)
    (h : i < (src.copyRange srcOff dst dstOff len hsrc hdst).size) :
    (src.copyRange srcOff dst dstOff len hsrc hdst).get i h =
      if hi : dstOff ≤ i ∧ i < dstOff + len then src.get (i - dstOff + srcOff) (by omega)
      else dst.get i (by simpa using h) := by
  induction src using Buffer.Lemmas.ind with | _ s => ?_
  induction dst using Buffer.Lemmas.ind with | _ d => ?_
  split
  · next hm => exact read_copyRangeBytes_of_mem _ _ _ _ _ _ _ hm.1 hm.2 _
  · next hm =>
    exact read_copyRangeBytes_of_not_mem _ _ _ _ _ _ _ (by omega) (by simpa using h) _

theorem Lemmas.toArray_copyRange (src : Buffer K) (srcOff : Nat) (dst : Buffer K) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (hdst : dstOff + len ≤ dst.size) :
    (src.copyRange srcOff dst dstOff len hsrc hdst).toArray =
      dst.toArray.extract 0 dstOff ++ src.toArray.extract srcOff (srcOff + len) ++
        dst.toArray.extract (dstOff + len) dst.size := by
  apply Array.ext
  · simp; omega
  · intro i h₁ h₂
    simp only [getElem_toArray, get_copyRange, Array.getElem_append, Array.getElem_extract,
      Array.size_extract, Array.size_append, size_toArray]
    have e₁ : min dstOff dst.size = dstOff := Nat.min_eq_left (by omega)
    have e₂ : min (srcOff + len) src.size = srcOff + len := Nat.min_eq_left hsrc
    simp only [e₁, e₂, Nat.sub_zero, Nat.zero_add, Nat.add_sub_cancel_left]
    split <;> split <;> (try split) <;> first | omega | (congr 1; done) | (congr 1; omega)

end Buffer

end NumLean
