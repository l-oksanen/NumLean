module

public import Batteries.Data.FloatArray
import all Batteries.Data.FloatArray
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace FloatArray

@[simp]
theorem size_push (xs : FloatArray) (x : Float) :
    (xs.push x).size = xs.size + 1 := by
  cases xs
  simp [FloatArray.push, FloatArray.size]

@[simp]
theorem size_set (xs : FloatArray) (i : Nat) (x : Float) (h : i < xs.size) :
    (xs.set i x h).size = xs.size := by
  cases xs with
  | mk data =>
    change (data.set i x _).size = data.size
    exact Array.size_set _

@[simp]
theorem size_uset (xs : FloatArray) (i : USize) (x : Float) (h : i.toNat < xs.size) :
    (xs.uset i x h).size = xs.size := by
  cases xs with
  | mk data =>
    change (data.uset i x _).size = data.size
    exact Array.size_uset _

@[simp]
theorem get_set_eq (xs : FloatArray) (i : Nat) (x : Float) (h : i < xs.size) :
    (xs.set i x h).get i (by simp [h]) = x := by
  cases xs with
  | mk data =>
    change i < data.size at h
    simpa only [FloatArray.set, FloatArray.get] using
      Array.getElem_set_self (xs := data) h (v := x)

theorem get_set_ne (xs : FloatArray) {i j : Nat} (x : Float) (hi : i < xs.size)
    (hj : j < (xs.set i x hi).size) (hij : j ≠ i) :
    (xs.set i x hi).get j hj = xs.get j (by simpa using hj) := by
  cases xs with
  | mk data =>
    change i < data.size at hi
    change j < (data.set i x hi).size at hj
    simp only [FloatArray.set, FloatArray.get]
    rw [Array.getElem_set]
    simp [Ne.symm hij]
    rfl

@[simp]
theorem get_push_lt (xs : FloatArray) (x : Float) (i : Nat) (h : i < xs.size) :
    (xs.push x).get i (by rw [size_push]; exact Nat.lt_succ_of_lt h) = xs.get i h := by
  cases xs with
  | mk data =>
    have h' : i < data.size := by simpa [FloatArray.size] using h
    simp only [FloatArray.push, FloatArray.get]
    rw [Array.getElem_push]
    simp [h']
    rfl

@[simp]
theorem get_push_eq (xs : FloatArray) (x : Float) :
    (xs.push x).get xs.size (by simp) = x := by
  cases xs
  simp [FloatArray.push, FloatArray.get, FloatArray.size]

@[extern "numlean_float_array_replicate"]
def replicate (n : @& Nat) (x : Float) : FloatArray where
  data := Array.replicate n x

@[simp]
theorem size_replicate (n : Nat) (x : Float) :
    (replicate n x).size = n := by
  simp [replicate, size]

@[extern "numlean_float_array_replicate2"]
def replicate2 (n : @& Nat) (x y : Float) : FloatArray where
  data := Array.ofFn fun i : Fin (2 * n) => if i.val % 2 = 0 then x else y

@[simp]
theorem size_replicate2 (n : Nat) (x y : Float) :
    (replicate2 n x y).size = 2 * n := by
  simp [replicate2, size]

theorem get_replicate2_even (n i : Nat) (x y : Float)
    (h : 2 * i < (replicate2 n x y).size) :
    (replicate2 n x y).get (2 * i) h = x := by
  change 2 * i < (Array.ofFn (fun j : Fin (2 * n) => if j.val % 2 = 0 then x else y)).size at h
  change getElem (Array.ofFn (fun j : Fin (2 * n) => if j.val % 2 = 0 then x else y)) (2 * i) h = x
  rw [Array.getElem_ofFn]
  simp

theorem get_replicate2_odd (n i : Nat) (x y : Float)
    (h : 2 * i + 1 < (replicate2 n x y).size) :
    (replicate2 n x y).get (2 * i + 1) h = y := by
  change 2 * i + 1 < (Array.ofFn (fun j : Fin (2 * n) => if j.val % 2 = 0 then x else y)).size at h
  change getElem (Array.ofFn (fun j : Fin (2 * n) => if j.val % 2 = 0 then x else y)) (2 * i + 1) h = y
  rw [Array.getElem_ofFn]
  simp

@[extern "numlean_float_array_pop"]
def pop (xs : FloatArray) : FloatArray where
  data := xs.data.pop

@[simp]
theorem size_pop (xs : FloatArray) :
    xs.pop.size = xs.size - 1 := by
  cases xs
  simp [pop, size]

theorem get_pop (xs : FloatArray) (i : Nat) (h : i < xs.pop.size) (h' : i < xs.size) :
    xs.pop.get i h = xs.get i h' := by
  cases xs with
  | mk data =>
    simp only [pop, get]
    rw [Array.getElem_pop]
    rfl

@[extern "numlean_float_array_append"]
def append (xs ys : FloatArray) : FloatArray where
  data := xs.data ++ ys.data

@[simp]
theorem size_append (xs ys : FloatArray) :
    (xs.append ys).size = xs.size + ys.size := by
  cases xs
  cases ys
  simp [append, size]

@[simp]
theorem get_append_left (xs ys : FloatArray) (i : Nat) (h : i < xs.size) :
    (xs.append ys).get i (by rw [size_append]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)) =
      xs.get i h := by
  cases xs with
  | mk data =>
    cases ys with
    | mk data' =>
      have h' : i < data.size := by simpa [size] using h
      simp only [append, get]
      rw [Array.getElem_append]
      simp [h']
      rfl

@[simp]
theorem get_append_right (xs ys : FloatArray) (i : Nat) (h : i < ys.size) :
    (xs.append ys).get (xs.size + i) (by rw [size_append]; exact Nat.add_lt_add_left h _) =
      ys.get i h := by
  cases xs with
  | mk data =>
    cases ys with
    | mk data' =>
      have h' : i < data'.size := by simpa [size] using h
      simp only [append, get, size]
      rw [Array.getElem_append]
      have hn : ¬ data.size + i < data.size := by omega
      simp [hn]
      rfl

end FloatArray
