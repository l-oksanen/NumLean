module

public import NumLean.Data.Scalars.Complex64.Basic
public import NumLean.Data.Scalars.Float64.Float64Array
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace NumLean

structure Complex64Vector (n : Nat) where
  data : FloatArray
  size_data : data.size = 2 * n

namespace Complex64Vector

@[inline]
def pushPair (data : FloatArray) (x : Complex64) : FloatArray :=
  (data.push x.re).push x.im

private theorem size_pushPair (data : FloatArray) (x : Complex64) :
    (pushPair data x).size = data.size + 2 := by
  simp [pushPair, Nat.add_assoc]

def emptyWithCapacity (c : Nat) : Complex64Vector 0 :=
  ⟨FloatArray.emptyWithCapacity (2 * c), by
    simp [FloatArray.emptyWithCapacity, FloatArray.size]⟩

@[inline]
def get (xs : Complex64Vector n) (i : Nat) (h : i < n := by get_elem_tactic) : Complex64 :=
  ⟨xs.data.get (2 * i) (by rw [xs.size_data]; omega),
    xs.data.get (2 * i + 1) (by rw [xs.size_data]; omega)⟩

instance {n : Nat} : GetElem (Complex64Vector n) Nat Complex64 fun _ i => i < n where
  getElem xs i h := xs.get i h

@[inline]
def set (xs : Complex64Vector n) (i : Nat) (x : Complex64) (h : i < n := by get_elem_tactic) :
    Complex64Vector n :=
  ⟨(xs.data.set (2 * i) x.re (by rw [xs.size_data]; omega)).set (2 * i + 1) x.im
      (by simp [xs.size_data]; omega), by simp [xs.size_data]⟩

@[inline]
def pop (xs : Complex64Vector (n + 1)) : Complex64Vector n :=
  ⟨xs.data.pop.pop, by simp [xs.size_data]; omega⟩

def replicate (n : Nat) (x : Complex64) : Complex64Vector n :=
  ⟨FloatArray.replicate2 n x.re x.im, FloatArray.size_replicate2 n x.re x.im⟩

@[inline]
def swap (xs : Complex64Vector n) (i j : Nat)
    (hi : i < n := by get_elem_tactic) (hj : j < n := by get_elem_tactic) : Complex64Vector n :=
  set (set xs i (get xs j hj) hi) j (get xs i hi) hj

@[inline]
def push (xs : Complex64Vector n) (x : Complex64) : Complex64Vector (n + 1) :=
  ⟨pushPair xs.data x, by rw [size_pushPair, xs.size_data]; omega⟩

@[inline]
def append (xs : Complex64Vector m) (ys : Complex64Vector n) : Complex64Vector (m + n) :=
  ⟨xs.data.append ys.data, by simp [xs.size_data, ys.size_data]; omega⟩

theorem get_push_lt (xs : Complex64Vector n) (x : Complex64) (i : Nat) (h : i < n) :
    get (push xs x) i (Nat.lt_succ_of_lt h) = get xs i h := by
  simp only [get, push, Complex64.mk.injEq, pushPair]
  constructor
  · rw [FloatArray.get_push_lt, FloatArray.get_push_lt]
    all_goals (simp [FloatArray.size_push, xs.size_data]; omega)
  · rw [FloatArray.get_push_lt, FloatArray.get_push_lt]
    all_goals (simp [FloatArray.size_push, xs.size_data]; omega)

theorem get_push_eq (xs : Complex64Vector n) (x : Complex64) :
    get (push xs x) n (Nat.lt_add_one n) = x := by
  cases x with
  | mk re im =>
    simp only [get, push, Complex64.mk.injEq, pushPair]
    constructor
    · simpa [xs.size_data] using FloatArray.get_push_eq xs.data re
    · simpa [FloatArray.size_push, xs.size_data] using FloatArray.get_push_eq (xs.data.push re) im

theorem get_append_left (xs : Complex64Vector m) (ys : Complex64Vector n) (i : Nat) (h : i < m) :
    get (append xs ys) i (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)) = get xs i h := by
  simp only [get, append, Complex64.mk.injEq]
  constructor <;> apply FloatArray.get_append_left

theorem get_append_right (xs : Complex64Vector m) (ys : Complex64Vector n) (i : Nat) (h : i < n) :
    get (append xs ys) (m + i) (Nat.add_lt_add_left h m) = get ys i h := by
  simp only [get, append, Complex64.mk.injEq]
  constructor
  · simpa [xs.size_data, Nat.mul_add, Nat.add_assoc] using
      FloatArray.get_append_right xs.data ys.data (2 * i) (by rw [ys.size_data]; omega)
  · simpa [xs.size_data, Nat.mul_add, Nat.add_assoc] using
      FloatArray.get_append_right xs.data ys.data (2 * i + 1) (by rw [ys.size_data]; omega)

theorem get_set_eq (xs : Complex64Vector n) (i : Nat) (x : Complex64) (h : i < n) :
    get (set xs i x h) i h = x := by
  cases x with
  | mk re im =>
    simp only [get, set]
    rw [Complex64.mk.injEq]
    constructor
    · rw [FloatArray.get_set_ne, FloatArray.get_set_eq]
      omega
    · rw [FloatArray.get_set_eq]

theorem get_set_ne (xs : Complex64Vector n) (i j : Nat) (x : Complex64)
    (hi : i < n) (hj : j < n) (hji : j ≠ i) :
    get (set xs i x hi) j hj = get xs j hj := by
  simp only [get, set, Complex64.mk.injEq]
  constructor <;> rw [FloatArray.get_set_ne, FloatArray.get_set_ne]
  all_goals omega

theorem get_swap_left (xs : Complex64Vector n) (i j : Nat) (hi : i < n) (hj : j < n)
    (hij : i ≠ j) : get (swap xs i j hi hj) i hi = get xs j hj := by
  simp only [swap]
  rw [get_set_ne]
  · rw [get_set_eq]
  · exact hij

theorem get_swap_right (xs : Complex64Vector n) (i j : Nat) (hi : i < n) (hj : j < n) :
    get (swap xs i j hi hj) j hj = get xs i hi := by
  simp only [swap]
  rw [get_set_eq]

end Complex64Vector

end NumLean
