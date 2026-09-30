module

public import NumLean.Data.Scalars.Complex64.Basic
public import NumLean.Data.Scalars.Float64.Float64Array
import all Init.Data.FloatArray.Basic

@[expose] public section

namespace NumLean

/- Complex values are stored as consecutive real and imaginary `Float64` slots. -/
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

private theorem List.foldl_pushPair_size (xs : List Complex64) (data : FloatArray) :
    (xs.foldl pushPair data).size = data.size + 2 * xs.length := by
  induction xs generalizing data with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl, List.length_cons, Nat.mul_succ]
    rw [ih, size_pushPair]
    omega

private theorem Array.foldl_pushPair_size (xs : Array Complex64) (data : FloatArray) :
    (xs.foldl pushPair data).size = data.size + 2 * xs.size := by
  rw [← Array.foldl_toList]
  simpa using List.foldl_pushPair_size xs.toList data

def emptyWithCapacity (c : Nat) : Complex64Vector 0 :=
  ⟨FloatArray.emptyWithCapacity (2 * c), by simp [FloatArray.emptyWithCapacity, FloatArray.size]⟩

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
      (by simp [xs.size_data]; omega), by
    simp [xs.size_data]⟩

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

@[inline]
def toVector (xs : Complex64Vector n) : Vector Complex64 n :=
  Vector.ofFn fun i => xs.get i i.isLt

theorem ext (xs ys : Complex64Vector n)
    (h : ∀ i (hi : i < n), xs.get i hi = ys.get i hi) : xs = ys := by
  cases xs with
  | mk x hx =>
    cases ys with
    | mk y hy =>
      congr 1
      apply FloatArray.ext
      apply Array.ext
      · change x.size = y.size
        omega
      · intro i hix hiy
        rcases Nat.mod_two_eq_zero_or_one i with hi | hi
        · have ei : i = 2 * (i / 2) := by
            rw [← Nat.mod_add_div i 2, hi]
            omega
          change i < x.size at hix
          have hj : i / 2 < n := by rw [hx] at hix; omega
          have he := congrArg Complex64.re (h (i / 2) hj)
          have hx' : 2 * (i / 2) < x.data.size := by change 2 * (i / 2) < x.size; rw [hx]; omega
          have hy' : 2 * (i / 2) < y.data.size := by change 2 * (i / 2) < y.size; rw [hy]; omega
          change x.data[2 * (i / 2)]'hx' = y.data[2 * (i / 2)]'hy' at he
          change x.data[i] = y.data[i]
          calc
            x.data[i] = x.data[2 * (i / 2)] := getElem_congr rfl ei hix
            _ = y.data[2 * (i / 2)] := he
            _ = y.data[i] := (getElem_congr rfl ei hiy).symm
        · have ei : i = 2 * (i / 2) + 1 := by
            rw [← Nat.mod_add_div i 2, hi]
            omega
          change i < x.size at hix
          have hj : i / 2 < n := by rw [hx] at hix; omega
          have he := congrArg Complex64.im (h (i / 2) hj)
          have hx' : 2 * (i / 2) + 1 < x.data.size := by change 2 * (i / 2) + 1 < x.size; rw [hx]; omega
          have hy' : 2 * (i / 2) + 1 < y.data.size := by change 2 * (i / 2) + 1 < y.size; rw [hy]; omega
          change x.data[2 * (i / 2) + 1]'hx' = y.data[2 * (i / 2) + 1]'hy' at he
          change x.data[i] = y.data[i]
          calc
            x.data[i] = x.data[2 * (i / 2) + 1] := getElem_congr rfl ei hix
            _ = y.data[2 * (i / 2) + 1] := he
            _ = y.data[i] := (getElem_congr rfl ei hiy).symm

theorem toVector_push (xs : Complex64Vector n) (x : Complex64) :
    toVector (push xs x) = (toVector xs).push x := by
  apply Vector.ext
  intro i hi
  by_cases h : i < n
  · rw [Vector.getElem_push_lt h]
    simp only [toVector, Vector.getElem_ofFn]
    change get (push xs x) i _ = get xs i _
    simp only [get, push]
    rw [Complex64.mk.injEq]
    simp only [pushPair]
    constructor
    · rw [FloatArray.get_push_lt, FloatArray.get_push_lt]
      all_goals (simp [FloatArray.size_push, xs.size_data]; omega)
    · rw [FloatArray.get_push_lt, FloatArray.get_push_lt]
      all_goals (simp [FloatArray.size_push, xs.size_data]; omega)
  · have hi' : i = n := by omega
    subst i
    cases x with
    | mk re im =>
      simp only [toVector, Vector.getElem_ofFn, get]
      rw [Vector.getElem_push_eq]
      rw [Complex64.mk.injEq]
      constructor
      · simpa [push, pushPair, xs.size_data] using FloatArray.get_push_eq xs.data re
      · simpa [push, pushPair, xs.size_data] using FloatArray.get_push_eq (xs.data.push re) im

theorem toVector_replicate (n : Nat) (x : Complex64) :
    toVector (replicate n x) = Vector.replicate n x := by
  apply Vector.ext
  intro i hi
  simp only [toVector, Vector.getElem_ofFn]
  rw [Vector.getElem_replicate]
  change get (replicate n x) i _ = x
  cases x with
  | mk re im =>
    simp only [get, replicate, Complex64.mk.injEq]
    constructor
    · exact FloatArray.get_replicate2_even n i re im _
    · exact FloatArray.get_replicate2_odd n i re im _

theorem toVector_pop (xs : Complex64Vector (n + 1)) :
    toVector (pop xs) = (toVector xs).pop := by
  apply Vector.ext
  intro i hi
  have hp : ((toVector xs).pop)[i]'hi = (toVector xs)[i]'(by omega) :=
    Vector.getElem_pop (by omega)
  calc
    (toVector (pop xs))[i]'hi = get (pop xs) i hi := by simp [toVector]
    _ = get xs i (Nat.lt_succ_of_lt hi) := by
      simp only [get, pop, Complex64.mk.injEq]
      constructor
      · rw [FloatArray.get_pop, FloatArray.get_pop]
        all_goals (simp [xs.size_data]; omega)
      · rw [FloatArray.get_pop, FloatArray.get_pop]
        all_goals (simp [xs.size_data]; omega)
    _ = (toVector xs)[i]'(Nat.lt_succ_of_lt hi) := by simp [toVector]
    _ = ((toVector xs).pop)[i]'hi := hp.symm

@[inline]
def ofVector (xs : Vector Complex64 n) : Complex64Vector n :=
  ⟨xs.foldl pushPair FloatArray.empty, by
    rw [← Vector.foldl_toArray]
    rw [Array.foldl_pushPair_size]
    simp [FloatArray.empty, FloatArray.emptyWithCapacity, FloatArray.size]⟩

theorem ofVector_push (xs : Vector Complex64 n) (x : Complex64) :
    ofVector (xs.push x) = push (ofVector xs) x := by
  simp only [ofVector, Vector.foldl_push, push]

private theorem vector_eq_pop_push (xs : Vector Complex64 (n + 1)) :
    xs = xs.pop.push xs[n] := by
  apply Vector.ext
  intro i hi
  by_cases h : i < n
  · calc
      xs[i] = xs.pop[i] := (Vector.getElem_pop (by omega)).symm
      _ = (xs.pop.push xs[n])[i] := (Vector.getElem_push_lt h).symm
  · have h' : i = n := by omega
    subst i
    exact Vector.getElem_push_eq.symm

theorem toVector_ofVector : ∀ {n} (xs : Vector Complex64 n), toVector (ofVector xs) = xs
  | 0, xs => by
    apply Vector.ext
    intro i hi
    omega
  | n + 1, xs => by
    rw [vector_eq_pop_push xs]
    calc
      toVector (ofVector (xs.pop.push xs[n])) = toVector (push (ofVector xs.pop) xs[n]) :=
        congrArg toVector (ofVector_push xs.pop xs[n])
      _ = (toVector (ofVector xs.pop)).push xs[n] := toVector_push _ _
      _ = xs.pop.push xs[n] := by rw [toVector_ofVector xs.pop]

theorem toVector_injective : Function.Injective (toVector : Complex64Vector n → Vector Complex64 n) := by
  intro xs ys h
  apply ext xs ys
  intro i hi
  have he := congrArg (fun v : Vector Complex64 n => v[i]'hi) h
  simpa [toVector] using he

theorem ofVector_toVector (xs : Complex64Vector n) : ofVector (toVector xs) = xs := by
  apply toVector_injective
  rw [toVector_ofVector]

end Complex64Vector

end NumLean
