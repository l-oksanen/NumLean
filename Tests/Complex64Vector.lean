module

public import NumLean.Data.Scalars.Complex64.HasFlatRepr
public import NumLean.Data.Tensor.Basic

@[expose] public section

namespace NumLean.Tests.Complex64Vector

open NumLean.Complex64Vector

def x0 : NumLean.Complex64 := ⟨1.0, 2.0⟩
def x1 : NumLean.Complex64 := ⟨3.0, 4.0⟩
def x2 : NumLean.Complex64 := ⟨5.0, 6.0⟩

theorem replicate_real_slot :
    (replicate 2 x0).data.get (2 * 1) (by simp [replicate]) = x0.re := by
  exact FloatArray.get_replicate2_even 2 1 x0.re x0.im _

theorem replicate_imaginary_slot :
    (replicate 2 x0).data.get (2 * 1 + 1) (by simp [replicate]) = x0.im := by
  exact FloatArray.get_replicate2_odd 2 1 x0.re x0.im _

theorem set_specification :
    toVector (set (replicate 2 x0) 1 x1 (by omega)) =
      (toVector (replicate 2 x0)).set 1 x1 (by omega) :=
  toVector_set _ _ _ _

theorem swap_specification :
    toVector (swap (replicate 2 x0) 0 1 (by omega) (by omega)) =
      ((toVector (replicate 2 x0)).set 0 (toVector (replicate 2 x0))[1] (by omega)).set 1
        (toVector (replicate 2 x0))[0] (by omega) :=
  toVector_swap _ _ _ _ _

theorem append_specification :
    toVector (append (replicate 1 x0) (replicate 1 x1)) =
      (toVector (replicate 1 x0)).append (toVector (replicate 1 x1)) :=
  toVector_append _ _

theorem pop_push_specification :
    toVector (pop (push (replicate 2 x0) x1)) = toVector (replicate 2 x0) := by
  rw [toVector_pop, toVector_push]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_pop (by omega), Vector.getElem_push_lt hi]

theorem get_specification (xs : NumLean.Complex64Vector n) (i : Nat) (hi : i < n) :
    get xs i hi = (toVector xs)[i]'hi := by
  simp only [toVector, Vector.getElem_ofFn]

example : HasFlatRepr NumLean.Complex64 NumLean.Complex64Vector 1 := inferInstance

example : Tensor NumLean.Complex64 (Fin 2) :=
  ⟨replicate 2 x0⟩

def hasSlots4 (xs : NumLean.Complex64Vector 2) (a b c d : Float) : Bool :=
  xs.data.size == 4 &&
    xs.data.get 0 (by rw [xs.size_data]; omega) == a &&
    xs.data.get 1 (by rw [xs.size_data]; omega) == b &&
    xs.data.get 2 (by rw [xs.size_data]; omega) == c &&
    xs.data.get 3 (by rw [xs.size_data]; omega) == d

def hasSlots6 (xs : NumLean.Complex64Vector 3) (a b c d e f : Float) : Bool :=
  xs.data.size == 6 &&
    xs.data.get 0 (by rw [xs.size_data]; omega) == a &&
    xs.data.get 1 (by rw [xs.size_data]; omega) == b &&
    xs.data.get 2 (by rw [xs.size_data]; omega) == c &&
    xs.data.get 3 (by rw [xs.size_data]; omega) == d &&
    xs.data.get 4 (by rw [xs.size_data]; omega) == e &&
    xs.data.get 5 (by rw [xs.size_data]; omega) == f

def directOperationsPass : Bool :=
  let xs := replicate 2 x0
  let updated := set xs 1 x1 (by omega)
  let swapped := swap updated 0 1 (by omega) (by omega)
  let pushed := push swapped x2
  let popped := pop pushed
  let appended := append popped (replicate 1 x2)
  hasSlots4 xs 1.0 2.0 1.0 2.0 &&
    hasSlots4 updated 1.0 2.0 3.0 4.0 &&
    hasSlots4 swapped 3.0 4.0 1.0 2.0 &&
    hasSlots6 pushed 3.0 4.0 1.0 2.0 5.0 6.0 &&
    hasSlots4 popped 3.0 4.0 1.0 2.0 &&
    hasSlots6 appended 3.0 4.0 1.0 2.0 5.0 6.0

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do
    throw <| IO.userError s!"Complex64Vector packed-operation test failed: {name}"

def run : IO Unit := do
  let xs := replicate 2 x0
  let updated := set xs 1 x1 (by omega)
  let swapped := swap updated 0 1 (by omega) (by omega)
  let pushed := push swapped x2
  let popped := pop pushed
  let appended := append popped (replicate 1 x2)
  check "replicate size" <| xs.data.size == 4
  check "replicate real slot 0" <| xs.data.get 0 (by rw [xs.size_data]; omega) == 1.0
  check "replicate imaginary slot 0" <| xs.data.get 1 (by rw [xs.size_data]; omega) == 2.0
  check "replicate real slot 1" <| xs.data.get 2 (by rw [xs.size_data]; omega) == 1.0
  check "replicate imaginary slot 1" <| xs.data.get 3 (by rw [xs.size_data]; omega) == 2.0
  check "replicate" <| hasSlots4 xs 1.0 2.0 1.0 2.0
  check "set" <| hasSlots4 updated 1.0 2.0 3.0 4.0
  check "swap" <| hasSlots4 swapped 3.0 4.0 1.0 2.0
  check "push" <| hasSlots6 pushed 3.0 4.0 1.0 2.0 5.0 6.0
  check "pop" <| hasSlots4 popped 3.0 4.0 1.0 2.0
  check "append" <| hasSlots6 appended 3.0 4.0 1.0 2.0 5.0 6.0
  check "all operations" directOperationsPass

end NumLean.Tests.Complex64Vector
