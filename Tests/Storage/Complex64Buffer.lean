/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.Complex64.Storage
public import NumLean.Tensor.BasicLemmas
public import Tests.Util

/-! Packed `Complex64` storage: `Buffer Complex64` stores interleaved `re, im` doubles, 16 bytes
per element.  The `ArrayType` operations (`replicate`, `set`, `swap`, `push`, `pop`, `append`) are
checked against their `Array` specification, both as theorems and on concrete data, and a
`Tensor Complex64 (Fin n)` is built on the buffer. -/

@[expose] public section

namespace NumLean.Tests.Complex64Buffer

open NumLean

def x0 : Complex64 := ⟨1.0, 2.0⟩
def x1 : Complex64 := ⟨3.0, 4.0⟩
def x2 : Complex64 := ⟨5.0, 6.0⟩

abbrev B := Buffer Complex64

local instance : Inhabited Complex64 := ⟨⟨0.0, 0.0⟩⟩

theorem toArray_set_specification :
    ArrayType.toArray (ArrayType.set (Ks := B) (ArrayType.replicate 2 x0) 1 x1 (by simp)) =
      (Array.replicate 2 x0).set 1 x1 (by simp) := by
  simp

theorem toArray_swap_specification :
    ArrayType.toArray (ArrayType.swap (Ks := B) (ArrayType.replicate 2 x0) 0 1 (by simp)
      (by simp)) = (Array.replicate 2 x0).swap 0 1 (by simp) (by simp) := by
  simp

theorem toArray_append_specification :
    ArrayType.toArray (ArrayType.append (Ks := B) (ArrayType.replicate 1 x0)
      (ArrayType.replicate 1 x1)) = Array.replicate 1 x0 ++ Array.replicate 1 x1 := by
  simp

theorem pop_push_specification :
    ArrayType.toArray (ArrayType.pop (ArrayType.push (Ks := B) (ArrayType.replicate 2 x0) x1)) =
      ArrayType.toArray (ArrayType.replicate (Ks := B) 2 x0) := by
  simp

theorem get_specification (xs : B) (i : Nat) (hi : i < ArrayType.size xs) :
    ArrayType.get xs i hi = (ArrayType.toArray xs)[i]'(by simpa using hi) :=
  ArrayType.get_eq xs i hi

example : HasFlatRepr Complex64 B 1 := inferInstance

example : Tensor Complex64 (Fin 2) := Tensor.replicate x0

/-- `xs` holds exactly the elements `ys`, compared component by component. -/
def hasElems (xs : B) (ys : Array Complex64) : Bool :=
  xs.size == ys.size &&
    (List.range ys.size).all fun i =>
      if h : i < xs.size then
        (xs.get i h).re == ys[i]!.re && (xs.get i h).im == ys[i]!.im
      else false

open NumLean.Tests.Util

def setD (xs : B) (i : Nat) (x : Complex64) : B :=
  if h : i < xs.size then xs.set i x h else xs

def swapD (xs : B) (i j : Nat) : B :=
  if hi : i < xs.size then if hj : j < xs.size then xs.swap i j hi hj else xs else xs

def run : IO Unit := do
  let xs : B := Buffer.replicate 2 x0
  let updated := setD xs 1 x1
  let swapped := swapD updated 0 1
  let pushed := swapped.push x2
  let popped := pushed.pop
  let appended := popped.append (Buffer.replicate 1 x2)
  check "replicate" <| hasElems xs #[x0, x0]
  check "set" <| hasElems updated #[x0, x1]
  check "set leaves the shared buffer alone" <| hasElems xs #[x0, x0]
  check "swap" <| hasElems swapped #[x1, x0]
  check "push" <| hasElems pushed #[x1, x0, x2]
  check "pop" <| hasElems popped #[x1, x0]
  check "append" <| hasElems appended #[x1, x0, x2]
  let t : Tensor Complex64 (Fin 3) := Tensor.ofFn fun i => ⟨i.val.toFloat, 2.0 * i.val.toFloat⟩
  check "tensor ofFn" <| (List.range 3).all fun i =>
    t.toVector.toArray[i]!.re == i.toFloat && t.toVector.toArray[i]!.im == 2.0 * i.toFloat
  let t' := t.set (2 : Fin 3) x2
  check "tensor set" <| t'.toVector.toArray[2]!.re == 5.0 && t'.toVector.toArray[2]!.im == 6.0
    && t.toVector.toArray[2]!.re == 2.0

end NumLean.Tests.Complex64Buffer
