/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Util
public meta import Tests.Util

@[expose] public section

/-!
`Complex32` tensors on `Buffer Complex32` (interleaved `re, im` floats, 8 bytes per element):

* the ring operations `+`, `-`, `-x`, `z • x`, `dot`, `*ᵥ` (generic `TensorRingOps` instance, `USize`
  loops) against the entry-wise `Complex32` operations;
* the real action of `Float32` (`SMul`, `Axpy`, `Inner`, the generic
  `Tensor/Internal/RealAction.lean`) against the route through the complex scalar
  `algebraMap a : Complex32`.

Everything is compared exactly (`==` per component) on small-integer data, for which every
operation is exact in `Float32`. The real inner product is also compared exactly on data that
rounds, against its four-lane summation order written out per component.  The checks run when this module is elaborated, so a failure fails
`lake build Tests`.
-/

namespace NumLean.Tests.Complex32Tensor

open NumLean

open NumLean.Tests.Util

/-- Small-integer values, for which every operation below is exact. -/
def smallInt (seed i : Nat) : Float32 :=
  ((seed * 7 + i * 13) % 11).toFloat32 - 5.0

/-- Values in `(-1, 1)` that are not exact in `Float32` sums. -/
def frac (seed i : Nat) : Float32 :=
  ((seed * 2654435761 + i * 40503 + 12345) % 1000003).toFloat32 / 500001.5 - 1.0

def mk (n seed : Nat) : Tensor Complex32 (Fin n) :=
  Tensor.ofFn fun i => ⟨smallInt seed (2 * i.val), smallInt seed (2 * i.val + 1)⟩

def entries {n : Nat} (x : Tensor Complex32 (Fin n)) : List Complex32 :=
  (List.finRange n).map fun i => x[i]

def tensorEq {n : Nat} (x y : Tensor Complex32 (Fin n)) : Bool :=
  entries x == entries y

def f32s : List Float32 := [0, 1, -2, 0.25, 3]
def c32s : List Complex32 := [⟨1, 2⟩, ⟨-3, 0.5⟩, ⟨0, 0⟩, ⟨4, -8⟩]

/-- Entry-wise `f` of two tensors, as a list. -/
def zipEntries {n : Nat} (f : Complex32 → Complex32 → Complex32) (x y : Tensor Complex32 (Fin n)) :
    List Complex32 :=
  (entries x).zipWith f (entries y)

def ringCase (n : Nat) : IO Unit := do
  let x := mk n 1
  let y := mk n 2
  check s!"add, n = {n}" <| entries (x + y) == zipEntries (· + ·) x y
  check s!"sub, n = {n}" <| entries (x - y) == zipEntries (· - ·) x y
  check s!"neg, n = {n}" <| entries (-x) == (entries x).map (- ·)
  for z in c32s do
    check s!"complex smul, n = {n}" <| entries (z • x) == (entries x).map (z * ·)
  -- `x` and `y` are shared above: they are used again here
  check s!"inputs unchanged, n = {n}" <| tensorEq x (mk n 1) && tensorEq y (mk n 2)
  let dot := x.dot y
  let ref := (zipEntries (fun a b => star a * b) x y).foldl (· + ·) (0 : Complex32)
  check s!"dot, n = {n}" <| dot == ref

def realCase (n : Nat) : IO Unit := do
  for a in f32s do
    let x := mk n 1
    let y := mk n 2
    let c : Complex32 := AlgebraOps.algebraMap a
    check s!"real smul, n = {n}" <| tensorEq (a • x) (c • x)
    check s!"real axpy, n = {n}" <| tensorEq (Axpy.axpy a x y) (Axpy.axpy c x y)
    check s!"real action keeps shared inputs, n = {n}" <|
      tensorEq x (mk n 1) && tensorEq y (mk n 2) && tensorEq (a • x) (c • x)
  let x := mk n 3
  let y := mk n 4
  let real : Float32 := inner Float32 x y
  let viaComplex : Float32 := RCOps.re (R := Float32) (inner Complex32 x y)
  check s!"real inner, n = {n}" <| real == viaComplex
  -- the four-lane order of `Tensor.realInner` on data that rounds: lane `j` sums the products of
  -- the interleaved components `k ≡ j (mod 4)`, and the result is `(l₀ + l₁) + (l₂ + l₃)`
  let x : Tensor Complex32 (Fin n) := Tensor.ofFn fun i => ⟨frac 1 (2 * i.val), frac 1 (2 * i.val + 1)⟩
  let y : Tensor Complex32 (Fin n) := Tensor.ofFn fun i => ⟨frac 2 (2 * i.val), frac 2 (2 * i.val + 1)⟩
  let comp (v : Tensor Complex32 (Fin n)) (k : Nat) : Float32 :=
    let z := (entries v)[k / 2]!
    if k % 2 == 0 then z.re else z.im
  let lane (j : Nat) : Float32 :=
    (List.range (2 * n)).foldl (fun acc k => if k % 4 == j then acc + comp x k * comp y k else acc) 0
  let manual := (lane 0 + lane 1) + (lane 2 + lane 3)
  check s!"real inner lane order, n = {n}" <| inner Float32 x y == manual

/-- `2 × 2` matrix-vector product against the entry-wise sums. -/
def matVecCase : IO Unit := do
  let A : Tensor Complex32 (Fin 2 × Fin 2) :=
    Tensor.ofFn fun (i, j) => ⟨smallInt 5 (i.val * 2 + j.val), smallInt 6 (i.val * 2 + j.val)⟩
  let v := mk 2 7
  let w := A *ᵥ v
  let row (i : Fin 2) : Complex32 := A[(i, (0 : Fin 2))] * v[(0 : Fin 2)] + A[(i, (1 : Fin 2))] * v[(1 : Fin 2)]
  check "matrix-vector product" <| entries w == [row 0, row 1]

def run : IO Unit := do
  for n in [0, 1, 2, 3, 37] do
    ringCase n
    realCase n
  matVecCase

#eval run

/-! ## Instances and the real action -/

section Instances

open Tensor

-- the whole stack on `Complex32^[3]`
example (x y : Tensor Complex32 (Fin 3)) (z : Complex32) (a : Float32) : Tensor Complex32 (Fin 3) :=
  (x + y) + z • x + a • y + Axpy.axpy a x y

example (x y : Tensor Complex32 (Fin 3)) : Float32 := inner Float32 x y

example : RCOps Float32 Complex32 := inferInstance

end Instances

end NumLean.Tests.Complex32Tensor
