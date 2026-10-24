module

public import NumLean
public meta import NumLean

@[expose] public section

/-!
`Complex32` tensors on `Buffer Complex32` (interleaved `re, im` floats, 8 bytes per element):

* the ring operations `+`, `-`, `-x`, `z • x`, `dot`, `*ᵥ` (generic `TensorRingOps` instance, `USize`
  loops) against the entry-wise `Complex32` operations;
* the real action of `Float32` (`SMul`, `Axpy`, `Inner`, `Complex32/RealAction.lean`) against the
  route through the complex scalar `algebraMap a : Complex32`.

Everything is compared exactly (`==` per component) on small-integer data, for which every
operation is exact in `Float32`.  The checks run when this module is elaborated, so a failure fails
`lake build Tests`.
-/

namespace NumLean.Tests.Complex32Tensor

open NumLean

def check (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"Complex32 tensor check failed: {name}")

/-- Small-integer values, for which every operation below is exact. -/
def smallInt (seed i : Nat) : Float32 :=
  ((seed * 7 + i * 13) % 11).toFloat32 - 5.0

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
    let c : Complex32 := NormedAlgebraOps.algebraMap a
    check s!"real smul, n = {n}" <| tensorEq (a • x) (c • x)
    check s!"real axpy, n = {n}" <| tensorEq (Axpy.axpy a x y) (Axpy.axpy c x y)
    check s!"real action keeps shared inputs, n = {n}" <|
      tensorEq x (mk n 1) && tensorEq y (mk n 2) && tensorEq (a • x) (c • x)
  let x := mk n 3
  let y := mk n 4
  let real : Float32 := inner Float32 x y
  let viaComplex : Float32 := RCOps.re (R := Float32) (inner Complex32 x y)
  check s!"real inner, n = {n}" <| real == viaComplex

/-- `2 × 2` matrix-vector product against the entry-wise sums. -/
def matVecCase : IO Unit := do
  let A : Tensor Complex32 (Fin 2 × Fin 2) :=
    Tensor.ofFn fun (i, j) => ⟨smallInt 5 (i.val * 2 + j.val), smallInt 6 (i.val * 2 + j.val)⟩
  let v := mk 2 7
  let w := A *ᵥ v
  let row (i : Fin 2) : Complex32 := A[(i, (0 : Fin 2))] * v[(0 : Fin 2)] + A[(i, (1 : Fin 2))] * v[(1 : Fin 2)]
  check "matrix-vector product" <| entries w == [row 0, row 1]

def run : IO Unit := do
  for n in [0, 1, 3, 37] do
    ringCase n
    realCase n
  matVecCase

#eval run

/-! ## Instances and the real action (moved from the library files) -/

section Instances

open Tensor

-- the whole stack on `Complex32^[3]`
example (x y : Tensor Complex32 (Fin 3)) (z : Complex32) (a : Float32) : Tensor Complex32 (Fin 3) :=
  (x + y) + z • x + a • y + Axpy.axpy a x y

example (x y : Tensor Complex32 (Fin 3)) : Float32 := inner Float32 x y

example : RCOps Float32 Complex32 := inferInstance

end Instances

end NumLean.Tests.Complex32Tensor
