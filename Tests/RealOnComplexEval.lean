module

public import NumLean
public meta import NumLean

@[expose] public section

/-!
Finite-data checks (rule 9: no lemmas about float arithmetic) that the real-on-complex scalar
operations agree with the route through the complex scalar (`algebraMap r : Complex64`).
-/

namespace NumLean.Tests.RealOnComplexEval

open NumLean

def c64s : List Complex64 := [⟨1, 2⟩, ⟨-3, 0.5⟩, ⟨0, 0⟩, ⟨4, -8⟩]
def f64s : List Float := [0, 1, -2, 0.25, 3]

def c32s : List Complex32 := [⟨1, 2⟩, ⟨-3, 0.5⟩, ⟨0, 0⟩, ⟨4, -8⟩]
def f32s : List Float32 := [0, 1, -2, 0.25, 3]

def check (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"real-on-complex check failed: {name}")

def run : IO Unit := do
  check "c64 axpy" <|
    f64s.all fun a => c64s.all fun x => c64s.all fun y =>
      Axpy.axpy a x y == Axpy.axpy (NormedAlgebraOps.algebraMap a : Complex64) x y
  check "c64 smul" <|
    f64s.all fun r => c64s.all fun z =>
      r • z == (NormedAlgebraOps.algebraMap r : Complex64) * z
  check "c64 inner" <|
    c64s.all fun a => c64s.all fun b =>
      inner Float a b == RCOps.re (R := Float) (star a * b)
  check "c32 axpy" <|
    f32s.all fun a => c32s.all fun x => c32s.all fun y =>
      Axpy.axpy a x y == Axpy.axpy (NormedAlgebraOps.algebraMap a : Complex32) x y
  check "c32 smul" <|
    f32s.all fun r => c32s.all fun z =>
      r • z == (NormedAlgebraOps.algebraMap r : Complex32) * z
  check "c32 inner" <|
    c32s.all fun a => c32s.all fun b =>
      inner Float32 a b == RCOps.re (R := Float32) (star a * b)

/-! ### Tensors over `Complex64`

`Tensor Complex64 (Fin n)` with the real action (`Tensor.instSMulFloatComplex64`, …) against the
route through `algebraMap r : Complex64` (`Tensor.instSMul`, `Tensor.instAxpy`,
`Tensor.instInnerTensor`).  Scal and axpy agree exactly per component; the inner product agrees
exactly on small-integer data and within a relative tolerance on pseudo-random data. -/

local instance : Inhabited Complex64 := ⟨0⟩

/-- Deterministic pseudo-random values in `[-1, 1)`. -/
def rand (seed i : Nat) : Float :=
  let h := (seed * 2654435761 + i * 40503 + 12345) * 2246822519 % 1000003
  h.toFloat / 500001.5 - 1.0

/-- Small-integer values, for which every operation below is exact. -/
def smallInt (seed i : Nat) : Float :=
  ((seed * 7 + i * 13) % 11).toFloat - 5.0

def mkRandom (n seed : Nat) : Tensor Complex64 (Fin n) :=
  Tensor.ofFn fun i => ⟨rand seed (2 * i.val), rand seed (2 * i.val + 1)⟩

def mkSmall (n seed : Nat) : Tensor Complex64 (Fin n) :=
  Tensor.ofFn fun i => ⟨smallInt seed (2 * i.val), smallInt seed (2 * i.val + 1)⟩

def tensorEq {n : Nat} (x y : Tensor Complex64 (Fin n)) : Bool :=
  (List.finRange n).all fun i => x[i].re == y[i].re && x[i].im == y[i].im

def relClose (a b : Float) : Bool :=
  (a - b).abs ≤ 4.0 * 2.220446049250313e-16 * 64.0 * max b.abs 1.0

def tensorCase (n : Nat) (mk : (n seed : Nat) → Tensor Complex64 (Fin n)) (exact : Bool) :
    IO Unit := do
  for r in f64s do
    let x := mk n 1
    let y := mk n 2
    let c : Complex64 := NormedAlgebraOps.algebraMap r
    check s!"tensor smul tower, n = {n}" <| tensorEq (r • x) (c • x)
    check s!"tensor axpy tower, n = {n}" <| tensorEq (Axpy.axpy r x y) (Axpy.axpy c x y)
    -- `x` is shared: it is used again below
    check s!"tensor smul keeps a shared input, n = {n}" <| tensorEq x (mk n 1)
    check s!"tensor axpy keeps a shared input, n = {n}" <|
      tensorEq x (mk n 1) && tensorEq y (mk n 2) && tensorEq (Axpy.axpy r x y) (Axpy.axpy c x y)
  let x := mk n 3
  let y := mk n 4
  let real : Float := inner Float x y
  let viaComplex : Float := RCOps.re (R := Float) (inner Complex64 x y)
  check s!"tensor inner, n = {n}" <| if exact then real == viaComplex else relClose real viaComplex

def runTensors : IO Unit := do
  for n in [0, 1, 3, 37] do
    tensorCase n mkSmall true
    tensorCase n mkRandom false

#eval run
#eval runTensors

end NumLean.Tests.RealOnComplexEval
