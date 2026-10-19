module

public import NumLean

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

#eval run

end NumLean.Tests.RealOnComplexEval
