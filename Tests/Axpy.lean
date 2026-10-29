module

public import NumLean
public meta import NumLean.Data.Scalars.Float64.RealModel
public meta import NumLean.Data.Tensor.Algebra.Ops
public meta import NumLean.Data.Tensor.Algebra.Lawful

@[expose] public section

namespace NumLean.Tests.Axpy

set_option backward.do.legacy false

open NumLean

-- scalars
example : Axpy Float Float := inferInstance
example : Axpy Float32 Float32 := inferInstance
example : Axpy Complex64 Complex64 := inferInstance
example : Axpy Complex32 Complex32 := inferInstance
noncomputable example : Axpy ℝ ℝ := inferInstance
example : LawfulAxpy ℝ ℝ := inferInstance

-- `•` at `K K` is `Mul.toSMul`: the derived instances compute `a * x + y`
example (a x y : Float) : Axpy.axpy a x y = a * x + y := rfl
example (a x y : Float32) : Axpy.axpy a x y = a * x + y := rfl
example (a x y : Complex64) : Axpy.axpy a x y = a * x + y := rfl
example (a x y : Complex32) : Axpy.axpy a x y = a * x + y := rfl
example (a x y : ℝ) : Axpy.axpy a x y = a * x + y := rfl
example (a x y : ℂ) : Axpy.axpy a x y = a * x + y := rfl

-- no global default instance
example : Axpy Float (Float × Float) := inferInstance
example : LawfulAxpy ℝ (ℝ × ℝ) := inferInstance

-- tensors
example : Axpy Float (Float^[Fin 3]) := inferInstance
example : Axpy Float (Float^[3, 4]) := inferInstance
example : Axpy ℕ (Float^[Fin 3]) := inferInstance
example : Axpy ℤ (Float^[Fin 3]) := inferInstance

-- the lawful instance for tensors over a generic NumLean ring scalar: entry-wise on the flat data,
-- nothing required of `X`
example {X : Type} {I : Type} {Ks : Type} {K : Type} {nX nI : Nat}
    [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX]
    [IndexType I nI]
    [RingOps K] [Star K] [LawfulRingOps K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] :
    LawfulAxpy K (Tensor X I) := inferInstance

-- ... and over a Mathlib `CommRing` (through the Mathlib→Ops direction)
example {X : Type} {I : Type} {Ks : Type} {K : Type} {nX nI : Nat}
    [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX]
    [IndexType I nI]
    [CommRing K] [Star K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] :
    LawfulAxpy K (Tensor X I) := inferInstance

-- the tensor law at the `ℝ` model
example : LawfulAxpy ℝ (ℝ^[Fin 3]) := inferInstance
example (a : ℝ) (x y : ℝ^[Fin 3]) : Axpy.axpy a x y = a • x + y := LawfulAxpy.axpy_eq a x y
example (a : ℝ) (x y : ℝ^[Fin 3]) : Axpy.axpy a x y = a • x + y := by simp
example (a : ℝ) (x y : ℝ^[Fin 3]) (i : Fin 3) : (Axpy.axpy a x y)[i] = a * x[i] + y[i] := by simp

-- opt-in unfused implementation
example {R X : Type} [SMul R X] [Add X] : @LawfulAxpy R X _ _ (Axpy.ofSMulAdd R X) :=
  Axpy.lawfulAxpy_ofSMulAdd R X

def flat4 (x : Float^[4]) : Array Float :=
  #[x[0], x[1], x[2], x[3]]

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do
    throw <| IO.userError s!"Axpy eval failed: {name}"

def run : IO Unit := do
  let x : Float^[4] := ⊞[1.0, 2, 3, 4]
  let y : Float^[4] := ⊞[10.0, 20, 30, 40]
  check "axpy" <| flat4 (Axpy.axpy 2.0 x y) == #[12.0, 24.0, 36.0, 48.0]
  check "axpy = smul + add" <| flat4 (Axpy.axpy 2.0 x y) == flat4 (2.0 • x + y)

end NumLean.Tests.Axpy
