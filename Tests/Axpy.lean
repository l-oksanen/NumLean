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
example : LawfulAxpy Float Float := inferInstance
example : Axpy Float32 Float32 := inferInstance
example : Axpy Complex64 Complex64 := inferInstance
example : Axpy Complex32 Complex32 := inferInstance
noncomputable example : Axpy ℝ ℝ := inferInstance
example : LawfulAxpy ℝ ℝ := inferInstance

-- no global default instance
example : Axpy Float (Float × Float) := inferInstance
example : LawfulAxpy Float (Float × Float) := inferInstance

-- tensors
example : Axpy Float (Float^[Fin 3]) := inferInstance
example : Axpy Float (Float^[3, 4]) := inferInstance
example : Axpy ℕ (Float^[Fin 3]) := inferInstance
example : Axpy ℤ (Float^[Fin 3]) := inferInstance

-- the lawful instance for tensors over a generic ring (no `ℝ` tensor model in this branch)
example {X : Type} {I : Type} {Ks : Nat → Type} {K : Type} {nX nI : Nat}
    [HasDefaultFlatRepr X Ks] [VectorType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
    [CommRing K] [AddMonoid X] [SMul K X] [HasFlatRepr.LawfulAdd X Ks]
    [HasFlatRepr.LawfulSMul K X Ks] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] :
    LawfulAxpy K (Tensor X I) := inferInstance

-- opt-in unfused implementation
example : @LawfulAxpy Float Float _ _ (Axpy.ofSMulAdd Float Float) :=
  Axpy.lawfulAxpy_ofSMulAdd Float Float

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
