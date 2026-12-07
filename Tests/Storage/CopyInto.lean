/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public meta import NumLean.Scalar.Internal.FastLiterals
public meta import NumLean.Scalar.Float64
public meta import NumLean.Scalar.Float32
public meta import NumLean.Scalar.Complex64
public meta import NumLean.Scalar.Complex32

@[expose] public section

/-!
Tests for `CopyInto` (`NumLean/Storage/CopyInto.lean`, `NumLean/Tensor/Instances/CopyInto.lean`).

The tensor instance copies through `TensorType.copySlice` on the identity layout. Checks: the
result equals `x` entrywise whatever `dst` holds (NaN included), and a shared `dst` is unchanged
after the call (copy-on-write, as in `Tests/Interface/CopySliceContiguous.lean`).
-/

namespace NumLean.Tests.CopyIntoTests

#guard CopyInto.copyInto (1.5 : Float) (0.0 / 0.0) == 1.5
#guard (CopyInto.copyInto (0.5 : Complex64) ⟨0.0 / 0.0, 7.0⟩).re == 0.5
#guard (CopyInto.copyInto (0.5 : Complex64) ⟨0.0 / 0.0, 7.0⟩).im == 0
#guard CopyInto.copyInto ((1.5 : Float), (2.5 : Float32)) (0.0 / 0.0, 0.0 / 0.0) == (1.5, 2.5)

open Tensor

/-- The result of `copyInto x dst` equals `x` and the shared `dst` (read after the call, compared
with the elements taken before) is unchanged. `obs` observes a tensor by the bits of its floats,
so that NaN entries of `dst` compare equal to themselves. -/
def copyIntoOk {X I : Type} {Ks K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] [TensorType Ks] [HasFlatRepr X Ks nX] [IndexType I nI]
    {α : Type} [BEq α] (obs : Tensor X I → α) (x dst : Tensor X I) : Bool :=
  let before := obs dst
  let out := CopyInto.copyInto x dst
  obs out == obs x && obs dst == before

def nan : Float := 0.0 / 0.0
def nan32 : Float32 := 0.0 / 0.0

def x4 : Float^[4] := Tensor.ofVector (I := Fin 4) #v[1.0, 2.0, 3.0, 4.0]
def dst4 : Float^[4] := Tensor.ofVector (I := Fin 4) #v[nan, 7.0, nan, -1.0]
#guard copyIntoOk (·.toVector.toArray.map Float.toBits) x4 dst4
#guard (CopyInto.copyInto x4 dst4).toVector.toArray == #[1.0, 2.0, 3.0, 4.0]

def xc : Complex64^[3] :=
  Tensor.ofVector (I := Fin 3) #v[⟨1.0, 2.0⟩, ⟨3.0, 4.0⟩, ⟨5.0, 6.0⟩]
def dstc : Complex64^[3] :=
  Tensor.ofVector (I := Fin 3) #v[⟨nan, 1.0⟩, ⟨2.0, nan⟩, ⟨nan, nan⟩]
#guard copyIntoOk (·.toVector.toArray.map fun z => (z.re.toBits, z.im.toBits)) xc dstc
#guard (CopyInto.copyInto xc dstc).toVector.toArray.map (·.re) == #[1.0, 3.0, 5.0]
#guard (CopyInto.copyInto xc dstc).toVector.toArray.map (·.im) == #[2.0, 4.0, 6.0]

def x23 : Float32^[2, 3] :=
  Tensor.ofVector (I := Fin 2 × Fin 3) #v[1.0, 2.0, 3.0, 4.0, 5.0, 6.0]
def dst23 : Float32^[2, 3] :=
  Tensor.ofVector (I := Fin 2 × Fin 3) #v[nan32, 0.5, nan32, nan32, 9.0, nan32]
#guard copyIntoOk (·.toVector.toArray.map Float32.toBits) x23 dst23
#guard (CopyInto.copyInto x23 dst23).toVector.toArray == #[1.0, 2.0, 3.0, 4.0, 5.0, 6.0]

def xn : Tensor (Float^[2]) (Fin 3) :=
  Tensor.ofFn fun i => Tensor.ofVector (I := Fin 2) #v[i.val.toFloat, i.val.toFloat + 0.5]
def dstn : Tensor (Float^[2]) (Fin 3) :=
  Tensor.ofFn fun _ => Tensor.ofVector (I := Fin 2) #v[nan, 8.0]
#guard (CopyInto.copyInto xn dstn)[(2 : Fin 3)].toVector.toArray == #[2.0, 2.5]
#guard (CopyInto.copyInto xn dstn)[(0 : Fin 3)].toVector.toArray == #[0.0, 0.5]
#guard copyIntoOk (·.toVector.toArray.map (·.toVector.toArray.map Float.toBits)) xn dstn

-- products: the tensor and the scalar component, with a NaN `dst`
#guard
  let r := CopyInto.copyInto (x4, (2.5 : Float)) (dst4, nan)
  r.1.toVector.toArray == #[1.0, 2.0, 3.0, 4.0] && r.2 == 2.5

noncomputable example : CopyInto (ℝ^[3]) := inferInstance
noncomputable example : CopyInto ℝ := inferInstance
noncomputable example {R Rs : Type} [RealModelOps R Rs] : CopyInto R := inferInstance

end NumLean.Tests.CopyIntoTests
