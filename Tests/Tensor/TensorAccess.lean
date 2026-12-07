/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-! `Tensor.ofArray` and `Tensor.toArray` (`NumLean/Tensor/Basic.lean`): a tensor of scalars
from a flat array of the right size (entries in the order of `IndexType.toFin`, row-major for
products) and back. At `Float64` they are bit-equal to the `Tensor.ofFn` references and
`toArray` returns the array bit for bit. -/

@[expose] public section

namespace NumLean.Tests.TensorAccess

open NumLean

def bits (a : Array Float64) : Array UInt64 := a.map Float.toBits

def a4 : Array Float64 := #[0.1, -2.5, 0.0, -0.0]
def a6 : Array Float64 := #[1.5, -0.3, 7.0, -1e10, 0.0 / 0.0, -0.0]

def t4 : Float64^[4] := Tensor.ofArray a4 rfl
def t6 : Float64^[2, 3] := Tensor.ofArray a6 rfl

#guard bits t4.toVector.toArray ==
  bits (Tensor.ofFn fun i : Fin 4 => a4[(IndexType.toFin i : ℕ)]! : Float64^[4]).toVector.toArray
#guard bits t6.toVector.toArray ==
  bits (Tensor.ofFn fun i : Fin 2 × Fin 3 => a6[(IndexType.toFin i : ℕ)]! :
    Float64^[2, 3]).toVector.toArray
-- Row-major: entry `(1, 0)` is the fourth element.
#guard t6[((1 : Fin 2), (0 : Fin 3))].toBits == (-1e10 : Float64).toBits

#guard bits t4.toArray == bits a4
#guard bits t6.toArray == bits a6
#guard bits (Tensor.ofFn (fun ij : Fin 2 × Fin 3 => (ij.1.val * 3 + ij.2.val : Nat).toFloat) :
  Float64^[2, 3]).toArray == bits #[0.0, 1.0, 2.0, 3.0, 4.0, 5.0]

example (a : Array Float64) (h : a.size = 4) (i : Fin 4) :
    (Tensor.ofArray a h : Float64^[4])[i] = a[i.val] := by simp [IndexType.toFin]

example (a : Array ℝ) (h : a.size = 3) (i : Fin 3) :
    (Tensor.ofArray a h : ℝ^[3])[i] = a[i.val] := by simp [IndexType.toFin]

example (x : Float64^[4]) : x.toArray.size = 4 := by simp
example (x : Float64^[4]) : Tensor.ofArray x.toArray (Tensor.Lemmas.size_toArray x) = x := by simp
example (a : Array Float64) (h : a.size = 4) :
    (Tensor.ofArray a h : Float64^[4]).toArray = a := by simp

def h1 : Float64^[1] := ⊞[-0.0]
def h4 : Float64^[4] := ⊞[0.1, -2.5, 0.0, 7.5]

#guard h1.head.toBits == h1[0].toBits
#guard h1.last.toBits == h1[0].toBits
#guard h4.head.toBits == h4[0].toBits
#guard h4.last.toBits == h4[3].toBits

example (x : Float64^[4]) : x.head = x[0] := by simp
example (x : Float64^[4]) : x.last = x[3] := by simp

-- `asView` where the coercion does not fire (the NumLeanOpenCL shape).
def mvA : Float64^[2, 2] := ⊞[[1.0, 2.0], [3.0, 4.0]]
def mvX : Float64^[2] := ⊞[0.5, -1.5]
def mvB : Float64^[3, 2] := ⊞[[0.0, 0.0], [0.0, 0.0], [9.0, 9.0]]

#guard (Tensor.InjectiveView.set (mvB[2, :]&) (Tensor.matVecMul mvA mvX).asView).data.toArray.map Float.toBits ==
  (Tensor.InjectiveView.set (mvB[2, :]&) (Tensor.matVecMul mvA mvX).asView).data.toArray.map Float.toBits

end NumLean.Tests.TensorAccess
