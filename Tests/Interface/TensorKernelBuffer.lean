/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Util
public meta import Tests.Util

/-! `TensorKernelOps (Buffer K) K` (`NumLean/Interface/Host/Internal/BufferTensorKernel.lean`) at `Buffer Float` and
`Buffer Float32`, called through the class (`TensorKernelOps.tensorMap`/`tensorZip`):

* a layout that is the whole storage in order (`Layout.id`, the row-major layout of a matrix: the
  fast path, `Buffer.mapInPlace`/`zipWithInPlace`) gives bits equal to `Tensor.ofFn fun i => f xs[i]`
  (`f xs[i] ys[i]` for zip);
* a shared input is unchanged by the call (it is used again afterwards);
* a contiguous sub-range with nonzero offset, a prefix, a strided layout and a zip with a source
  that is a sub-range of a longer storage take the fallback and match the `Vector` specification;
* `TensorKernelOps (Buffer Float) Float` resolves to the `Buffer` instance. -/

@[expose] public section

namespace NumLean.Tests.TensorKernelBuffer

set_option backward.do.legacy false

open NumLean Tensor
open NumLean.Tests.Util

def mkFloat32 (n seed : Nat) : Tensor Float32 (Fin n) :=
  Tensor.ofFn fun i => (rand seed i.val).toFloat32

/-! ### Kernels -/

def f1 (v : Float) : Float := 2 * ROps.sin v + ROps.exp v
def k1 : MapExpr Float 1 0 := .add (.mul (.lit 2) (.sin (.var 0))) (.exp (.var 0))
theorem hk1 : IsMap₁ k1 ![] f1 := by unfold f1 k1; compile_map

def f2 (a b : Float) : Float := ROps.max a (3 * b) + ROps.sin a
def k2 : MapExpr Float 2 0 := .add (.max (.var 0) (.mul (.lit 3) (.var 1))) (.sin (.var 0))
theorem hk2 : IsMap₂ k2 ![] f2 := by unfold f2 k2; compile_map

def g1 (v : Float32) : Float32 := 2 * ROps.sin v + ROps.exp v
def l1 : MapExpr Float32 1 0 := .add (.mul (.lit 2) (.sin (.var 0))) (.exp (.var 0))
theorem hl1 : IsMap₁ l1 ![] g1 := by unfold g1 l1; compile_map

def g2 (a b : Float32) : Float32 := ROps.max a (3 * b) + ROps.sin a
def l2 : MapExpr Float32 2 0 := .add (.max (.var 0) (.mul (.lit 3) (.var 1))) (.sin (.var 0))
theorem hl2 : IsMap₂ l2 ![] g2 := by unfold g2 l2; compile_map

/-! ### Checks -/

section Generic

-- The `Buffer` fast path is a definition (a scalar declares its instance with it): here it is the instance.
attribute [local instance] instTensorKernelOpsBuffer

variable {K : Type} {nb : Nat} [ByteRepr K nb] [NeZero nb] [ROps K]
  [HasDefaultFlatRepr K (Buffer K)]

def bitsOf (bits : K → UInt64) {n : Nat} (x : Tensor K (Fin n)) : Array UInt64 :=
  x.toVector.toArray.map bits

def bitsOfVec (bits : K → UInt64) {n : Nat} (x : _root_.Vector K n) : Array UInt64 :=
  x.toArray.map bits

/-- The whole-storage layouts: the result is `ofFn fun i => f x[i]`, and the input is unchanged
(it is used again). -/
def mapWhole (bits : K → UInt64) (mk : (n seed : Nat) → Tensor K (Fin n))
    {nparam : Nat} (f : K → K) (k : MapExpr K 1 nparam) (params : Fin nparam → K)
    (hk : IsMap₁ k params f) : Bool :=
  let x := mk 8 1
  let out := TensorKernelOps.tensorMap (Ks := Buffer K) f k params hk x (Layout.id h(8))
    (FinHTupleMap.Lemmas.injective_id _)
  let ref : Tensor K (Fin 8) := Tensor.ofFn fun i => f x[i]
  let x3 := mk 12 3
  let out3 := TensorKernelOps.tensorMap (Ks := Buffer K) f k params hk x3
    (Layout.rowMajor h(3, 4)) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
  let ref3 : Tensor K (Fin 12) := Tensor.ofFn fun i => f x3[i]
  bitsOf bits out == bitsOf bits ref && bitsOf bits x == bitsOf bits (mk 8 1)
    && bitsOf bits out3 == bitsOf bits ref3 && bitsOf bits x3 == bitsOf bits (mk 12 3)

/-- Layouts that are not the whole storage: the `Vector` specification. -/
def mapPartial (bits : K → UInt64) (mk : (n seed : Nat) → Tensor K (Fin n))
    {nparam : Nat} (f : K → K) (k : MapExpr K 1 nparam) (params : Fin nparam → K)
    (hk : IsMap₁ k params f) : Bool :=
  let x := mk 10 1
  let a := TensorKernelOps.tensorMap (Ks := Buffer K) f k params hk x
    (Layout.contiguous1D (len := 5) 2 (by omega)) (FinHTupleMap.Lemmas.injective_contiguous1D _ _)
  let b := TensorKernelOps.tensorMap (Ks := Buffer K) f k params hk x
    (Layout.contiguous1D (len := 6) 0 (by omega)) (FinHTupleMap.Lemmas.injective_contiguous1D _ _)
  let c := TensorKernelOps.tensorMap (Ks := Buffer K) f k params hk x (s1 4 10 1 2)
    (injective_s1 _)
  bitsOf bits a == bitsOfVec bits (Vector.tensorMap f x.toVector
      (Layout.contiguous1D (len := 5) 2 (by omega)) (FinHTupleMap.Lemmas.injective_contiguous1D _ _))
    && bitsOf bits b == bitsOfVec bits (Vector.tensorMap f x.toVector
      (Layout.contiguous1D (len := 6) 0 (by omega)) (FinHTupleMap.Lemmas.injective_contiguous1D _ _))
    && bitsOf bits c == bitsOfVec bits (Vector.tensorMap f x.toVector (s1 4 10 1 2)
      (injective_s1 _))
    && bitsOf bits x == bitsOf bits (mk 10 1)

def zipWhole (bits : K → UInt64) (mk : (n seed : Nat) → Tensor K (Fin n))
    {nparam : Nat} (f : K → K → K) (k : MapExpr K 2 nparam) (params : Fin nparam → K)
    (hk : IsMap₂ k params f) : Bool :=
  let x := mk 8 1
  let y := mk 8 2
  let out := TensorKernelOps.tensorZip (Ks := Buffer K) f k params hk x (Layout.id h(8))
    (FinHTupleMap.Lemmas.injective_id _) y (Layout.id h(8))
  let ref : Tensor K (Fin 8) := Tensor.ofFn fun i => f x[i] y[i]
  let x3 := mk 12 3
  let y3 := mk 12 4
  let out3 := TensorKernelOps.tensorZip (Ks := Buffer K) f k params hk x3
    (Layout.rowMajor h(3, 4)) (FinHTupleMap.Lemmas.injective_rowMajorMap _) y3 (Layout.rowMajor h(3, 4))
  let ref3 : Tensor K (Fin 12) := Tensor.ofFn fun i => f x3[i] y3[i]
  bitsOf bits out == bitsOf bits ref && bitsOf bits x == bitsOf bits (mk 8 1)
    && bitsOf bits y == bitsOf bits (mk 8 2)
    && bitsOf bits out3 == bitsOf bits ref3 && bitsOf bits x3 == bitsOf bits (mk 12 3)
    && bitsOf bits y3 == bitsOf bits (mk 12 4)

def zipPartial (bits : K → UInt64) (mk : (n seed : Nat) → Tensor K (Fin n))
    {nparam : Nat} (f : K → K → K) (k : MapExpr K 2 nparam) (params : Fin nparam → K)
    (hk : IsMap₂ k params f) : Bool :=
  let x := mk 8 1
  let y := mk 12 2
  -- destination: the whole storage; source: a sub-range of a longer storage
  let a := TensorKernelOps.tensorZip (Ks := Buffer K) f k params hk x (Layout.id h(8))
    (FinHTupleMap.Lemmas.injective_id _) y (Layout.contiguous1D (len := 8) 3 (by omega))
  -- destination: a prefix of the storage with nonzero offset
  let b := TensorKernelOps.tensorZip (Ks := Buffer K) f k params hk x
    (Layout.contiguous1D (len := 5) 2 (by omega)) (FinHTupleMap.Lemmas.injective_contiguous1D _ _)
    y (Layout.contiguous1D (len := 5) 0 (by omega))
  -- strided destination and source
  let c := TensorKernelOps.tensorZip (Ks := Buffer K) f k params hk x (s1 3 8 1 2)
    (injective_s1 _) y (s1 3 12 0 3)
  bitsOf bits a == bitsOfVec bits (Vector.tensorZip f x.toVector (Layout.id h(8))
      (FinHTupleMap.Lemmas.injective_id _) y.toVector (Layout.contiguous1D (len := 8) 3 (by omega)))
    && bitsOf bits b == bitsOfVec bits (Vector.tensorZip f x.toVector
      (Layout.contiguous1D (len := 5) 2 (by omega)) (FinHTupleMap.Lemmas.injective_contiguous1D _ _)
      y.toVector (Layout.contiguous1D (len := 5) 0 (by omega)))
    && bitsOf bits c == bitsOfVec bits (Vector.tensorZip f x.toVector (s1 3 8 1 2)
      (injective_s1 _) y.toVector (s1 3 12 0 3))
    && bitsOf bits x == bitsOf bits (mk 8 1) && bitsOf bits y == bitsOf bits (mk 12 2)

end Generic

#guard mapWhole Float.toBits mkFloat f1 k1 ![] hk1
#guard mapPartial Float.toBits mkFloat f1 k1 ![] hk1
#guard zipWhole Float.toBits mkFloat f2 k2 ![] hk2
#guard zipPartial Float.toBits mkFloat f2 k2 ![] hk2

#guard mapWhole (Float32.toBits ·|>.toUInt64) mkFloat32 g1 l1 ![] hl1
#guard mapPartial (Float32.toBits ·|>.toUInt64) mkFloat32 g1 l1 ![] hl1
#guard zipWhole (Float32.toBits ·|>.toUInt64) mkFloat32 g2 l2 ![] hl2
#guard zipPartial (Float32.toBits ·|>.toUInt64) mkFloat32 g2 l2 ![] hl2

/-- info: KernelLang.Host.instTensorKernelOpsF64 -/
#guard_msgs in
#synth TensorKernelOps (Buffer Float) Float

/-- info: KernelLang.Host.instTensorKernelOpsF32 -/
#guard_msgs in
#synth TensorKernelOps (Buffer Float32) Float32

/-- info: KernelLang.Host.instLawfulTensorKernelOpsF64 -/
#guard_msgs in
#synth LawfulTensorKernelOps (Buffer Float) Float

end NumLean.Tests.TensorKernelBuffer
