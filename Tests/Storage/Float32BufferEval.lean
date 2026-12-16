/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.Float32
public import NumLean.Scalar.Float32.Storage
public import NumLean.Kernel.Host.Model
public meta import NumLean.Scalar.Float32
public meta import NumLean.Scalar.Float32.Storage
public meta import NumLean.Kernel.Host.Model
public import NumLean.Tensor.Algebra.OpsLemmas
public meta import NumLean.Tensor.Algebra.OpsLemmas
public import NumLean.Kernel.Host.Auto
public meta import NumLean.Kernel.Host.Auto

/-! `#eval` on packed `Float32` storage: `Buffer Float32` and `Float32^[n]`. The sum of two tensors needs the
tensor algebra of `Float32`, whose one instance is in `NumLean/Kernel/Host/Auto.lean`. -/

@[expose] public section

open NumLean

/-- info: #[1.000000, 2.000000, 3.000000] -/
#guard_msgs in
#eval (Buffer.ofArray #[(1 : Float32), 2, 3]).toArray

/-- info: #[0.000000, 0.500000, 1.000000] -/
#guard_msgs in
#eval (Tensor.ofFn (I := Fin 3) fun i => (i.val.toFloat32 : Float32) / 2).toVector.toArray

/-- info: #[11.000000, 22.000000, 33.000000] -/
#guard_msgs in
#eval
  let x : Tensor Float32 (Fin 3) := Tensor.ofFn fun i => (i.val + 1).toFloat32
  let y : Tensor Float32 (Fin 3) := Tensor.ofFn fun i => 10 * (i.val + 1).toFloat32
  (x + y).toVector.toArray
