/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Complex.TensorRingOps
public meta import NumLean.Kernel.Complex.TensorRingOps
public import Tests.Kernel.Complex.Util
public meta import Tests.Kernel.Complex.Util

/-!
# The complex kernels as `TensorRingOps`

`Cx.tensorRingOps` and `Cx.Lemmas.lawfulTensorRingOps` (`Complex/TensorRingOps.lean`): the axioms of the laws,
the laws at `Complex64` and `Complex32` on packed buffers and at `ℂ`, and the methods of the kernel-backed interface used
through a local instance, against the native one.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Cx.TensorRingOps

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang NumLean.Tests.KernelLang.Cx

/--
info: 'NumLean.KernelLang.Cx.Lemmas.lawfulTensorRingOps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Cx.Lemmas.lawfulTensorRingOps

/-- The kernels are a lawful `TensorRingOps` of `Complex64` on packed buffers: in the float model. -/
example : @LawfulTensorRingOps (Buffer Complex64) Complex64 _ _ _ _ (Cx.tensorRingOps (R := Float64)) :=
  Cx.Lemmas.lawfulTensorRingOps

/-- The kernels are a lawful `TensorRingOps` of `Complex32` on packed buffers. -/
example : @LawfulTensorRingOps (Buffer Complex32) Complex32 _ _ _ _ (Cx.tensorRingOps (R := Float32)) :=
  Cx.Lemmas.lawfulTensorRingOps

/-- The kernels are a lawful `TensorRingOps` of `ℂ` (the exact model). -/
noncomputable example : @LawfulTensorRingOps (Array ℂ) ℂ _ _ _ _ (Cx.tensorRingOps (R := ℝ)) :=
  Cx.Lemmas.lawfulTensorRingOps

/-- The methods of the kernel-backed interface, called as methods, against the native interface of
`Complex64`. -/
def testMethods : IO Unit := do
  let (rows, cols) := (h(3), h(4))
  let an := (rows.prod cols).numel
  let A := t64 an (c64 5)
  let x := t64 cols.numel (c64 11)
  let y := t64 rows.numel (c64 23)
  let alpha : Complex64 := ⟨1.1, 0.7⟩
  let beta : Option Complex64 := some ⟨-0.3, 2.1⟩
  let amap : Layout (rows.prod cols) h(an) := Layout.colMajor _
  let hy := FinHTupleMap.Lemmas.injective_rowMajorMap rows
  let native := TensorRingOps.tensorGemv true alpha beta A amap x (Layout.rowMajor _) y (Layout.rowMajor _) hy
  let kernels :=
    (Cx.tensorRingOps (R := Float64) (Ks := Buffer Complex64)).tensorGemv true alpha beta A amap x
      (Layout.rowMajor _) y (Layout.rowMajor _) hy
  check (same64 native kernels) "Instance: tensorGemv of the kernels differs from the native one"
  let d0 := TensorRingOps.tensorDot x (Layout.rowMajor _) x (Layout.colMajor _)
  let d1 := (Cx.tensorRingOps (R := Float64) (Ks := Buffer Complex64)).tensorDot x (Layout.rowMajor _) x
    (Layout.colMajor _)
  check (sameZ64 d0 d1) "Instance: tensorDot of the kernels differs from the native one"

#eval testMethods

end NumLean.Tests.KernelLang.Cx.TensorRingOps
