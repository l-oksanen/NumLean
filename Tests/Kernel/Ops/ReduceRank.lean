/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util

/-!
# The sum through NumLean's layouts of any rank: on host tensors, and the axioms

The definitions and the theorems are in `NumLean/Kernel/Ops/Reduce.lean` and `ReduceLemmas.lean`. This file tests the
axioms of the equality with NumLean's `tensorSum`, and `sumByLanes` on host tensors (the interpreter) against NumLean's
`tensorSum` on small integers (every sum is exact), bit for bit. The same on device tensors is tested in NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.ReduceRank

open NumLean.KernelLang NumLean.KernelLang.Ops NumLean.KernelLang.Ops.Lemmas NumLean NumLean.Tensor
  NumLean.Tests.KernelLang

/--
info: 'NumLean.KernelLang.Ops.Lemmas.sumByLanes_eq_tensorSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.sumByLanes_eq_tensorSum

/-! ### On host tensors -/

/-- `sumByLanes` over a shape, through the row-major and the column-major layout, with small integers (every sum is
exact): the semantics against NumLean's `tensorSum`, bit for bit. -/
def testShape {q : Rank} (shape : Shape q) (name : String) : IO Unit := do
  let N := shape.numel
  let row : Layout shape h(N) := Layout.rowMajor shape
  let col : Layout shape h(N) := Layout.colMajor shape
  let xe : Float32^[N] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 7 + 3) % 13) - 6
  for G in [1, 3] do
    let one (xmap : Layout shape h(N)) (lname : String) : IO Unit := do
      let hostE : Float32 := (sumByLanes G xe xmap).data.toArray[0]!
      let nl : Float32 := TensorRingOps.tensorSum xe xmap
      check (hostE.toBits == nl.toBits)
        s!"ReduceRank: {name}, {lname}, G = {G}: {hostE} (semantics), {nl} (NumLean's tensorSum)"
    one row "row-major"
    one col "column-major"

def run : IO Unit := do
  testShape h(7) "h(7)"
  testShape h(300) "h(300)"
  testShape h(3, 5) "h(3, 5)"
  testShape h(5, 3, 4) "h(5, 3, 4)"
  testShape h(2, 3, 2, 2) "h(2, 3, 2, 2)"
  testShape h(2, 1, 3, 1, 4) "h(2, 1, 3, 1, 4)"
  testShape h(1, 1) "h(1, 1)"

#eval run

end NumLean.Tests.KernelLang.ReduceRank
