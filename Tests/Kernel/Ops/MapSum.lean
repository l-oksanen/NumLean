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
# The sum of a tree by lanes with the tree at the loads, on host tensors

`Ops.mapSumByLanes G k params xs xmap` (`NumLean/Kernel/Ops/MapSum.lean`) run by the interpreter against
`sumByLanes G (gatherMap k params xs xmap) (Layout.id _)` (the device's sum of the gathered tree), **bit for bit** on data
that rounds (they are equal by `Ops.Lemmas.mapSumByLanes_eq`; this runs the launches): one and several groups, a tree
with a parameter and a literal, layouts of rank one to three, row-major and column-major. Then the axioms of the
theorem.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.MapSum

open NumLean.KernelLang NumLean.KernelLang.Ops NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- The tree `exp (x - p) * 0.75 + x` with the parameter `p`. -/
def tree : MapExpr Float32 1 1 := .add (.mul (.exp (.sub (.var 0) (.param 0))) (.lit 0.75)) (.var 0)

/-- `mapSumByLanes` against the sum of the gather, bit for bit, through the row-major and the column-major layout of
a shape, for one and several groups. -/
def testShape {q : Rank} (shape : Shape q) (name : String) : IO Unit := do
  let N := shape.numel
  let xs : Float32^[N] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 37 + 11) % 101) / 97.0 - 0.4
  let p : Fin 1 → Float32 := fun _ => 0.3125
  for G in [1, 2, 5] do
    let one (xmap : Layout shape h(N)) (lname : String) : IO Unit := do
      let a := (mapSumByLanes G tree p xs xmap).data.toArray[0]!
      let b := (sumByLanes G (gatherMap tree p xs xmap) (Layout.id h(shape.numel))).data.toArray[0]!
      check (a.toBits == b.toBits) s!"MapSum: {name}, {lname}, G = {G}: {a} (tree at the loads), {b} (gather, sum)"
    one (Layout.rowMajor shape) "row-major"
    one (Layout.colMajor shape) "column-major"

def run : IO Unit := do
  testShape h(7) "h(7)"
  testShape h(600) "h(600)"
  testShape h(3, 5) "h(3, 5)"
  testShape h(5, 3, 4) "h(5, 3, 4)"

#eval run

/--
info: 'NumLean.KernelLang.Ops.Lemmas.mapSumByLanes_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.mapSumByLanes_eq

end NumLean.Tests.KernelLang.MapSum
