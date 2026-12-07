/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Reduce
public import NumLean.Kernel.Lib.Prim
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.IR.Prog
public import NumLean.Kernel.IR.Steps

/-!
# The dot product as a fixed tree: kernels used by the tests

`dotLanes lg`: `sumLanes lg` (`NumLean/Kernel/Lib/Reduce.lean`) with the entries `x[i] * y[i]`, each added by one
fused multiply-add: the lane `p = g L + v` of `G` work-groups of `L = 2 ^ lg` work items adds the products
`p, p + P, …` below `n`, the halving tree adds the lanes of a group, and the group stores its sum at `part[g]`.
`dotLanes8` is `dotLanes 8`. The analyses of `Tests/Kernel/Machine/` take them as examples of a work-group program
with two input buffers. The dot products of the library are the kernels through layouts of
`NumLean/Kernel/Lib/Reduce/Lanes.lean`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Examples

open NumLean.KernelLang NumLean.Tensor

/-- The lane sums of the products `x[i] * y[i]`, each added by one fused multiply-add, and the halving tree of
every group. -/
def dotLanes (lg : Nat) : Kernel :=
  kernel% (n P : int) [x, y] -> [part] shared [buf[2 ^ lg]] items [v < 2 ^ lg] groups [g] =>
    let p := g * ↑(2 ^ lg) + v
    let mut acc : real := 0
    for j in [0 : (n - p + P - 1) / P] do
      acc := fma(x[p + j * P], y[p + j * P], acc)
    buf[v] := acc
    syncgroup
    -- the halving tree: a level adds the upper half of the first `2 s` lane sums onto the lower half. A work item
    -- keeps its sum in `acc`; a step either reads the shared array or stores to it
    for% lvl in [0:lg] do
      if v < ↑(2 ^ (lg - 1 - lvl)) then
        acc := acc + buf[v + ↑(2 ^ (lg - 1 - lvl))]
      syncgroup
      if v < ↑(2 ^ (lg - 1 - lvl)) then
        buf[v] := acc
      syncgroup
    if v < 1 then
      part[g] := acc

derive_steps dotLanes

/-- The lane dot products with `2 ^ 8` lanes per group. -/
def dotLanes8 : Kernel := dotLanes 8

end NumLean.Tests.KernelLang.Examples
