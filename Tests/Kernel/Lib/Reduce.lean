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
# The sum as a work-group program, on host tensors

The two launches of a sum (`sumPartials G`, then `sumPartials 1` on the partial sums, `Lib/Reduce/Run.lean`,
through `Kernel.run` with the proof of independence of `Lib/ReduceLemmas.lean`) on host tensors (the interpreter)
against the value the theorems state: the halving tree (`Reduce.tree`) over the lane sums (`Reduce.laneSum`),
evaluated in plain Lean, bit for bit. For a length that is no multiple of the number of lanes, and for a length
below it. The same on device tensors, at larger sizes, is tested in NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Reduce

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- The value the theorems state for the two launches of a sum: the tree over the partial sums of the groups,
each the tree over its lane sums. -/
def sumSpec (G : Nat) (xs : Array Float32) : Float32 :=
  let n := xs.size
  let xv : BufView Float32 .real := { size := n, get := fun j => xs.getD j 0 }
  let part : Array Float32 := Array.ofFn fun (g : Fin G) =>
    Reduce.tree 8 (fun v => Reduce.laneSum xv (n : Int) ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0
  let pv : BufView Float32 .real := { size := G, get := fun j => part.getD j 0 }
  Reduce.tree 8 (fun v => Reduce.laneSum pv (G : Int) ((2 ^ 8 : Nat) : Int) (v : Int)) 8 0

def one (n G : Nat) : IO Unit := do
  let xh : Float32^[n] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 31 + 7) % 1013) * 0.001 - 0.4
  let zh : Float32^[G] := Tensor.ofFn fun _ => 0
  let z1h : Float32^[1] := Tensor.ofFn fun _ => 0
  let sH := (sumPartials 1 (sumPartials G xh zh) z1h : Float32^[1]).data.toArray[0]!
  let sS := sumSpec G xh.data.toArray
  check (sH.toBits == sS.toBits) s!"Reduce: sum n={n} G={G}: the launch gives {sH}, the tree of the lane sums {sS}"
  -- the plain sum: the tree differs from it by rounding only
  let plainS := xh.data.toArray.foldl (· + ·) 0
  check ((sH - plainS).abs ≤ 1e-3 * (1 + plainS.abs)) s!"Reduce: sum n={n} G={G}: {sH} is far from the plain sum {plainS}"

#eval one 700 2
#eval one 100 1

end NumLean.Tests.KernelLang.Reduce
