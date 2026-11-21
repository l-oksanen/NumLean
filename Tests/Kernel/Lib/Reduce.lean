module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util

/-!
# The sum and the dot product as work-group programs, on host tensors

`sumT` and `dotT` (`Lib/ReduceRun.lean`: two launches each, through `Kernel.run` with the proofs of independence
of `Lib/ReduceLemmas.lean`) on host tensors (the interpreter) against the value the theorems state: the halving
tree (`Reduce.tree`) over the lane sums (`Reduce.laneSum`, `Reduce.laneDot`), evaluated in plain Lean, bit for
bit. For a length that is no multiple of the number of lanes, and for a length below it. The device half of the
source test (the same on device tensors, at larger sizes) is in NumLeanOpenCL's tests.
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

def dotSpec (G : Nat) (xs ys : Array Float32) : Float32 :=
  let n := xs.size
  let xv : BufView Float32 .real := { size := n, get := fun j => xs.getD j 0 }
  let yv : BufView Float32 .real := { size := n, get := fun j => ys.getD j 0 }
  let part : Array Float32 := Array.ofFn fun (g : Fin G) =>
    Reduce.tree 8 (fun v => Reduce.laneDot xv yv (n : Int) ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0
  let pv : BufView Float32 .real := { size := G, get := fun j => part.getD j 0 }
  Reduce.tree 8 (fun v => Reduce.laneSum pv (G : Int) ((2 ^ 8 : Nat) : Int) (v : Int)) 8 0

def one (n G : Nat) : IO Unit := do
  let xh : Float32^[n] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 31 + 7) % 1013) * 0.001 - 0.4
  let yh : Float32^[n] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 17 + 3) % 911) * 0.002 - 0.9
  let zh : Float32^[G] := Tensor.ofFn fun _ => 0
  let z1h : Float32^[1] := Tensor.ofFn fun _ => 0
  let sH := (sumT G xh zh z1h : Float32^[1]).data.toArray[0]!
  let dH := (dotT G xh yh zh z1h : Float32^[1]).data.toArray[0]!
  let sS := sumSpec G xh.data.toArray
  let dS := dotSpec G xh.data.toArray yh.data.toArray
  check (sH.toBits == sS.toBits) s!"Reduce: sum n={n} G={G}: the launch gives {sH}, the tree of the lane sums {sS}"
  check (dH.toBits == dS.toBits)
    s!"Reduce: dot n={n} G={G}: the launch gives {dH}, the tree of the lane dot products {dS}"
  -- the plain sum: the tree differs from it by rounding only
  let plainS := xh.data.toArray.foldl (· + ·) 0
  check ((sH - plainS).abs ≤ 1e-3 * (1 + plainS.abs)) s!"Reduce: sum n={n} G={G}: {sH} is far from the plain sum {plainS}"

#eval one 700 2
#eval one 100 1

end NumLean.Tests.KernelLang.Reduce
