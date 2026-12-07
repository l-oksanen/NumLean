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
# A launch that returns every output

`pair` has two outputs: every work item stores `z[gid] := 2 x[gid]` and `dz[gid] := x[gid] + 1`. One launch
(`Kernel.runAll`) returns both tensors.

* `pair_independentAll`: the launch is independent for every output, for every input, number of groups and output
  sizes (one output at a time, from `pair_outKeys`);
* `run`: on the host and on the device, `runAll` gives, for each output, the entries of the reference
  (`Kernel.Lemmas.getElem_runAll`); the outputs have different sizes (a store beyond an output is dropped).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.MultiOut

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- Two outputs, stored by one step. -/
def pair : Kernel := kernel% [x] -> [z, dz] items 4 =>
  z[gid * 4 + lid] := x[gid * 4 + lid] * 2.0
  dz[gid * 4 + lid] := x[gid * 4 + lid] + 1.0

section Independence

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

open NumLean.KernelLang.Prog.Lemmas

/-- The step of `pair` stores to no shared array. -/
theorem pair_stepsSafe (x : BufView R .real) (groups g : Nat) :
    pair.body.AllSteps (fun s => Stmt.StepSafe (R := R) 4 [groups] () (x, ()) g s) := by
  simp only [pair, Prog.AllSteps]
  exact ⟨stepSafe_of_noShared _ _ _ _ _ _ (by decide), trivial⟩

/-- The destinations of the stores of the group `g` to either output: its four work items store at `4 g + lid`. -/
theorem pair_outKeys (x : BufView R .real) (groups g j : Nat) (hj : j < 2) :
    ((pair.evalGroup (R := R) () (x, ()) [groups] g).flatMap (Write.scalarsAt j)).map Prod.fst
      = (List.finRange 4).map fun lid => ((g * 4 + lid.val : Nat) : Int) := by
  unfold Kernel.evalGroup Kernel.initState Kernel.groupSize
  simp only [pair, eval_seq, eval_skip]
  rw [out_eval_step]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals
    simp [Stmt.writes, Write.toOuts, Var.split, Write.scalarsAt, Expr.eval, stepCtx, Var.idx, List.finRange_succ, axesSize,
      IBin.eval, Env.get]

/-- **The launch of `pair` is independent for every output**, for every input, number of groups and output
sizes. -/
theorem pair_independentAll (x : BufView R .real) (groups m m' : Nat) :
    pair.IndependentAll (R := R) () (x, ()) [groups] [m, m'] := by
  refine ⟨fun g _ => raceFree_of_allSteps _ _ _ _ _ _ (pair_stepsSafe x groups g) () _, fun j hj => ?_⟩
  have hj2 : j < 2 := by simpa using hj
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine Stores.Lemmas.independent_flatMap _ _ List.nodup_range (fun g _ => ?_) (fun i _ i' _ a ha b hb _ hab => ?_)
  · have hk := pair_outKeys x groups g j hj2
    unfold Stores.Independent
    refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
    rw [hk]
    refine (List.nodup_finRange 4).map fun a b h => Fin.ext ?_
    simp only [Int.natCast_inj] at h
    omega
  · have ha' : a.1 ∈ (List.finRange 4).map fun lid => ((i * 4 + lid.val : Nat) : Int) :=
      pair_outKeys x groups i j hj2 ▸ List.mem_map_of_mem ha
    have hb' : b.1 ∈ (List.finRange 4).map fun lid => ((i' * 4 + lid.val : Nat) : Int) :=
      pair_outKeys x groups i' j hj2 ▸ List.mem_map_of_mem hb
    obtain ⟨la, _, ea⟩ := List.mem_map.mp ha'
    obtain ⟨lb, _, eb⟩ := List.mem_map.mp hb'
    have := la.isLt
    have := lb.isLt
    omega

end Independence

/--
info: 'NumLean.Tests.KernelLang.MultiOut.pair_independentAll' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms pair_independentAll

def run : IO Unit := do
  let groups := 5
  let n := 4 * groups
  -- the second output is shorter: the stores beyond it are dropped
  let m' := 13
  let xh : Float32^[n] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 13 + 5) % 23) * 0.257 - 2
  let zh : Float32^[n] := Tensor.ofFn fun i => Float32.ofNat i.val
  let dh : Float32^[m'] := Tensor.ofFn fun i => 100 + Float32.ofNat i.val
  let (z, dz, ()) := pair.runAll (ms := [n, m']) () (AnyBuf.ofTensor xh, ()) [groups] (zh, dh, ())
    (pair_independentAll _ groups n m')
  let xa := xh.data.toArray
  let refZ : Array Float32 := Array.ofFn fun i : Fin n => xa[i.val]! * 2.0
  let refD : Array Float32 := Array.ofFn fun i : Fin m' => xa[i.val]! + 1.0
  check (mism32 z.data.toArray refZ == 0) "MultiOut: the first output on the host differs from the loop"
  check (mism32 dz.data.toArray refD == 0) "MultiOut: the second output on the host differs from the loop"
  -- the operands are not changed
  check (mism32 xh.data.toArray xa == 0) "MultiOut: the input changed"

#eval run

end NumLean.Tests.KernelLang.MultiOut
