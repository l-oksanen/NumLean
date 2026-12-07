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
# A launch of a program that stores into a buffer it reads

`accum` is the shape of the pullback of a kernel that reads its input at its own index: every work item computes
`dx[gid] + w[gid] x[gid]` and stores it to its first output, and stores `2 x[gid]` to a second output. The first
output is the storage of the input `dx`.

* `accum_steps`: every step may run in place (`Prog.InPlaceSteps`), by unfolding the step
  (`Prog.Lemmas.stepInPlace_of_loads` and `simp`): the load of `dx` is at the destination of the work item's own
  store, before the store;
* `accum_inPlace`, `accum_inPlaceAll`: the launch may store its first output into `dx`
  (`Kernel.Lemmas.inPlace_of_steps`), and the outputs as declared `[buf dx, fresh m]`;
* `accum_independentAll`: the launch is independent for every output;
* `accum_entry`: the entry `i` of the first output of `Kernel.runAllInPlace` is `dx[i] + w[i] x[i]`, in every
  model and on every backend;
* `run`: `Kernel.runInPlace` and `Kernel.runAllInPlace` on host tensors against plain loops.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.InPlace

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- `o[i] := dx[i] + w[i] x[i]` and `p[i] := 2 x[i]`. -/
def accum : Kernel := kernel% [dx, w, x] -> [o, p] items 1 =>
  o[gid] := dx[gid] + w[gid] * x[gid]
  p[gid] := x[gid] * 2.0

section Proofs

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

open NumLean.KernelLang.Prog.Lemmas

/-- Every step of `accum` may run with its first output stored into `dx`: the load of `dx` is at the destination
of the work item's own store, which it has not issued yet. -/
theorem accum_steps (dx w x : BufView R .real) (n g m : Nat) (dests : List Int) :
    accum.body.InPlaceSteps (R := R) accum.groupSize [n] () (dx, w, x, ()) g 0 1 0 m dests := by
  simp only [accum, Prog.InPlaceSteps]
  refine ⟨stepInPlace_of_loads _ _ _ _ _ _ _ _ _ _ fun δ sh ρ lid => ?_, trivial⟩
  simp [Stmt.Loads, Expr.Loads, Expr.loadN, Stmt.writes, Stmt.eval, Expr.eval, Write.toOuts, Var.split,
    Write.outDestsAt, Write.scalarsAt, Var.idx]

/-- **The launch of `accum` may store its first output into `dx`.** -/
theorem accum_inPlace (dx w x : BufView R .real) (n m : Nat) : accum.InPlace (R := R) () (dx, w, x, ()) [n] 0 m :=
  Kernel.Lemmas.inPlace_of_steps accum () (dx, w, x, ()) [n] 0 m fun g _ => accum_steps dx w x n g m _

/-- The step of `accum` stores to no shared array. -/
theorem accum_stepsSafe (dx w x : BufView R .real) (n g : Nat) :
    accum.body.AllSteps (fun s => Stmt.StepSafe (R := R) 1 [n] () (dx, w, x, ()) g s) := by
  simp only [accum, Prog.AllSteps]
  exact ⟨stepSafe_of_noShared _ _ _ _ _ _ (by decide), trivial⟩

/-- The stores of the group `g` to the first output: `dx[g] + w[g] x[g]` at `g`. -/
theorem accum_stores0 (dx w x : BufView R .real) (n g : Nat) :
    (accum.evalGroup (R := R) () (dx, w, x, ()) [n] g).flatMap (Write.scalarsAt 0)
      = [((g : Int), dx.read g + w.read g * x.read g)] := by
  unfold Kernel.evalGroup Kernel.initState Kernel.groupSize
  simp only [accum, eval_seq, eval_skip]
  rw [out_eval_step]
  simp [Stmt.writes, Stmt.eval, Write.toOuts, Var.split, Write.scalarsAt, Expr.eval, Expr.loadN, stepCtx, Var.idx,
    List.finRange_succ, axesSize, Bufs.get, Bufs.append, RBin.eval]

/-- The destinations of the stores of the group `g` to either output: `g`. -/
theorem accum_outKeys (dx w x : BufView R .real) (n g j : Nat) (hj : j < 2) :
    ((accum.evalGroup (R := R) () (dx, w, x, ()) [n] g).flatMap (Write.scalarsAt j)).map Prod.fst = [(g : Int)] := by
  unfold Kernel.evalGroup Kernel.initState Kernel.groupSize
  simp only [accum, eval_seq, eval_skip]
  rw [out_eval_step]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals
    simp [Stmt.writes, Stmt.eval, Write.toOuts, Var.split, Write.scalarsAt, Expr.eval, stepCtx, Var.idx,
      List.finRange_succ, axesSize]

/-- **The launch of `accum` is independent for every output.** -/
theorem accum_independentAll (dx w x : BufView R .real) (n m m' : Nat) :
    accum.IndependentAll (R := R) () (dx, w, x, ()) [n] [m, m'] := by
  refine ⟨fun g _ => raceFree_of_allSteps _ _ _ _ _ _ (accum_stepsSafe dx w x n g) () _, fun j hj => ?_⟩
  have hj2 : j < 2 := by simpa using hj
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine Stores.Lemmas.independent_flatMap _ _ List.nodup_range (fun g _ => ?_) (fun i _ i' _ a ha b hb _ hab => ?_)
  · unfold Stores.Independent
    refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
    rw [accum_outKeys dx w x n g j hj2]
    exact List.nodup_singleton _
  · have ha' : a.1 ∈ [(i : Int)] := accum_outKeys dx w x n i j hj2 ▸ List.mem_map_of_mem ha
    have hb' : b.1 ∈ [(i' : Int)] := accum_outKeys dx w x n i' j hj2 ▸ List.mem_map_of_mem hb
    simp only [List.mem_singleton] at ha' hb'
    omega

end Proofs

section Launch

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The outputs of `accum`: the first is the storage of `dx`, the second a tensor of its own. -/
abbrev accumDecls (m' : Nat) : List (OutDecl accum.sig.bufs) := [.buf .here, .fresh m']

/-- **The launch of `accum` may store its outputs as declared.** -/
theorem accum_inPlaceAll {n : Nat} (dx w x : R^[n]) (m' : Nat) :
    accum.InPlaceAll (R := R) () (AnyBuf.ofTensor dx, AnyBuf.ofTensor w, AnyBuf.ofTensor x, ()) [n]
      (accumDecls m') :=
  ⟨⟨accum_inPlace _ _ _ n _, trivial⟩, by simp [OutDecl.bufIdxs, Var.idx]⟩

variable [KernelOps R]

/-- The pullback step in place: `dx` and the second output after one launch. -/
def accumRun {n : Nat} (dx w x : R^[n]) {m' : Nat} (p : R^[m']) : R^[n] × R^[m'] :=
  let r := accum.runAllInPlace () (AnyBuf.ofTensor dx, AnyBuf.ofTensor w, AnyBuf.ofTensor x, ()) [n]
    (accumDecls m') (p, ()) (accum_independentAll _ _ _ n n m') (accum_inPlaceAll dx w x m')
  (r.1, r.2.1)

/-- **An entry of the output that is stored into `dx`**: `dx[i] + w[i] x[i]`, in every model and on every
backend. -/
theorem accum_entry {n : Nat} (dx w x : R^[n]) {m' : Nat} (p : R^[m']) (i : Fin n) :
    (accumRun dx w x p).1[i] = dx[i] + w[i] * x[i] := by
  have h := Kernel.Lemmas.getElem_runAllInPlace accum ()
    (AnyBuf.ofTensor dx, AnyBuf.ofTensor w, AnyBuf.ofTensor x, ()) [n] (accumDecls m') (p, ())
    (accum_independentAll _ _ _ n n m') (accum_inPlaceAll dx w x m') ⟨0, by simp [OutDecl.sizes]⟩ i
  refine h.trans ?_
  have hw : (((i.val : Nat) : Int), dx[i] + w[i] * x[i]) ∈ accum.outStores (R := R) ()
      ((AnyBuf.ofTensor dx).view, (AnyBuf.ofTensor w).view, (AnyBuf.ofTensor x).view, ()) [n] 0 := by
    unfold Kernel.outStores Kernel.stores
    rw [List.flatMap_assoc]
    refine List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
    rw [accum_stores0]
    simp only [List.mem_singleton, AnyBuf.Lemmas.read_ofTensor]
  exact Stores.Lemmas.run_eq_writer ((accum_independentAll _ _ _ n n m').2 0 (by simp)) _ hw
    ⟨Int.natCast_nonneg _, by show ((i.val : Nat) : Int) < (n : Int); exact_mod_cast i.isLt⟩

end Launch

/--
info: 'NumLean.Tests.KernelLang.InPlace.accum_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms accum_entry

def run : IO Unit := do
  let n := 17
  let m' := 11
  let dx : Float32^[n] := Tensor.ofFn fun i => f32 i.val
  let w : Float32^[n] := Tensor.ofFn fun i => f32 (i.val + 100)
  let x : Float32^[n] := Tensor.ofFn fun i => f32 (i.val + 200)
  let p : Float32^[m'] := Tensor.ofFn fun i => 100 + Float32.ofNat i.val
  let da := dx.data.toArray
  let wa := w.data.toArray
  let xa := x.data.toArray
  let refO : Array Float32 := Array.ofFn fun i : Fin n => da[i.val]! + wa[i.val]! * xa[i.val]!
  let refP : Array Float32 := Array.ofFn fun i : Fin m' => xa[i.val]! * 2.0
  -- every output, the first in place
  let (o, q) := accumRun dx w x p
  check (mism32 o.data.toArray refO == 0) "InPlace: the output stored into its input differs from the loop"
  check (mism32 q.data.toArray refP == 0) "InPlace: the second output differs from the loop"
  -- the first output alone, in place
  let o' := accum.runInPlace () (AnyBuf.ofTensor dx, AnyBuf.ofTensor w, AnyBuf.ofTensor x, ()) [n] .here
    ⟨(accum_independentAll _ _ _ n n 0).1, fun j hj => by
      have : j = 0 := by simpa using hj
      subst this
      exact (accum_independentAll _ _ _ n n 0).2 0 (by simp)⟩
    (accum_inPlace _ _ _ n _)
  check (mism32 o'.data.toArray refO == 0) "InPlace: runInPlace differs from the loop"

#eval run

end NumLean.Tests.KernelLang.InPlace
