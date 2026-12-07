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
# A per-element kernel that stores into a buffer it reads

`accumE` is the second launch of a pullback, written as a per-element kernel: the work item `i` computes
`dx[i] + w[i] * x[i]`, and the result is the storage of `dx`.

* `accumE_inPlace`: the launch may store into `dx` (`ElemKernel.Lemmas.inPlace_of_own`, by unfolding the body:
  `dx` is loaded at the index of the work item only);
* `accumInto`: the update, one launch (`ElemKernel.runInPlace`);
* `getElem_accumInto`: its entry `i` is `dx[i] + w[i] * x[i]`, in every model and on every backend
  (`ElemKernel.Lemmas.getElem_runInPlace`);
* `run`: on host tensors against a plain loop.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.ElemInPlace

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- `dx[i] + w[i] * x[i]`. -/
def accumE : ElemKernel .real := kernel% [dx, w, x] =>
  return dx[gid] + w[gid] * x[gid]

section Theorems

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- **The launch of `accumE` may store into `dx`**: the body loads `dx` at the index of the work item only. -/
theorem accumE_inPlace (bufs : Bufs R accumE.sig.bufs) (gdims : List Nat) (m : Nat) :
    accumE.toKernel.InPlace () bufs gdims 0 m := by
  refine ElemKernel.Lemmas.inPlace_of_own accumE () bufs gdims 0 m fun c => ?_
  simp [accumE, Body.Loads, Expr.Loads, Expr.loadN, Expr.eval, Var.idx]

/-- `dx := dx + w * x`, entry by entry, into the storage of `dx`: one launch. -/
def accumInto [KernelOps R] {m : Nat} (dx w x : R^[m]) : R^[m] :=
  accumE.runInPlace () (AnyBuf.ofTensor dx, AnyBuf.ofTensor w, AnyBuf.ofTensor x, ()) .here
    (accumE_inPlace _ _ _)

/-- **The entry `i` of the update is `dx[i] + w[i] * x[i]`**, in every model and on every backend. -/
theorem getElem_accumInto [KernelOps R] {m : Nat} (dx w x : R^[m]) (i : Fin m) :
    (accumInto dx w x)[i] = dx[i] + w[i] * x[i] := by
  unfold accumInto
  refine (ElemKernel.Lemmas.getElem_runInPlace accumE ()
    (AnyBuf.ofTensor dx, AnyBuf.ofTensor w, AnyBuf.ofTensor x, ()) .here _ i).trans ?_
  simp [accumE, ElemKernel.evalAt, Body.eval, Expr.eval, Expr.loadN, RBin.eval, Ins.views, Bufs.get,
    AnyBuf.Lemmas.read_ofTensor]

end Theorems

/--
info: 'NumLean.Tests.KernelLang.ElemInPlace.getElem_accumInto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms getElem_accumInto

def run : IO Unit := do
  let m := 37
  let dx : Float64^[m] := Tensor.ofFn fun i => Util.g64 1 i.val
  let w : Float64^[m] := Tensor.ofFn fun i => Util.g64 2 i.val
  let x : Float64^[m] := Tensor.ofFn fun i => Util.g64 3 i.val
  let da := dx.data.toArray
  let wa := w.data.toArray
  let xa := x.data.toArray
  let y := accumInto dx w x
  for i in List.finRange m do
    let ref := da[i.val]! + wa[i.val]! * xa[i.val]!
    check (y[i].toBits == ref.toBits) s!"ElemInPlace: accumInto at {i}: {y[i]} and {ref}"

#eval run

end NumLean.Tests.KernelLang.ElemInPlace
