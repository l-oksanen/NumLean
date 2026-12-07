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
# A local function evaluated at another item

`localF` is written for "the work item": it reads its input at `gid` and uses `gid` as a number. `twoItems`
places its body twice in one kernel, by `Body.toAssign` along `Subst.atItemOf` (in the same launch: the extents are `Expr.odim`): once at the work item itself and
once **at the next item**, `gid + 1`.

* `twoItems_evalAt`: in every model, the work item `i` of `twoItems` computes the value of `localF` at `i` plus
  its value at `i + 1` (`Body.Lemmas.eval_toAssign_nil`, `Subst.Lemmas.agree_atItemOf`);
* `run`: the same on host tensors by the interpreter, against plain Lean; and a body that reads its index along
  an axis of a launch with two axes, placed at another item (`Expr.gaxisOf`).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.SubstAtTest

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- A local function of the work item: `a * x[gid] + gid`. -/
def localF : ElemKernel .real := kernel% (a : real) [x] =>
  return a * x[gid] + real(gid)

/-- The body of `e`, placed at the item `g` (an expression of the kernel around it), with its result assigned
to the local `dst`. -/
def placeAt {Δ : List Ty} (e : ElemKernel .real) (g : Expr e.sig Δ .int) (dst : Var Δ .real) : Stmt e.sig Δ :=
  e.body.toAssign ((Subst.id e.sig Δ).atItemOf g fun k => .odim k) dst

/-- The local function at the work item plus the local function at the next item. -/
def twoItems (e : ElemKernel .real) : ElemKernel .real where
  sig := e.sig
  body :=
    .letMut (.litNat 0) <| .letMut (.litNat 0) <|
      .seq (placeAt e .gid (.there .here)) <|
      .seq (placeAt e (.ibin .add .gid (.litInt 1)) .here) <|
      .ret (.rbin .add (.var (.there .here)) (.var .here))

section Theorems

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **A kernel placed at the item `g` computes what it computes at that item**: the statement assigns to `dst`
the value of the kernel at the position that `g` evaluates to. -/
theorem eval_placeAt {Δ : List Ty} (e : ElemKernel .real) (g : Expr e.sig Δ .int) (dst : Var Δ .real)
    (params : Env R e.sig.params) (bufs : Bufs R e.sig.bufs) (i j : Nat) (od : List Nat) (δ : Env R Δ)
    (hg : g.eval { params := params, bufs := bufs, gid := i, odims := od } δ = (j : Int)) :
    (placeAt e g dst).eval { params := params, bufs := bufs, gid := i, odims := od } δ
      = δ.set dst (e.evalAt params bufs j od) :=
  Body.Lemmas.eval_toAssign_nil
    (Subst.Lemmas.agree_atItemOf (σ := Subst.id e.sig Δ)
      (c := { params := params, bufs := bufs, gid := j, odims := od })
      (c' := { params := params, bufs := bufs, gid := i, odims := od }) (δ := δ) g (fun k => .odim k)
      (fun _ => rfl) (fun _ => rfl) hg (fun _ => rfl)) dst e.body

/-- **The work item `i` of `twoItems` computes the kernel at `i` plus the kernel at `i + 1`**, in every
model. -/
theorem twoItems_evalAt (e : ElemKernel .real) (params : Env R e.sig.params) (bufs : Bufs R e.sig.bufs) (i : Nat)
    (od : List Nat) :
    (twoItems e).evalAt params bufs i od = e.evalAt params bufs i od + e.evalAt params bufs (i + 1) od := by
  simp only [twoItems, ElemKernel.evalAt, Body.eval]
  rw [eval_placeAt e .gid _ params bufs i i od _ rfl,
    eval_placeAt e (.ibin .add .gid (.litInt 1)) _ params bufs i (i + 1) od _ (by
      simp only [Expr.eval, IBin.eval]
      push_cast
      rfl)]
  rfl

end Theorems

/--
info: 'NumLean.Tests.KernelLang.SubstAtTest.twoItems_evalAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms twoItems_evalAt

/-- A local function that reads its indices along the two axes of a launch. -/
def localAxes : ElemKernel .real := kernel% [x[_my, mx]] @[iy < _ny, ix < nx] =>
  return x[iy, ix] * real(ix + 1) + real(iy * nx) + real(mx)

def run : IO Unit := do
  let n := 12
  let x : Float64^[n + 1] := Tensor.ofFn fun i => Util.g64 2 i.val
  let xa := x.data.toArray
  let a : Float64 := 1.75
  for i in [0 : n] do
    let got := (twoItems localF).evalAt (a, ()) (Ins.views localF.sig.bufs (AnyBuf.ofTensor x, ())) i
    let f (j : Nat) : Float64 := a * xa[j]! + Float.ofNat j
    check (got.toBits == (f i + f (i + 1)).toBits) s!"SubstAt: twoItems at {i}: {got}"
  -- two axes: the item after the work item, in a launch over `ny x nx`
  let ny := 4
  let nx := 5
  let xg : Tensor Float64 (Fin ny × Fin nx) := Tensor.ofFn fun i => Util.g64 6 (i.1.val * nx + i.2.val)
  let ga := xg.data.toArray
  for i in [0 : ny * nx - 1] do
    let got := (twoItems localAxes).evalAt () (Ins.views localAxes.sig.bufs (AnyBuf.ofTensor xg, ())) i [ny, nx]
    let f (j : Nat) : Float64 :=
      ga[j]! * Float.ofInt ((j % nx : Nat) + 1) + Float.ofInt ((j / nx * nx : Nat)) + Float.ofInt (nx : Nat)
    check (got.toBits == (f i + f (i + 1)).toBits) s!"SubstAt: twoItems of localAxes at {i}: {got}"

#eval run

end NumLean.Tests.KernelLang.SubstAtTest
