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
# A local function evaluated at an item of another launch

`localAxes` is written for a launch with two axes: it reads its indices along the axes and an extent of the
launch. `twoItemsOf` places its body twice in a kernel that is launched over **another grid** (one axis), by
`Body.toAssign` along `Subst.atItemOf`: the position is an expression, and the extents of the launch the
function was written for are expressions too (here literals).

* `eval_placeAtOf`, `twoItemsOf_evalAt`: in every model, the work item `i` of `twoItemsOf e dims`, in a launch
  with any extents, computes the value of `e` at the items `i` and `i + 1` of the launch with the extents `dims`
  (`Body.Lemmas.eval_toAssign_nil`, `Subst.Lemmas.agree_atItemOf`);
* `inst_eval`: an expression with a local for its argument, applied to an argument expression (`Expr.inst`,
  `Expr.Lemmas.eval_inst`);
* `run`: the same on host tensors by the interpreter, against plain Lean.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.SubstAtOfTest

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- A local function that reads its indices along the two axes of a launch, and an extent of the launch. -/
def localAxes : ElemKernel .real := kernel% [x[_my, mx]] @[iy < _ny, ix < nx] =>
  return x[iy, ix] * real(ix + 1) + real(iy * nx) + real(mx)

/-- The extents `dims` as literal expressions. -/
def litDims {S : Sig} {Δ : List Ty} (dims : List Nat) (k : Nat) : Expr S Δ .int := .litInt ((dims.getD k 1 : Nat) : Int)

/-- The body of `e`, placed at the item `g` of the launch with the extents `dims`, with its result assigned to
the local `dst`. -/
def placeAtOf {Δ : List Ty} (e : ElemKernel .real) (g : Expr e.sig Δ .int) (dims : List Nat) (dst : Var Δ .real) :
    Stmt e.sig Δ :=
  e.body.toAssign ((Subst.id e.sig Δ).atItemOf g (litDims dims)) dst

/-- The local function at the items `gid` and `gid + 1` of the launch with the extents `dims`. -/
def twoItemsOf (e : ElemKernel .real) (dims : List Nat) : ElemKernel .real where
  sig := e.sig
  body :=
    .letMut (.litNat 0) <| .letMut (.litNat 0) <|
      .seq (placeAtOf e .gid dims (.there .here)) <|
      .seq (placeAtOf e (.ibin .add .gid (.litInt 1)) dims .here) <|
      .ret (.rbin .add (.var (.there .here)) (.var .here))

section Theorems

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **A kernel placed at the item `g` of the launch with the extents `dims` computes what it computes at that
item of that launch**, whatever the launch `od` of the work item that evaluates it. -/
theorem eval_placeAtOf {Δ : List Ty} (e : ElemKernel .real) (g : Expr e.sig Δ .int) (dims : List Nat)
    (dst : Var Δ .real) (params : Env R e.sig.params) (bufs : Bufs R e.sig.bufs) (i j : Nat) (od : List Nat)
    (δ : Env R Δ) (hg : g.eval { params := params, bufs := bufs, gid := i, odims := od } δ = (j : Int)) :
    (placeAtOf e g dims dst).eval { params := params, bufs := bufs, gid := i, odims := od } δ
      = δ.set dst (e.evalAt params bufs j dims) :=
  Body.Lemmas.eval_toAssign_nil
    (Subst.Lemmas.agree_atItemOf (σ := Subst.id e.sig Δ)
      (c := { params := params, bufs := bufs, gid := j, odims := dims })
      (c' := { params := params, bufs := bufs, gid := i, odims := od }) (δ := δ) g (litDims dims)
      (fun _ => rfl) (fun _ => rfl) hg (fun _ => rfl)) dst e.body

/-- **The work item `i` of `twoItemsOf e dims` computes the kernel at the items `i` and `i + 1` of the launch
with the extents `dims`**, in every model and in a launch with any extents. -/
theorem twoItemsOf_evalAt (e : ElemKernel .real) (dims : List Nat) (params : Env R e.sig.params)
    (bufs : Bufs R e.sig.bufs) (i : Nat) (od : List Nat) :
    (twoItemsOf e dims).evalAt params bufs i od
      = e.evalAt params bufs i dims + e.evalAt params bufs (i + 1) dims := by
  simp only [twoItemsOf, ElemKernel.evalAt, Body.eval]
  rw [eval_placeAtOf e .gid dims _ params bufs i i od _ rfl,
    eval_placeAtOf e (.ibin .add .gid (.litInt 1)) dims _ params bufs i (i + 1) od _ (by
      simp only [Expr.eval, IBin.eval]
      push_cast
      rfl)]
  rfl

/-- The one argument of an expression with one local. -/
def arg1 {S : Sig} {Γ : List Ty} (a : Expr S Γ .int) : {τ : Ty} → Var [.int] τ → Expr S Γ τ
  | _, .here => a

/-- **An expression with a local for its argument, applied to an argument expression**, computes the original
on the value of the argument. -/
theorem inst_eval {S : Sig} (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) (e : Expr S [.int] .int) (a : Expr S Γ .int) :
    (e.inst (arg1 a)).eval c ρ = e.eval c (a.eval c ρ, ()) :=
  Expr.Lemmas.eval_inst (ρ := (a.eval c ρ, ())) (fun v => by cases v with | here => rfl | there w => nomatch w) e

end Theorems

/--
info: 'NumLean.Tests.KernelLang.SubstAtOfTest.twoItemsOf_evalAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms twoItemsOf_evalAt

def run : IO Unit := do
  -- the function of a launch over `ny x nx`, evaluated by the work items of a launch over one axis
  let ny := 4
  let nx := 5
  let xg : Tensor Float64 (Fin ny × Fin nx) := Tensor.ofFn fun i => Util.g64 6 (i.1.val * nx + i.2.val)
  let ga := xg.data.toArray
  for od in [[ny * nx - 1], [3, 7], []] do
    for i in [0 : ny * nx - 1] do
      let got := (twoItemsOf localAxes [ny, nx]).evalAt () (Ins.views localAxes.sig.bufs (AnyBuf.ofTensor xg, ())) i od
      let f (j : Nat) : Float64 :=
        ga[j]! * Float.ofInt ((j % nx : Nat) + 1) + Float.ofInt ((j / nx * nx : Nat)) + Float.ofInt (nx : Nat)
      check (got.toBits == (f i + f (i + 1)).toBits) s!"SubstAtOf: twoItemsOf of localAxes at {i} in {od}: {got}"
  -- an expression of one local, applied to an argument
  let e : Expr localAxes.sig [.int] .int := .ibin .add (.ibin .mul (.var .here) (.var .here)) (.litInt 3)
  let a : Expr localAxes.sig [] .int := .ibin .add .gid (.litInt 2)
  for i in [0 : 6] do
    let c : Ctx Float64 localAxes.sig :=
      { params := (), bufs := Ins.views localAxes.sig.bufs (AnyBuf.ofTensor xg, ()), gid := i, odims := [] }
    let got := (e.inst (arg1 a)).eval c ()
    check (got == ((i : Int) + 2) * ((i : Int) + 2) + 3) s!"SubstAtOf: inst at {i}: {got}"

#eval run

end NumLean.Tests.KernelLang.SubstAtOfTest
