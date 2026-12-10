/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Axes
public import NumLean.Interface.MapExpr.Basic
public import NumLean.Kernel.Run.ElemKernel

/-!
# The kernel of an element-wise map (`MapExpr.elemKernel`)

A `MapExpr K nvar nparam` (`Interface/MapExpr/Basic.lean`) is the tree of an element-wise map that the
`compile_map` tactic finds from a Lean function; `TensorKernelOps` (`NumLean/Interface/TensorKernel.lean`) takes
it next to the function. Here it becomes a kernel of the language, `MapExpr.elemKernel k`, for tensors read whole
(`Ops.mapAll`, `Ops.zipAll`, `Kernel/Ops/Map.lean`); the kernel through layouts is `MapExpr.mapN`
(`Lib/MapLayout.lean`).

* `MapExpr.lits k`, `MapExpr.nlits k`: the literals of the tree in the order of a walk (first operand first). The
  IR holds no value of the scalar (an `Expr` means the same in every model), so a literal is a parameter of the
  kernel;
* `MapExpr.toIR vars par k off`: **the expression of the tree** in the IR, its inputs `vars i` and its parameters
  `par j` given as expressions (`par j` for the parameter `j < nparam`, `par (nparam + off + j)` for the literal
  number `j` of the subtree whose literals start at `off`). Each constructor is the operation of the IR with the
  same meaning (`RBin`, `RUn`): `add`, `sub`, `mul`, `div`, `neg`, `abs`, `sqrt`, `exp`, `log`, `sin`, `cos`,
  `min`, `max`, `npow n`;
* `MapExpr.elemKernel k`: **the per-element kernel of the map**: the work item `g` reads the entry `g` of the `nvar`
  input buffers and returns the tree at them. Parameters: the `nparam` parameters of the tree, then its literals
  (`MapExpr.kernelParams k params`); buffers: the inputs;
* `rvar N j`, `Env.reals f N`: the parameter `j` of `N` real parameters, and their values.

The theorems are in `Lib/MapLemmas.lean`, proved in `Lib/Internal/Map.lean`: the element of a work item is
`k.eval` of the entries it reads, in every model (`MapExpr.Lemmas.evalAt_elemKernel`), and a launch may store into
an input buffer (`MapExpr.Lemmas.elemKernel_inPlace`: every load is at the position of the work item). There are no
theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The parameter `k` of `N` real parameters. -/
def rvar : (N k : Nat) → k < N → Var (List.replicate N Ty.real) .real
  | _ + 1, 0, _ => .here
  | N + 1, k + 1, h => .there (rvar N k (Nat.lt_of_succ_lt_succ h))

/-- The values `f 0, …, f (N - 1)` of `N` real parameters. -/
def Env.reals {R : Type} {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt]
    (f : Nat → R) : (N : Nat) → Env R (List.replicate N Ty.real)
  | 0 => ()
  | N + 1 => (f 0, Env.reals (fun j => f (j + 1)) N)

end NumLean.KernelLang

namespace NumLean.MapExpr

open NumLean.KernelLang

variable {K : Type} {nvar nparam : Nat}

/-- The literals of the tree, in the order of a walk (the first operand first). -/
def lits : MapExpr K nvar nparam → List K
  | .var _ | .param _ => []
  | .lit c => [c]
  | .add a b | .sub a b | .mul a b | .div a b | .min a b | .max a b => a.lits ++ b.lits
  | .neg a | .abs a | .sqrt a | .exp a | .log a | .sin a | .cos a | .npow _ a => a.lits

/-- The number of literals of the tree. -/
def nlits (k : MapExpr K nvar nparam) : Nat := k.lits.length

/-- **The expression of the tree in the IR**: the input `i` is `vars i`, the parameter `j` is `par j`, and the
literal number `j` of the tree, whose literals start at `off`, is `par (nparam + off + j)`. -/
def toIR {S : Sig} {Γ : List Ty} (vars : Fin nvar → Expr S Γ .real) (par : Nat → Expr S Γ .real) :
    MapExpr K nvar nparam → Nat → Expr S Γ .real
  | .var i, _ => vars i
  | .param i, _ => par i.val
  | .lit _, off => par (nparam + off)
  | .add a b, off => .rbin .add (a.toIR vars par off) (b.toIR vars par (off + a.nlits))
  | .sub a b, off => .rbin .sub (a.toIR vars par off) (b.toIR vars par (off + a.nlits))
  | .mul a b, off => .rbin .mul (a.toIR vars par off) (b.toIR vars par (off + a.nlits))
  | .div a b, off => .rbin .div (a.toIR vars par off) (b.toIR vars par (off + a.nlits))
  | .min a b, off => .rbin .min (a.toIR vars par off) (b.toIR vars par (off + a.nlits))
  | .max a b, off => .rbin .max (a.toIR vars par off) (b.toIR vars par (off + a.nlits))
  | .neg a, off => .runa .neg (a.toIR vars par off)
  | .abs a, off => .runa .abs (a.toIR vars par off)
  | .sqrt a, off => .runa .sqrt (a.toIR vars par off)
  | .exp a, off => .runa .exp (a.toIR vars par off)
  | .log a, off => .runa .log (a.toIR vars par off)
  | .sin a, off => .runa .sin (a.toIR vars par off)
  | .cos a, off => .runa .cos (a.toIR vars par off)
  | .npow n a, off => .runa (.npow n) (a.toIR vars par off)

/-- The signature of the per-element kernel of a tree: its parameters and its literals as real parameters, its
inputs as real buffers. -/
@[reducible] def kernelSig (k : MapExpr K nvar nparam) : Sig :=
  { params := List.replicate (nparam + k.nlits) Ty.real, bufs := List.replicate nvar Ty.real }

/-- The real parameter `j` of the kernel of `k` (`0` beyond them). -/
def parOf (k : MapExpr K nvar nparam) (j : Nat) : Expr k.kernelSig [] .real :=
  if h : j < nparam + k.nlits then .param (rvar _ j h) else .litNat 0

/-- **The per-element kernel of the map `k`**: the work item `g` returns the tree at the entries `g` of the input
buffers. -/
def elemKernel (k : MapExpr K nvar nparam) : ElemKernel .real where
  sig := k.kernelSig
  body := .ret (k.toIR (fun i => .load (rvar nvar i.val i.isLt) .gid) k.parOf 0)

variable {R : Type} {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt]

/-- The values of the parameters of the kernel of `k`: the parameters `params`, then the literals of `k`. -/
def kernelParams (k : MapExpr R nvar nparam) [Zero R] (params : Fin nparam → R) :
    Env R (List.replicate (nparam + k.nlits) Ty.real) :=
  Env.reals (fun j => if h : j < nparam then params ⟨j, h⟩ else k.lits.getD (j - nparam) 0) _

end NumLean.MapExpr
