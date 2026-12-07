/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.Cached
public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.Map
public import NumLean.Kernel.Run.StoreKernel

/-!
# The kernel of an element-wise map through layouts of any rank (`MapExpr.mapN`)

`MapExpr.elemKernel` (`Lib/Map.lean`) reads the entry `g` of every input at the work item `g`: tensors read whole.
`MapExpr.mapN k r` is the same tree through **NumLean's layouts of `r` normalised axes**: a store kernel whose work
item has one slot, at its position in the layout of the first input, which it updates in place with the tree at
the entries of the inputs, each read at its position in its own layout:

```
x₀[pos₀] := k(x₀[pos₀], x₁[pos₁], …)
```

* `mapN k r`: **the store kernel**. The trees of `TensorKernelOps.tensorMap` (one input) and `tensorZip` (two
  inputs, the first one the destination) are its two uses (`Ops.map`, `Ops.zip`, `Kernel/Ops/Map.lean`);
* `mapFam k r`, `mapFamTable k`, `mapFamCached k r`: the kernels `(mapN k r).toKernel` of a tree by the number of
  axes, from a lazy table, so that a launch hands the backend the same kernel object every time;
* `LazyCached.table`, `LazyCached.get`: the lazy table of a family, the counterpart of `Cached.table`
  (`Kernel/Run/Cached.lean`).

The parameters of the kernel, which precede it in the file:

* `layoutSig k r`: the parameters are the integers of the layouts, `r + 1` per input (the offset and the `r`
  strides of the input `i` start at `i (r + 1)`), then the parameters and the literals of the tree as real
  parameters (`MapExpr.kernelParams`); the buffers are the inputs;
* `liftInt`, `liftReal`: an integer parameter, a real parameter, as the bodies see them (behind the slot and the
  destination);
* `posOf k r i`: the position of the work item in the layout of the input `i` (`Expr.layoutPos`);
* `parOfN k r j`: the real parameter `j` (`0` beyond them); `varOf k r i`: the input `i` (the first one read at
  the destination of the slot); `layoutParams k r f params`: the values of the parameters.

The work items are read along the axes of the launch (`Expr.gaxis`): nothing is divided. The theorems (what a work
item stores, independence, in place) are in `Lib/MapLayoutLemmas.lean`, proved in `Lib/Internal/MapLayout.lean`.
Proof obligations used here: `LazyCached.Lemmas.get_table` (`Kernel/Run/Cached.lean`) (what the launches of the families of `Kernel/Ops/`
take) and `MapExpr.Lemmas.posOf_lt` (the layout of an input is inside the integers).
-/

@[expose] public section

namespace NumLean.KernelLang

universe u

end NumLean.KernelLang

namespace NumLean.MapExpr

open NumLean.KernelLang

variable {K : Type} {nvar nparam : Nat}

/-! ### The parameters of `mapN`

The signature of the kernel `mapN` below and how its bodies reach its parameters and its inputs. -/

/-- The number of integer parameters of `mapN k r`: `r + 1` per input. -/
@[reducible] def nInts (nvar r : Nat) : Nat := nvar * (r + 1)

/-- The signature of `mapN k r`: the integers of the layouts of the inputs, then the parameters and the literals of
the tree; the inputs as buffers of reals. -/
@[reducible] def layoutSig (k : MapExpr K nvar nparam) (r : Nat) : Sig :=
  { params := List.replicate (nInts nvar r) Ty.int ++ List.replicate (nparam + k.nlits) Ty.real,
    bufs := List.replicate nvar Ty.real }

/-- An integer parameter of `mapN k r`, as the bodies see it (behind the slot and the destination). -/
def liftInt (k : MapExpr K nvar nparam) (r : Nat) (v : Var (List.replicate (nInts nvar r) Ty.int) .int) :
    Var (ssig (k.layoutSig r)).params .int :=
  .there (.there (Var.inl v))

/-- A real parameter of `mapN k r`, as the bodies see it. -/
def liftReal (k : MapExpr K nvar nparam) (r : Nat) (v : Var (List.replicate (nparam + k.nlits) Ty.real) .real) :
    Var (ssig (k.layoutSig r)).params .real :=
  .there (.there (Var.inr _ v))

/-- The first integer parameter of the layout of the input `i` is inside the integers. (Proof obligation of
`MapExpr.posOf`, and of the complex map in `Kernel/Lib/ComplexMap.lean`.) -/
theorem Lemmas.posOf_lt (r : Nat) (i : Fin nvar) : i.val * (r + 1) + r < nInts nvar r := by
  have : (i.val + 1) * (r + 1) ≤ nvar * (r + 1) := Nat.mul_le_mul_right _ i.isLt
  rw [Nat.add_mul, Nat.one_mul] at this
  unfold nInts
  omega

/-- **The position of the work item in the layout of the input `i`**: the offset plus the indices of the work item
along the axes times the strides. -/
def posOf (k : MapExpr K nvar nparam) (r : Nat) (i : Fin nvar) : Expr (ssig (k.layoutSig r)) [] .int :=
  Expr.layoutPos r (nInts nvar r) (i.val * (r + 1)) (Lemmas.posOf_lt r i) (k.liftInt r)

/-- The real parameter `j` of `mapN k r` (`0` beyond them): the parameter `j` of the tree, or its literal
`j - nparam`. -/
def parOfN (k : MapExpr K nvar nparam) (r : Nat) (j : Nat) : Expr (ssig (k.layoutSig r)) [] .real :=
  if h : j < nparam + k.nlits then .param (k.liftReal r (rvar _ j h)) else .litNat 0

/-- The input `i` of the tree in the kernel `mapN k r`: the entry of the buffer `i` at the position of the work item
in its layout; for the first input, the destination of the slot (the second integer of the body), which is that
position. -/
def varOf (k : MapExpr K (nvar + 1) nparam) (r : Nat) (i : Fin (nvar + 1)) : Expr (ssig (k.layoutSig r)) [] .real :=
  if i.val = 0 then .load (rvar (nvar + 1) i.val i.isLt) (.param (.there .here))
  else .load (rvar (nvar + 1) i.val i.isLt) (k.posOf r i)

/-! ### The kernel `mapN` and its family -/

/-- **The kernel of the tree `k` through layouts of `r` axes**: the work item updates the entry of the first input
at its position in the first layout with the tree at the entries of the inputs, each at its position in its own
layout. In place: the first input is the output. -/
def mapN (k : MapExpr K (nvar + 1) nparam) (r : Nat) : StoreKernel where
  sig := k.layoutSig r
  count := .ret (.litInt 1)
  dest := .ret (k.posOf r 0)
  val := .ret (k.toIR (k.varOf r) (k.parOfN r) 0)

/-- The integer parameters `f` of the layouts and the parameters of the tree `k`, the parameters of `mapN k r`. -/
def layoutParams {R : Type} {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type}
    [NumLean.SmallTensorOps R Rt] [Zero R] (k : MapExpr R nvar nparam) (r : Nat) (f : Nat → Int)
    (params : Fin nparam → R) : Env R (k.layoutSig r).params :=
  Env.append (Env.ints f (nInts nvar r)) (k.kernelParams params)

/-- The kernels `(mapN k r).toKernel` of a tree, a family indexed by the number of axes `r`: what the registry of
compiled code holds for a tree (`Host.HasFamilyCode`). -/
def mapFam (k : MapExpr K (nvar + 1) nparam) (r : Nat) : Kernel := (k.mapN r).toKernel

/-- The kernels `mapFam k 0, …, mapFam k 4`, each built when it is first read (once where `k` is a closed term). -/
def mapFamTable (k : MapExpr K (nvar + 1) nparam) : Array (Thunk Kernel) := LazyCached.table 5 k.mapFam

/-- `mapFam k r` from its table: the kernel object a launch hands the backend (`Ops.map`, `Ops.zip`). -/
@[inline] def mapFamCached (k : MapExpr K (nvar + 1) nparam) (r : Nat) : Kernel :=
  LazyCached.get k.mapFamTable k.mapFam r

end NumLean.MapExpr
