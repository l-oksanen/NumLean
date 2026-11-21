module

public import NumLean.Kernel.IR.Prog
public import NumLean.Kernel.Run.Tensor

/-!
# Kernels that update one small array per work item

`VUpdate s` is the shape of an update in place of a tensor of small arrays of the shape `s` (for the complex
kernels, `real[2]`): the work item `g` of the launch

1. computes a destination `d` (an element position of the output: `dest`),
2. reads an operand `x` (any type; it may depend on `d`),
3. reads the old element `y` (it may depend on `x` and `d`: for an update in place, the vector load of the `s.numel`
   scalars at `d` from the flat storage of the output, `Expr.loadv`),
4. stores the value `val` (an expression of `y`, `x` and `d`) at the element `d` of the output.

`VUpdate.toKernel` is the kernel: one work item per group, one step,
`let d := dest; let x := …; let y := …; out[d] := val`. The output of a launch is a flat tensor of reals, into
which the store of a small array is the stores of its components at `s.numel * d, …, s.numel * d + s.numel - 1`.

* `VUpdate.destAt`, `xAt`, `yAt`, `valAt`: **the specification**, what the work item `g` computes, in every model;
* `VUpdate.Lemmas.independent_toKernel`: the launch is independent when different work items have different
  destinations;
* `VUpdate.Lemmas.inPlace_toKernel`: the launch may store into its input buffer `j` (`Kernel.InPlace`) when the
  work item loads that buffer only in `y`, at the scalars of its own destination;
* `VUpdate.Lemmas.getElem_runInPlace_dest`, `getElem_runInPlace_other`: the entries of the result of
  `Kernel.runInPlace`.

These are in `Complex/VUpdateLemmas.lean`, proved in `Complex/Internal/VUpdate.lean`. The store kernels of
`Run/StoreKernel.lean` are the same idea for an output of reals; this one has an output of small arrays and one
store per work item, and its bodies are expressions over the signature of the step itself.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The signature of the step of a `VUpdate` with the parameters `params`, the buffers `bufs` and the output of
small arrays of the shape `s`: the local index (not used), then the parameters. -/
@[reducible] def VUpdate.wsig {r : Rank} (s : Shape r) (params bufs : List Ty) : Sig :=
  KernelLang.wsig { params := params, bufs := bufs, outs := [.arr s] } [] 0

/-- **An update of one small array per work item**: the destination, the operand, the old element and the new
element, as expressions; each sees the ones before it as locals (the innermost first). -/
structure VUpdate {r : Rank} (s : Shape r) where
  params : List Ty
  bufs : List Ty
  /-- The type of the operand. -/
  σ : Ty
  /-- The type of the old element. -/
  τ : Ty
  /-- The destination: an element position of the output. -/
  dest : Expr (VUpdate.wsig s params bufs) [] .int
  /-- The operand; the local is the destination. -/
  x : Expr (VUpdate.wsig s params bufs) [.int] σ
  /-- The old element; the locals are the operand and the destination. -/
  y : Expr (VUpdate.wsig s params bufs) [σ, .int] τ
  /-- The new element; the locals are the old element, the operand and the destination. -/
  val : Expr (VUpdate.wsig s params bufs) [τ, σ, .int] (.arr s)

namespace VUpdate

variable {r : Rank} {s : Shape r}

/-- The signature of the kernel. -/
@[reducible] def sig (k : VUpdate s) : Sig := { params := k.params, bufs := k.bufs, outs := [.arr s] }

/-- The one step: `let d := dest; let x := …; let y := …; out[d] := val`. -/
def stepStmt (k : VUpdate s) : Stmt (VUpdate.wsig s k.params k.bufs) [] :=
  .letMut k.dest <| .letMut k.x <| .letMut k.y <| .store .here (.var (.there (.there .here))) k.val

/-- **The kernel of an update**: one work item per group and one step. -/
@[reducible] def toKernel (k : VUpdate s) : Kernel where
  sig := k.sig
  shared := []
  ssize := []
  laxes := []
  body := .step k.stepStmt

section Eval

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  (k : VUpdate s) (params : Env R k.params) (bufs : Bufs R k.bufs) (gdims : List Nat)

/-- What the work item `g` of a launch over the axes `gdims` sees. -/
def ctx (g : Nat) : Ctx R (VUpdate.wsig s k.params k.bufs) :=
  wctx (S := k.sig) (shared := []) (d := 0) gdims params bufs g () () 0

/-- The destination of the work item `g`. -/
@[nospecialize] def destAt (g : Nat) : Int := k.dest.eval (k.ctx params bufs gdims g) ()

/-- The operand of the work item `g`. -/
@[nospecialize] def xAt (g : Nat) : k.σ.denote R :=
  k.x.eval (k.ctx params bufs gdims g) (k.destAt params bufs gdims g, ())

/-- The old element that the work item `g` reads. -/
@[nospecialize] def yAt (g : Nat) : k.τ.denote R :=
  k.y.eval (k.ctx params bufs gdims g) (k.xAt params bufs gdims g, k.destAt params bufs gdims g, ())

/-- **The element that the work item `g` stores.** -/
@[nospecialize] def valAt (g : Nat) : SmallTensor R s :=
  k.val.eval (k.ctx params bufs gdims g)
    (k.yAt params bufs gdims g, k.xAt params bufs gdims g, k.destAt params bufs gdims g, ())

end Eval

end VUpdate

end NumLean.KernelLang
