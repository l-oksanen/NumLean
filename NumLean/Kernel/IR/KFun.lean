module

public import NumLean.Kernel.IR.Eval
public import NumLean.Kernel.IR.EvalLemmas

/-!
# Kernel functions and primitives

**A primitive** (`Prim`) has a name, a meaning in every model and a tag that the backend prints. It has no
implementation in the language; a call of it is the expression `Expr.call`.

**A kernel function** (`KFun`) with argument types `args` and result type `ret` is

* `spec`: the **specification**, an ordinary function on the values of the model (`R`, `Int`, `Bool`, NumLean's
  small tensors), for every model;
* `impl`: the **implementation**, statements of the IR that compute the result from the arguments. The arguments
  are locals of the caller, and so is the destination: `impl xs d` is a statement that writes the result into `d`;
* `correct`: running `impl xs d` **sets `d` to `spec` of the values of the arguments and changes nothing else**, in
  every model.

A call is therefore ordinary IR: the caller binds every argument to a local (so an argument is computed once),
declares the destination, and runs the statement. Nothing about functions is in the IR, the integer analysis or
the printers; a proof about a kernel that calls `f` rewrites with `f.correct` and never looks at the
implementation. The implementation may use anything a kernel may: mutable locals, loops, branches.

**Static parameters.** A kernel function may depend on Lean values that are known when the kernel is built: a
dimension, a stencil, a polynomial degree. Such a function is a *family* `{n : Nat} → KFun …`: the implementation is
built for every `n` (the determinant expands along a row, a sum is unrolled), while the specification and the proof
are stated **once, for every `n`**. Nothing in the language is dynamic in the dimension: the types carry the shapes.

`kernel_fn` (`Notation/Syntax.lean`) declares a kernel function with its implementation in the kernel notation; the
library (`matmul`, `matvec`, `transpose`, `outer`, `eye`, `det`, `inv`) is in `Lib/LinAlg.lean`.

The theorems are in `IR/KFunLemmas.lean` (`EArgs.Lemmas.ofFn_toFn`, `Prim.Lemmas.eval_call`). Proof obligation
kept here: `Vars.Lemmas.eval_exprs`, which `KFun.ofExpr` needs for its field `correct`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- One expression per argument type: a nested tuple, as `Env`. -/
@[reducible] def EArgs (S : Sig) (Γ : List Ty) : List Ty → Type 2
  | [] => PUnit
  | τ :: ts => Expr S Γ τ × EArgs S Γ ts

/-- The values of the arguments. -/
def EArgs.eval {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}
    {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) : {ts : List Ty} → EArgs S Γ ts → Env R ts
  | [], _ => ()
  | _ :: _, xs => (xs.1.eval c ρ, EArgs.eval c ρ xs.2)

/-- The arguments by position. -/
def EArgs.toFn {S : Sig} {Γ : List Ty} : {ts : List Ty} → EArgs S Γ ts → (i : Fin ts.length) → Expr S Γ (ts.get i)
  | [], _, i => i.elim0
  | _ :: _, xs, ⟨0, _⟩ => xs.1
  | _ :: _, xs, ⟨i + 1, h⟩ => EArgs.toFn xs.2 ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- A **primitive**: a name, its meaning in every model, and the tag by which a backend prints it. It has no
implementation in the language. -/
structure Prim (args : List Ty) (ret : Ty) where
  name : String
  tag : String
  spec : {R : Type} → [ROps R] → {Rt : {r : Rank} → Shape r → Type} → [SmallTensorOps R Rt] →
    Env R args → ret.denote R
  /-- For an `int` result: its range from the ranges of the arguments (`none`: unknown, and a launch that uses
  the result runs the semantics). The backend's code must be exact whenever the arguments and this range fit its
  integers. -/
  range : ((i : Fin args.length) → Option Range.Itv) → Option Range.Itv := fun _ => none
  /-- The range rule is sound for `spec`: the proof obligation of an integer primitive. -/
  range_sound : ∀ {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    (v : (i : Fin args.length) → (args.get i).denote R) (rs : (i : Fin args.length) → Option Range.Itv),
    (∀ i, Range.InR (args.get i) (rs i) (v i)) → Range.InR ret (range rs) (spec (Env.ofFn args v)) := by
      intros; exact Range.Lemmas.InR.none _ _

/-- The call of a primitive. -/
def Prim.call {args : List Ty} {ret : Ty} (f : Prim args ret) {S : Sig} {Γ : List Ty} (xs : EArgs S Γ args) :
    Expr S Γ ret :=
  .call { name := f.name, spec := f.spec, prim := some f.tag, range := f.range, range_sound := f.range_sound }
    xs.toFn

/-- One local per argument type: a nested tuple, as `Env`. -/
@[reducible] def Vars (Γ : List Ty) : List Ty → Type
  | [] => Unit
  | τ :: ts => Var Γ τ × Vars Γ ts

/-- The values of the locals. -/
def Vars.vals {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {Γ : List Ty} (ρ : Env R Γ) :
    {ts : List Ty} → Vars Γ ts → Env R ts
  | [], _ => ()
  | _ :: _, xs => (ρ.get xs.1, Vars.vals ρ xs.2)

/-- The locals as expressions. -/
def Vars.exprs {S : Sig} {Γ : List Ty} : {ts : List Ty} → Vars Γ ts → EArgs S Γ ts
  | [], _ => ⟨⟩
  | _ :: _, xs => (.var xs.1, Vars.exprs xs.2)

/-- Proof obligation of `KFun.ofExpr`: the variables as expressions evaluate to their values. -/
theorem Vars.Lemmas.eval_exprs {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}
    {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) : {ts : List Ty} → (xs : Vars Γ ts) →
    (xs.exprs (S := S)).eval c ρ = xs.vals ρ
  | [], _ => rfl
  | _ :: _, xs => by
    show (_, _) = (_, _)
    congr 1
    exact Vars.Lemmas.eval_exprs c ρ xs.2

/-- A kernel function: its specification on the values of every model, its implementation as statements that
write the result into a local of the caller, and the proof that the implementation does exactly that. -/
structure KFun (args : List Ty) (ret : Ty) where
  name : String
  spec : {R : Type} → [ROps R] → {Rt : {r : Rank} → Shape r → Type} → [SmallTensorOps R Rt] →
    Env R args → ret.denote R
  impl : {S : Sig} → {Γ : List Ty} → Vars Γ args → Var Γ ret → Stmt S Γ
  correct : ∀ {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}
    {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (xs : Vars Γ args) (d : Var Γ ret),
    (impl (S := S) xs d).eval c ρ = ρ.set d (spec (xs.vals ρ))

namespace KFun

/-- A kernel function whose implementation is one expression of its arguments. -/
def ofExpr {args : List Ty} {ret : Ty} (name : String)
    (spec : {R : Type} → [ROps R] → {Rt : {r : Rank} → Shape r → Type} → [SmallTensorOps R Rt] →
      Env R args → ret.denote R)
    (e : {S : Sig} → {Γ : List Ty} → EArgs S Γ args → Expr S Γ ret)
    (h : ∀ {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}
      {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (xs : EArgs S Γ args), (e xs).eval c ρ = spec (xs.eval c ρ)) :
    KFun args ret where
  name := name
  spec := spec
  impl xs d := .assign d (e xs.exprs)
  correct c ρ xs d := by
    show ρ.set d ((e xs.exprs).eval c ρ) = _
    rw [h, Vars.Lemmas.eval_exprs]

end KFun

end NumLean.KernelLang
