module

public import NumLean.Kernel.OfFn
public import NumLean.Kernel.Compile.Internal.Meta
public meta import NumLean.Kernel.Compile.Internal.Meta
public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr

/-!
# The `compile_ofFn` tactic

`compile_ofFn` proves `OfFnKernel R f` (`Kernel/OfFn.lean`): it translates the body of `f : J → R` to the IR of a
per-element kernel, collects what the body captures as the parameters and the input buffers of the kernel, and
proves that the work item `j` of a launch over the axes of `J` computes `f j`. It is the default argument of
`Tensor.ofFnK`.

**What the body may use** (anything else is an error that names the term):

* `let x := v; b` with `v` a scalar: a local of the kernel. A `let` of another type is substituted;
* on scalars: `+ - * /`, unary `-`, `ROps.exp`, `log`, `sqrt`, `sin`, `cos`, `abs`, `min`, `max`, numeric
  literals, `if c then a else b` and `if h : c then a else b` (both branches are computed);
* reads `x[t]` of a captured tensor of scalars `x : Tensor R I` over any index type: a load at the flat position of
  `t`;
* on indices: the index of the work item, pairs `(a, b)` and their projections `.1`, `.2` (the components of the
  work item are its indices along the axes of the launch: no division), `Fin.val`, `Fin.succ`, `Fin.castSucc`,
  `⟨n, h⟩`, `if`;
* on natural numbers: `+ - * / %` (truncated subtraction), literals, `if`;
* conditions: `< ≤ =` on natural numbers and on `Fin n`, `< ≤` on scalars, `¬ ∧ ∨`;
* a subterm that does not mention the index of the work item, nor a `let` of the body, is **closed**: it is
  computed by the caller, once, and is a parameter of the kernel (a scalar or an integer);
* any other definition is unfolded.

The index type `J` of the launch is `Fin n` or a product of them (its axes are the axes of the launch).

**Compiled code.** When the scalar is `Float32` or `Float64` and the term is part of a declaration `d`, the kernel
is declared as the constant `d.ofFnK_<i>` and compiled to C by `@[kernel_extern]` (`Kernel/Host/Attr.lean`); the
field `host` of the result is its compiled code, so `Tensor.ofFnK` runs the C. The kernel does not depend on the
values the body captures (they are its parameters and buffers), so one compiled kernel serves every call.

The translator is in `Kernel/Compile/Internal/Meta.lean`, its step lemmas in `Kernel/Compile/Internal/Rules.lean`.
-/

public section

namespace NumLean.KernelLang

open Lean Meta Elab Lean.Elab.Tactic

/-- At `Float32` or `Float64`, in a declaration: the kernel as a constant compiled by `@[kernel_extern]`, and its
compiled code. -/
meta def Compile.hostCode? (R kernel : Lean.Expr) : TermElabM (Option (Lean.Expr × Lean.Expr)) := do
  let R ← whnfR R
  let some tag := (if R.isConstOf ``Float then some "64" else if R.isConstOf ``Float32 then some "32" else none)
    | return none
  let some decl ← Term.getDeclName? | return none
  -- the text that `@[kernel_extern]` generates names the constant: never a private name
  let decl := privateToUserName decl
  let env ← getEnv
  let mut i := 1
  while env.contains (decl ++ Name.mkSimple s!"ofFnK_{i}") do i := i + 1
  let name := decl ++ Name.mkSimple s!"ofFnK_{i}"
  let type := mkApp (mkConst ``ElemKernel) (mkConst ``Ty.real)
  -- exported with their bodies, as `@[kernel_extern]` needs, whatever the visibility of the declaration
  withExporting do
    addAndCompile (Declaration.defnDecl (mkDefinitionValEx name [] type kernel (.regular 0) .safe [name]))
    Host.Attr.addKernelExtern name {}
  return some (mkConst name, mkConst (name ++ Name.mkSimple s!"host{tag}"))

@[tactic compileOfFn] meta def evalCompileOfFn : Tactic := fun _ => do
  let goal ← getMainGoal
  let r ← Compile.compileOfFn goal
  let R := r.args[0]!
  let (kernel, host) ← match ← Compile.hostCode? R r.kernel with
    | some (k, c) => pure (k, ← mkAppM ``Option.some #[c])
    | none => do
      let ty ← mkAppOptM ``Host.Code #[← mkAppM ``ElemKernel.toKernel #[r.kernel], R, none, none, none, none, none]
      pure (r.kernel, ← mkAppOptM ``Option.none #[ty])
  goal.assign (mkAppN (mkConst ``OfFnKernel.mk) (r.args ++ #[kernel, r.params, r.ins, r.evalAtEq, host]))
  replaceMainGoal []

end NumLean.KernelLang
