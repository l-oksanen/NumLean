/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.OfFn.Internal.Host
public meta import NumLean.Kernel.OfFn.Internal.Host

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
* folds `Fin.foldl n (fun acc i => …) init` of scalars (loops, nested, with `let`s in their bodies), also behind
  definitions (`sum n f`), and the equations tagged `@[kernel_rewrite]`;
* small tensors of literal shapes (`SmallTensor R s`, `R^⟦3⟧`, `R^⟦2, 2⟧`), kept as their components: `⊞`,
  `const`, `+ - •`, unary `-`, `dot` (up to 16 components), `if`, components `x[k]` at literal indices, `let`s
  (one local `real[s]` of the kernel); `cross₃` and other definitions are unfolded;
* a subterm that does not mention the index of the work item, nor a `let` of the body, is **closed**: it is
  computed by the caller, once, and is a parameter of the kernel (a scalar or an integer);
* any other definition is unfolded.

The index type `J` of the launch is `Fin n` or a product of them (its axes are the axes of the launch). The
elements are scalars, or small tensors of a literal shape (`KernelElem`, a kernel of `real[s]`).

The user's definitions in the body are inlined first (`prepare`), so that their `let`s are shared by the kernel.

**Compiled code.** When the scalar is `Float32` or `Float64` and the term is part of a declaration `d`, the kernel
is declared as the constant `d.ofFnK_<i>` and compiled to C by `@[kernel_extern]`
(`Kernel/Host/Extern/Attr.lean`); the field `result` of the `OfFnKernel` is the launch of its compiled code, so
`Tensor.ofFnK` runs the C. The kernel does not depend on the
values the body captures (they are its parameters and buffers), so one compiled kernel serves every call.

The translator is in `Kernel/OfFn/Internal/Meta.lean`, its step lemmas in `Kernel/OfFn/Internal/Rules.lean`, the
launch of the compiled code and the tactic in `Kernel/OfFn/Internal/Host.lean`.
-/

public section

namespace NumLean.KernelLang

open Lean Meta Elab Lean.Elab.Tactic

@[tactic compileOfFn] meta def evalCompileOfFn : Tactic := fun _ => Compile.evalOfFn

end NumLean.KernelLang
