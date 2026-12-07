/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Eval
public import NumLean.Kernel.IR.EvalLemmas

/-!
# The core names of the kernel language that have no counterpart in NumLean

These definitions exist for hover in the editor and are not a second semantics: the meaning of a kernel is
`Expr.eval` (`IR/Eval.lean`). Most core names are operations of NumLean and the editor leads there (`sqrt` to
`ROps.sqrt`, `dot` to `SmallTensor.dot`, …). The others have their definition here, with the signature they have
in the semantics: the editor shows it when the name is hovered, and a theorem states that the IR of the name
evaluates to it.

* `gid`, `len`, `real`, `select`, `vec`;
* the componentwise forms of the real functions on small arrays (`sqrtVec`, …, `minVec`, `maxVec`);
* `min` and `max` on integers (`minInt`, `maxInt`).

The library functions (`matmul`, `det`, …) are kernel functions: `Lib/LinAlg.lean`.

The theorems (the IR of every built-in evaluates to its definition, `Expr.Lemmas.eval_sqrtVec`, …) are in
`IR/BuiltinLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Builtin

variable {S : Sig} {n m p : Nat}

/-- `gid`: the index of the work item, which is the index of the output element it computes. -/
def gid (c : Ctx R S) : Int := c.gid

/-- `len(x)`: the number of elements of the input buffer `x`. -/
def len {τ : Ty} (x : BufView R τ) : Int := x.size

/-- `sqrt(v)`: the square root of every component. -/
def sqrtVec {r : Rank} {s : Shape r} (v : SmallTensor R s) : SmallTensor R s := vmap ROps.sqrt v
/-- `exp(v)`: the exponential of every component. -/
def expVec {r : Rank} {s : Shape r} (v : SmallTensor R s) : SmallTensor R s := vmap ROps.exp v
/-- `log(v)`: the natural logarithm of every component. -/
def logVec {r : Rank} {s : Shape r} (v : SmallTensor R s) : SmallTensor R s := vmap ROps.log v
/-- `sin(v)`: the sine of every component. -/
def sinVec {r : Rank} {s : Shape r} (v : SmallTensor R s) : SmallTensor R s := vmap ROps.sin v
/-- `cos(v)`: the cosine of every component. -/
def cosVec {r : Rank} {s : Shape r} (v : SmallTensor R s) : SmallTensor R s := vmap ROps.cos v
/-- `abs(v)`: the absolute value of every component. -/
def absVec {r : Rank} {s : Shape r} (v : SmallTensor R s) : SmallTensor R s := vmap ROps.abs v

/-- `min(i, j)`: the minimum of two integers. -/
def minInt (i j : Int) : Int := if j < i then j else i
/-- `max(i, j)`: the maximum of two integers. -/
def maxInt (i j : Int) : Int := if i < j then j else i
/-- `min(u, v)`: the minimum of every pair of components. -/
def minVec {r : Rank} {s : Shape r} (u v : SmallTensor R s) : SmallTensor R s := vzip ROps.min u v
/-- `max(u, v)`: the maximum of every pair of components. -/
def maxVec {r : Rank} {s : Shape r} (u v : SmallTensor R s) : SmallTensor R s := vzip ROps.max u v

/-- `real(i)`: the integer `i` as a real. -/
def real (i : Int) : R := intToReal i

/-- `select(c, a, b)`: `a` if `c`, else `b`; both are evaluated. -/
def select {α : Type} (c : Bool) (a b : α) : α := bif c then a else b

/-- `vec(a, b, …)` and `[[a, b], [c, d]]`: the small array with the given components, in row-major order. -/
def vec {r : Rank} {s : Shape r} (comps : Fin s.numel → R) : SmallTensor R s := SmallTensor.ofFlat comps

end Builtin

end NumLean.KernelLang
