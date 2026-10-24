module

public import NumLean.Data.STensor.GetElem

/-!
# Componentwise operations on `STensor`

`0`, `+`, `-`, `-x` and `a • x` on `STensor R s`, generic in the family `[STensorOps R Rs]` and
written once on the wrappers `STensor.get` and `STensor.ofFn`: no operation is a field of the
class. Each instance is `ofFn` of the scalar operation per component, and the component laws
`get_zero`, `get_add`, `get_sub`, `get_neg`, `get_smul` are `@[simp]`; the `getElem` forms are plain
theorems for `rw`, since simp already rewrites `x[i]` to `x.get i` (`getElem_eq_get`). They follow
from `get_ofFn`, so they hold for floats too.

The instances are declared on `STensor R s`, a plain `def`: they are keyed on `STensor` and found at
a variable shape, and at `ℝ` (where `STensor ℝ s` unfolds to `FinHTuple s → ℝ`) they win over
Mathlib's `Pi` instances for terms of type `STensor ℝ s`.

Constants and broadcasts go through `STensor.const` (the `const` field of `STensorOps`), never
through `ofFn fun _ => c`: the generated `T….ofFn` marks every application of the component function
`inline`, and the compiler rejects the marker once the function is a constant or a parameter
("`inline` applied to non-local declaration / to parameters is invalid"). So `ofFn fun _ => c`
written by hand at a covered shape is unsupported (it does not compile); use `const c`. `Zero` is
`const 0`; every other instance here has a component function that depends on `get`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace STensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {r : Rank} {s : Shape r}

instance instZero [Zero R] : Zero (STensor R s) where
  zero := const 0

instance instAdd [Add R] : Add (STensor R s) where
  add x y := ofFn fun i => x.get i + y.get i

instance instSub [Sub R] : Sub (STensor R s) where
  sub x y := ofFn fun i => x.get i - y.get i

instance instNeg [Neg R] : Neg (STensor R s) where
  neg x := ofFn fun i => -x.get i

instance instSMul [Mul R] : SMul R (STensor R s) where
  smul a x := ofFn fun i => a * x.get i

section Laws

@[simp] theorem get_zero [Zero R] (i : FinHTuple s) : (0 : STensor R s).get i = 0 :=
  get_const _ _

@[simp] theorem get_add [Add R] (x y : STensor R s) (i : FinHTuple s) :
    (x + y).get i = x.get i + y.get i := get_ofFn _ _

@[simp] theorem get_sub [Sub R] (x y : STensor R s) (i : FinHTuple s) :
    (x - y).get i = x.get i - y.get i := get_ofFn _ _

@[simp] theorem get_neg [Neg R] (x : STensor R s) (i : FinHTuple s) : (-x).get i = -x.get i :=
  get_ofFn _ _

@[simp] theorem get_smul [Mul R] (a : R) (x : STensor R s) (i : FinHTuple s) :
    (a • x).get i = a * x.get i := get_ofFn _ _

theorem getElem_zero [Zero R] (i : FinHTuple s) : (0 : STensor R s)[i] = 0 :=
  get_zero i

theorem getElem_add [Add R] (x y : STensor R s) (i : FinHTuple s) :
    (x + y)[i] = x[i] + y[i] := get_add x y i

theorem getElem_sub [Sub R] (x y : STensor R s) (i : FinHTuple s) :
    (x - y)[i] = x[i] - y[i] := get_sub x y i

theorem getElem_neg [Neg R] (x : STensor R s) (i : FinHTuple s) : (-x)[i] = -x[i] :=
  get_neg x i

theorem getElem_smul [Mul R] (a : R) (x : STensor R s) (i : FinHTuple s) :
    (a • x)[i] = a * x[i] := get_smul a x i

end Laws

end STensor

end NumLean
