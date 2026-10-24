module

public import NumLean.Data.STensor.GetElem

/-!
# Componentwise operations on `STensor`

`0`, `+`, `-`, `-x` and `a • x` on `STensor R s`, generic in the family `[STensorOps R Rs]` and
written once on the wrappers `STensor.get` and `STensor.ofFn`: no operation is a field of the
class. Each instance is `ofFn` of the scalar operation per component, and the component laws
`get_zero`, `get_add`, `get_sub`, `get_neg`, `get_smul` (and the `getElem` forms) are `@[simp]`;
they follow from `get_ofFn`, so they hold for floats too.

The instances are declared on `STensor R s`, a plain `def`: they are keyed on `STensor` and found at
a variable shape, and at `ℝ` (where `STensor ℝ s` unfolds to `FinHTuple s → ℝ`) they win over
Mathlib's `Pi` instances for terms of type `STensor ℝ s`.

Limitation: the generated `T….ofFn` marks every application of the component function `inline`, and
the compiler rejects the mark when the function is trivial and has been reduced to a constant or a
parameter first ("`inline` applied to non-local declaration / to parameters is invalid"). So `0`
and any `ofFn fun _ => c` do not compile at the covered shapes of a family (`Tests/STensorOps.lean`
checks `0` at a packed shape); every other instance here has
the component function depend on `get`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace STensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {r : Rank} {s : Shape r}

instance instZero [Zero R] : Zero (STensor R s) where
  zero := ofFn fun _ => 0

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
  get_ofFn _ _

@[simp] theorem get_add [Add R] (x y : STensor R s) (i : FinHTuple s) :
    (x + y).get i = x.get i + y.get i := get_ofFn _ _

@[simp] theorem get_sub [Sub R] (x y : STensor R s) (i : FinHTuple s) :
    (x - y).get i = x.get i - y.get i := get_ofFn _ _

@[simp] theorem get_neg [Neg R] (x : STensor R s) (i : FinHTuple s) : (-x).get i = -x.get i :=
  get_ofFn _ _

@[simp] theorem get_smul [Mul R] (a : R) (x : STensor R s) (i : FinHTuple s) :
    (a • x).get i = a * x.get i := get_ofFn _ _

@[simp] theorem getElem_zero [Zero R] (i : FinHTuple s) : (0 : STensor R s)[i] = 0 :=
  get_zero i

@[simp] theorem getElem_add [Add R] (x y : STensor R s) (i : FinHTuple s) :
    (x + y)[i] = x[i] + y[i] := get_add x y i

@[simp] theorem getElem_sub [Sub R] (x y : STensor R s) (i : FinHTuple s) :
    (x - y)[i] = x[i] - y[i] := get_sub x y i

@[simp] theorem getElem_neg [Neg R] (x : STensor R s) (i : FinHTuple s) : (-x)[i] = -x[i] :=
  get_neg x i

@[simp] theorem getElem_smul [Mul R] (a : R) (x : STensor R s) (i : FinHTuple s) :
    (a • x)[i] = a * x[i] := get_smul a x i

end Laws

end STensor

end NumLean
