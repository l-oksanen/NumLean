module

public import NumLean.Data.STensor.GetElem
public import NumLean.Data.STensor.HasFlatRepr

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

`STensor.set x i v` replaces one component. Its index test compares the row-major offsets
(`flatIndex`, `HasFlatRepr.lean`), so it folds at literal indices: `set` at a literal index and a
parameter value is one constructor, with the other components read from `x`; it compiles although
the generated `T….ofFn` marks the component function `inline` (checked in `Tests/STensorSet.lean`).
Its laws `get_set`, `get_set_self`, `get_set_of_ne` hold for floats.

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

/-! ### Functional update -/

/-- `x` with its component at `i` replaced by `v`. The index test compares the row-major offsets
`flatIndex j = flatIndex i` on `Fin s.numel`: the offset is non-recursive at ranks 1 and 2, so at
literal indices the test folds and `set` is one constructor; the derived `DecidableEq` of `HTuple`
is recursive and never inlined. -/
@[inline] def set (x : STensor R s) (i : FinHTuple s) (v : R) : STensor R s :=
  ofFn fun j => if flatIndex j = flatIndex i then v else x.get j

theorem flatIndex_eq_iff (i j : FinHTuple s) : flatIndex j = flatIndex i ↔ j = i :=
  ⟨fun h => by simpa using congrArg unflatten h, fun h => h ▸ rfl⟩

/-- The component `j` of `x.set i v` is `v` if `j = i` and the component `j` of `x` otherwise.
`FinHTuple s` has no global `DecidableEq` (`set` does not need one), so the test uses any
instance. -/
theorem get_set [DecidableEq (FinHTuple s)] (x : STensor R s) (i j : FinHTuple s) (v : R) :
    (x.set i v).get j = if j = i then v else x.get j := by
  by_cases h : j = i
  · simp [set, h]
  · simp [set, h, mt (flatIndex_eq_iff i j).1]

@[simp] theorem get_set_self (x : STensor R s) (i : FinHTuple s) (v : R) :
    (x.set i v).get i = v := by
  simp [set]

@[simp] theorem get_set_of_ne (x : STensor R s) {i j : FinHTuple s} (h : j ≠ i) (v : R) :
    (x.set i v).get j = x.get j := by
  simp [set, mt (flatIndex_eq_iff i j).1 h]

end STensor

end NumLean
