module

public import NumLean.SmallTensor.GetElemLemmas
public import NumLean.SmallTensor.Internal.HasFlatRepr

/-!
# Componentwise operations on `SmallTensor`

`0`, `+`, `-`, `-x` and `a • x` on `SmallTensor R s`, generic in the family `[SmallTensorOps R Rs]` and
written once on the wrappers `SmallTensor.get` and `SmallTensor.ofFn`: no operation is a field of the
class. Each instance is `ofFn` of the scalar operation per component, and the component laws are
`@[simp]` in the normal form `x[i]` (`GetElem.lean`): `getElem_zero`, `getElem_add`, `getElem_sub`,
`getElem_neg`, `getElem_smul` at a multi-index `FinHTuple s`, and their `Nat` forms at ranks 1 and 2
(`getElem_add_nat`: `(x + y)[i] = x[i] + y[i]`, `getElem_add_nat₂`:
`(x + y)[i, j] = x[i, j] + y[i, j]`, …). They follow from `SmallTensorOps.get_ofFn`, so they hold for
floats too.

The instances are declared on `SmallTensor R s`, a plain `def`: they are keyed on `SmallTensor` and found at
a variable shape, and at `ℝ` (where `SmallTensor ℝ s` unfolds to `FinHTuple s → ℝ`) they win over
Mathlib's `Pi` instances for terms of type `SmallTensor ℝ s`.

`SmallTensor.set x i v` replaces one component. Its index test compares the row-major offsets
(`flatIndex`, `HasFlatRepr.lean`), so it folds at literal indices: `set` at a literal index and a
parameter value is one constructor, with the other components read from `x`; it compiles although
the generated `T….ofFn` marks the component function `inline` (checked in `Tests/SmallTensor/Set.lean`).
Its laws hold for floats: `getElem_set` (`(x.set i v)[j] = if j = i then v else x[j]`, for any
`DecidableEq (FinHTuple s)`), the `@[simp]` `getElem_set_self`, `getElem_set_of_ne`, and the `Nat`
forms `getElem_set_ix1`, `getElem_set_ix2` (`(x.set (ix2 i j) v)[k, l]` is `v` if `k = i ∧ l = j`
and `x[k, l]` otherwise).

Constants and broadcasts go through `SmallTensor.const` (the `const` field of `SmallTensorOps`), never
through `ofFn fun _ => c`: the generated `T….ofFn` marks every application of the component function
`inline`, and the compiler rejects the marker once the function is a constant or a parameter
("`inline` applied to non-local declaration / to parameters is invalid"). So `ofFn fun _ => c`
written by hand at a covered shape is unsupported (it does not compile); use `const c`. `Zero` is
`const 0`; every other instance here has a component function that depends on `get`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}

instance instZero [Zero R] : Zero (SmallTensor R s) where
  zero := const 0

instance instInhabited [Zero R] : Inhabited (SmallTensor R s) := ⟨0⟩

instance instAdd [Add R] : Add (SmallTensor R s) where
  add x y := ofFn fun i => x.get i + y.get i

instance instSub [Sub R] : Sub (SmallTensor R s) where
  sub x y := ofFn fun i => x.get i - y.get i

instance instNeg [Neg R] : Neg (SmallTensor R s) where
  neg x := ofFn fun i => -x.get i

instance instSMul [Mul R] : SMul R (SmallTensor R s) where
  smul a x := ofFn fun i => a * x.get i

section Laws

@[simp] theorem getElem_zero [Zero R] (i : FinHTuple s) : (0 : SmallTensor R s)[i] = 0 :=
  SmallTensorOps.get_const _ _

@[simp] theorem getElem_add [Add R] (x y : SmallTensor R s) (i : FinHTuple s) :
    (x + y)[i] = x[i] + y[i] := SmallTensorOps.get_ofFn _ _

@[simp] theorem getElem_sub [Sub R] (x y : SmallTensor R s) (i : FinHTuple s) :
    (x - y)[i] = x[i] - y[i] := SmallTensorOps.get_ofFn _ _

@[simp] theorem getElem_neg [Neg R] (x : SmallTensor R s) (i : FinHTuple s) : (-x)[i] = -x[i] :=
  SmallTensorOps.get_ofFn _ _

@[simp] theorem getElem_smul [Mul R] (a : R) (x : SmallTensor R s) (i : FinHTuple s) :
    (a • x)[i] = a * x[i] := SmallTensorOps.get_ofFn _ _

section Nat

variable {m n : Nat}

@[simp] theorem getElem_zero_nat [Zero R] (i : ℕ) (hi : i < n) : (0 : SmallTensor R h(n))[i] = 0 :=
  getElem_zero _

@[simp] theorem getElem_add_nat [Add R] (x y : SmallTensor R h(n)) (i : ℕ) (hi : i < n) :
    (x + y)[i] = x[i] + y[i] := getElem_add x y _

@[simp] theorem getElem_sub_nat [Sub R] (x y : SmallTensor R h(n)) (i : ℕ) (hi : i < n) :
    (x - y)[i] = x[i] - y[i] := getElem_sub x y _

@[simp] theorem getElem_neg_nat [Neg R] (x : SmallTensor R h(n)) (i : ℕ) (hi : i < n) :
    (-x)[i] = -x[i] := getElem_neg x _

@[simp] theorem getElem_smul_nat [Mul R] (a : R) (x : SmallTensor R h(n)) (i : ℕ) (hi : i < n) :
    (a • x)[i] = a * x[i] := getElem_smul a x _

@[simp] theorem getElem_zero_nat₂ [Zero R] (i j : ℕ) (hi : i < m) (hj : j < n) :
    (0 : SmallTensor R h(m, n))[i, j] = 0 :=
  getElem_zero _

@[simp] theorem getElem_add_nat₂ [Add R] (x y : SmallTensor R h(m, n)) (i j : ℕ) (hi : i < m)
    (hj : j < n) : (x + y)[i, j] = x[i, j] + y[i, j] := getElem_add x y _

@[simp] theorem getElem_sub_nat₂ [Sub R] (x y : SmallTensor R h(m, n)) (i j : ℕ) (hi : i < m)
    (hj : j < n) : (x - y)[i, j] = x[i, j] - y[i, j] := getElem_sub x y _

@[simp] theorem getElem_neg_nat₂ [Neg R] (x : SmallTensor R h(m, n)) (i j : ℕ) (hi : i < m)
    (hj : j < n) : (-x)[i, j] = -x[i, j] := getElem_neg x _

@[simp] theorem getElem_smul_nat₂ [Mul R] (a : R) (x : SmallTensor R h(m, n)) (i j : ℕ) (hi : i < m)
    (hj : j < n) : (a • x)[i, j] = a * x[i, j] := getElem_smul a x _

end Nat

end Laws

/-! ### Functional update -/

/-- `x` with its component at `i` replaced by `v`. The index test compares the row-major offsets
`flatIndex j = flatIndex i` on `Fin s.numel`: the offset is non-recursive at ranks 1 and 2, so at
literal indices the test folds and `set` is one constructor; the derived `DecidableEq` of `HTuple`
is recursive and never inlined. -/
@[inline] def set (x : SmallTensor R s) (i : FinHTuple s) (v : R) : SmallTensor R s :=
  ofFn fun j => if flatIndex j = flatIndex i then v else x.get j

theorem flatIndex_eq_iff (i j : FinHTuple s) : flatIndex j = flatIndex i ↔ j = i :=
  ⟨fun h => by simpa using congrArg unflatten h, fun h => h ▸ rfl⟩

/-- The component `j` of `x.set i v` is `v` if `j = i` and the component `j` of `x` otherwise.
`FinHTuple s` has no global `DecidableEq` (`set` does not need one), so the test uses any
instance. -/
theorem getElem_set [DecidableEq (FinHTuple s)] (x : SmallTensor R s) (i j : FinHTuple s) (v : R) :
    (x.set i v)[j] = if j = i then v else x[j] := by
  by_cases h : j = i
  · simp [set, h]
  · simp [set, h, mt (flatIndex_eq_iff i j).1]

@[simp] theorem getElem_set_self (x : SmallTensor R s) (i : FinHTuple s) (v : R) :
    (x.set i v)[i] = v := by
  simp [set]

@[simp] theorem getElem_set_of_ne (x : SmallTensor R s) {i j : FinHTuple s} (h : j ≠ i) (v : R) :
    (x.set i v)[j] = x[j] := by
  simp [set, mt (flatIndex_eq_iff i j).1 h]

section SetIx

variable {m n : Nat}

@[simp] theorem getElem_set_ix1 (x : SmallTensor R h(n)) (i : Fin n) (j : ℕ) (hj : j < n)
    (v : R) : (x.set (ix1 i) v)[j] = if j = (i : ℕ) then v else x[j] := by
  by_cases h : j = (i : ℕ)
  · subst h
    simp only [↓reduceIte]
    exact getElem_set_self x (ix1 i) v
  · simp only [h, ↓reduceIte]
    refine getElem_set_of_ne x (j := ix1 ⟨j, hj⟩) (fun he => h ?_) v
    simpa [FinHTuple.ext_iff, ix1] using he

@[simp] theorem getElem_set_ix2 (x : SmallTensor R h(m, n)) (i : Fin m) (j : Fin n)
    (k l : ℕ) (hk : k < m) (hl : l < n) (v : R) :
    (x.set (ix2 i j) v)[k, l] = if k = (i : ℕ) ∧ l = (j : ℕ) then v else x[k, l] := by
  by_cases h : k = (i : ℕ) ∧ l = (j : ℕ)
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ↓reduceIte]
    exact getElem_set_self x (ix2 i j) v
  · simp only [h, ↓reduceIte]
    refine getElem_set_of_ne x (j := ix2 ⟨k, hk⟩ ⟨l, hl⟩) (fun he => h ?_) v
    simpa [FinHTuple.ext_iff, ix2, ix1, FinHTuple.prod] using he

end SetIx

end SmallTensor

end NumLean
