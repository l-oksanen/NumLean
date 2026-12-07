/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.Operations
public import NumLean.SmallTensor.BasicLemmas
public import NumLean.SmallTensor.Scalars

/-!
# Lemmas of the componentwise operations

The theorems about `SmallTensor/Operations.lean`, in the namespace `NumLean.SmallTensor.Lemmas`: the entry
laws `getElem_zero`, `getElem_add`, `getElem_sub`, `getElem_neg`, `getElem_smul`, `getElem_set`,
`getElem_min`, `getElem_max`, `getElem_abs`, `getElem_map`, `getElem_toReal` (with their `Nat`-index
forms), `toReal_real`, and `getComp_eq_getElem` (the flat components).
-/

@[expose] public section

open NumLean.SmallTensor.Lemmas

namespace NumLean

open Tensor

/-! ## The componentwise operations -/

section Ops

open Tensor FinHTuple

namespace SmallTensor.Lemmas

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}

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

@[simp] theorem getElem_zero_nat [Zero R] (i : ℕ) (hi : i < n) : (0 : R^⟦n⟧)[i] = 0 :=
  getElem_zero _

@[simp] theorem getElem_add_nat [Add R] (x y : R^⟦n⟧) (i : ℕ) (hi : i < n) :
    (x + y)[i] = x[i] + y[i] := getElem_add x y _

@[simp] theorem getElem_sub_nat [Sub R] (x y : R^⟦n⟧) (i : ℕ) (hi : i < n) :
    (x - y)[i] = x[i] - y[i] := getElem_sub x y _

@[simp] theorem getElem_neg_nat [Neg R] (x : R^⟦n⟧) (i : ℕ) (hi : i < n) :
    (-x)[i] = -x[i] := getElem_neg x _

@[simp] theorem getElem_smul_nat [Mul R] (a : R) (x : R^⟦n⟧) (i : ℕ) (hi : i < n) :
    (a • x)[i] = a * x[i] := getElem_smul a x _

@[simp] theorem getElem_zero_nat₂ [Zero R] (i j : ℕ) (hi : i < m) (hj : j < n) :
    (0 : R^⟦m, n⟧)[i, j] = 0 :=
  getElem_zero _

@[simp] theorem getElem_add_nat₂ [Add R] (x y : R^⟦m, n⟧) (i j : ℕ) (hi : i < m)
    (hj : j < n) : (x + y)[i, j] = x[i, j] + y[i, j] := getElem_add x y _

@[simp] theorem getElem_sub_nat₂ [Sub R] (x y : R^⟦m, n⟧) (i j : ℕ) (hi : i < m)
    (hj : j < n) : (x - y)[i, j] = x[i, j] - y[i, j] := getElem_sub x y _

@[simp] theorem getElem_neg_nat₂ [Neg R] (x : R^⟦m, n⟧) (i j : ℕ) (hi : i < m)
    (hj : j < n) : (-x)[i, j] = -x[i, j] := getElem_neg x _

@[simp] theorem getElem_smul_nat₂ [Mul R] (a : R) (x : R^⟦m, n⟧) (i j : ℕ) (hi : i < m)
    (hj : j < n) : (a • x)[i, j] = a * x[i, j] := getElem_smul a x _

end Nat

end Laws

/-! ### Functional update -/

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

@[simp] theorem getElem_set_ix1 (x : R^⟦n⟧) (i : Fin n) (j : ℕ) (hj : j < n)
    (v : R) : (x.set (ix1 i) v)[j] = if j = (i : ℕ) then v else x[j] := by
  by_cases h : j = (i : ℕ)
  · subst h
    simp only [↓reduceIte]
    exact getElem_set_self x (ix1 i) v
  · simp only [h, ↓reduceIte]
    refine getElem_set_of_ne x (j := ix1 ⟨j, hj⟩) (fun he => h ?_) v
    simpa [FinHTuple.Lemmas.ext_iff, ix1] using he

@[simp] theorem getElem_set_ix2 (x : R^⟦m, n⟧) (i : Fin m) (j : Fin n)
    (k l : ℕ) (hk : k < m) (hl : l < n) (v : R) :
    (x.set (ix2 i j) v)[k, l] = if k = (i : ℕ) ∧ l = (j : ℕ) then v else x[k, l] := by
  by_cases h : k = (i : ℕ) ∧ l = (j : ℕ)
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ↓reduceIte]
    exact getElem_set_self x (ix2 i j) v
  · simp only [h, ↓reduceIte]
    refine getElem_set_of_ne x (j := ix2 ⟨k, hk⟩ ⟨l, hl⟩) (fun he => h ?_) v
    simpa [FinHTuple.Lemmas.ext_iff, ix2, ix1, FinHTuple.prod] using he

end SetIx

end SmallTensor.Lemmas

end Ops

/-! ## Elementwise `min`, `max` and `abs` -/

section Elementwise

open Tensor FinHTuple

namespace SmallTensor.Lemmas

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}

section Laws

variable [ROps R]

@[simp] theorem getElem_min (x y : SmallTensor R s) (i : FinHTuple s) :
    (x.min y)[i] = ROps.min x[i] y[i] := SmallTensorOps.get_ofFn _ _

@[simp] theorem getElem_max (x y : SmallTensor R s) (i : FinHTuple s) :
    (x.max y)[i] = ROps.max x[i] y[i] := SmallTensorOps.get_ofFn _ _

@[simp] theorem getElem_abs (x : SmallTensor R s) (i : FinHTuple s) :
    x.abs[i] = ROps.abs x[i] := SmallTensorOps.get_ofFn _ _

section Nat

variable {m n : Nat}

@[simp] theorem getElem_min_nat (x y : R^⟦n⟧) (i : ℕ) (hi : i < n) :
    (x.min y)[i] = ROps.min x[i] y[i] := getElem_min x y _

@[simp] theorem getElem_max_nat (x y : R^⟦n⟧) (i : ℕ) (hi : i < n) :
    (x.max y)[i] = ROps.max x[i] y[i] := getElem_max x y _

@[simp] theorem getElem_abs_nat (x : R^⟦n⟧) (i : ℕ) (hi : i < n) :
    x.abs[i] = ROps.abs x[i] := getElem_abs x _

@[simp] theorem getElem_min_nat₂ (x y : R^⟦m, n⟧) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (x.min y)[i, j] = ROps.min (x[i, j]) (y[i, j]) := getElem_min x y _

@[simp] theorem getElem_max_nat₂ (x y : R^⟦m, n⟧) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (x.max y)[i, j] = ROps.max (x[i, j]) (y[i, j]) := getElem_max x y _

@[simp] theorem getElem_abs_nat₂ (x : R^⟦m, n⟧) (i j : ℕ) (hi : i < m) (hj : j < n) :
    x.abs[i, j] = ROps.abs (x[i, j]) := getElem_abs x _

end Nat

end Laws

end SmallTensor.Lemmas

end Elementwise

/-! ## Componentwise maps -/

section Map

open Tensor FinHTuple

namespace SmallTensor.Lemmas

variable {R S : Type} {Rs Ss : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] [SmallTensorOps S Ss]
  {r : Rank} {s : Shape r}

@[simp] theorem getElem_map (f : R → S) (x : SmallTensor R s) (i : FinHTuple s) :
    (x.map f)[i] = f x[i] := SmallTensorOps.get_ofFn _ _

section Nat

variable {m n : Nat}

@[simp] theorem getElem_map_nat (f : R → S) (x : R^⟦n⟧) (i : ℕ) (hi : i < n) :
    (x.map f)[i] = f x[i] := getElem_map f x _

@[simp] theorem getElem_map_nat₂ (f : R → S) (x : R^⟦m, n⟧) (i j : ℕ) (hi : i < m)
    (hj : j < n) : (x.map f)[i, j] = f (x[i, j]) := getElem_map f x _

end Nat

section ToRealLaws

variable [ToReal R]

@[simp] theorem getElem_toReal (x : SmallTensor R s) (i : FinHTuple s) :
    x.toReal[i] = toReal x[i] := getElem_map _ x _

section Nat

variable {m n : Nat}

@[simp] theorem getElem_toReal_nat (x : R^⟦n⟧) (i : ℕ) (hi : i < n) :
    x.toReal[i] = toReal x[i] := getElem_toReal x _

@[simp] theorem getElem_toReal_nat₂ (x : R^⟦m, n⟧) (i j : ℕ) (hi : i < m) (hj : j < n) :
    x.toReal[i, j] = toReal (x[i, j]) := getElem_toReal x _

end Nat

end ToRealLaws

theorem toReal_real (x : SmallTensor ℝ s) : x.toReal = x := by
  ext i
  simp [ToReal.toReal]

end SmallTensor.Lemmas

end Map

/-! ## Flat storage -/

section FlatRepr

open FinHTuple

namespace SmallTensor.Lemmas

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs]
  {r : Rank} {s : Shape r}

/-- The flat components are the components at the row-major multi-indices. -/
@[simp] theorem getComp_eq_getElem {Ks : Type} [ArrayType Ks R] (x : SmallTensor R s) (k : Nat)
    (h : k < s.numel) : HasFlatRepr.getComp (Ks := Ks) x k h = x[unflatten ⟨k, h⟩] :=
  rfl

end SmallTensor.Lemmas

end FlatRepr

end NumLean
