module

public import NumLean.Data.SmallTensor.Ops
public import NumLean.Interfaces.Algebra.RCLike.Basic

/-!
# Elementwise `min`, `max` and `abs` on `SmallTensor`

`x.min y`, `x.max y` and `x.abs` are `ofFn` of `ROps.min`, `ROps.max` and `ROps.abs` per component,
generic in the family. The scalar functions are the `ROps` ones, not `[Min R]`/`[Max R]`: at floats
only `ROps.min`/`ROps.max` carry the facts `toReal_min`/`toReal_max`, and
core's `Min Float` is `minOfLe`, which is not NaN-propagating. `ℚ` has no `ROps`, so these
operations do not apply at `ℚ`.

**NaN behaviour** is that of the scalar operations and is not changed here: at `Float64` and
`Float32`, `ROps.min` and `ROps.max` are IEEE 754-2019 `minimum`/`maximum`: a NaN in either
argument gives NaN, and the two signed zeros are not ordered (either may be returned). The finiteness
and `toReal` facts therefore assume finite components.

The definitions are `protected`, so that `min`, `max` and `abs` inside `namespace SmallTensor` still mean
the root ones in statements. The component laws are `@[simp]` in the normal form `x[i]`
(`getElem_min`, `getElem_max`, `getElem_abs` and their `Nat` forms); the float facts
(`isFinite_getElem_min`, `toReal_getElem_min`, the same for `max`, and `isFinite_getElem_abs`,
`toReal_getElem_abs`) are in `NumLean/Rounding/SmallTensorLemmas.lean`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}

/-- Componentwise `ROps.min` (NaN-propagating at floats). -/
@[inline] protected def min [ROps R] (x y : SmallTensor R s) : SmallTensor R s :=
  ofFn fun i => ROps.min x[i] y[i]

/-- Componentwise `ROps.max` (NaN-propagating at floats). -/
@[inline] protected def max [ROps R] (x y : SmallTensor R s) : SmallTensor R s :=
  ofFn fun i => ROps.max x[i] y[i]

/-- Componentwise `ROps.abs`. -/
@[inline] protected def abs [ROps R] (x : SmallTensor R s) : SmallTensor R s :=
  ofFn fun i => ROps.abs x[i]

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

@[simp] theorem getElem_min_nat (x y : SmallTensor R h(n)) (i : ℕ) (hi : i < n) :
    (x.min y)[i] = ROps.min x[i] y[i] := getElem_min x y _

@[simp] theorem getElem_max_nat (x y : SmallTensor R h(n)) (i : ℕ) (hi : i < n) :
    (x.max y)[i] = ROps.max x[i] y[i] := getElem_max x y _

@[simp] theorem getElem_abs_nat (x : SmallTensor R h(n)) (i : ℕ) (hi : i < n) :
    x.abs[i] = ROps.abs x[i] := getElem_abs x _

@[simp] theorem getElem_min_nat₂ (x y : SmallTensor R h(m, n)) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (x.min y)[i, j] = ROps.min (x[i, j]) (y[i, j]) := getElem_min x y _

@[simp] theorem getElem_max_nat₂ (x y : SmallTensor R h(m, n)) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (x.max y)[i, j] = ROps.max (x[i, j]) (y[i, j]) := getElem_max x y _

@[simp] theorem getElem_abs_nat₂ (x : SmallTensor R h(m, n)) (i j : ℕ) (hi : i < m) (hj : j < n) :
    x.abs[i, j] = ROps.abs (x[i, j]) := getElem_abs x _

end Nat

end Laws

end SmallTensor

end NumLean
