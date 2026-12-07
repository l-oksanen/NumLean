/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.Internal.HasFlatRepr
public import NumLean.Scalar.ROps
public import NumLean.SmallTensor.Basic
public import NumLean.SmallTensor.Scalars
public import NumLean.Scalar.ToReal
public import NumLean.SmallTensor.Notation

/-!
# Componentwise operations on small tensors

* `0`, `+`, `-`, unary `-`, `•` (the instances `Zero`, `Add`, `Sub`, `Neg`, `SMul R`, and `Inhabited`), and
  `set` (one component replaced);
* `SmallTensor.min`, `max`, `abs`;
* `SmallTensor.map f` (componentwise `f`) and `SmallTensor.toReal` (the image in `ℝ`);
* the instances `HasFlatRepr (SmallTensor R s) Ks s.numel` and `HasDefaultFlatRepr`: a small tensor is
  stored row-major as `s.numel` scalars inside a `Tensor` (construction in `Internal/HasFlatRepr.lean`).

The products, contractions, `det`, `perm` and `cross` are in `SmallTensor/LinAlg.lean`. The theorems are in
`SmallTensor/OperationsLemmas.lean`, in the namespace `SmallTensor.Lemmas`.
-/

@[expose] public section

namespace NumLean

open Tensor

/-! ## The componentwise operations

`0`, `+`, `-`, `-x` and `a • x` on `SmallTensor R s`, generic in the family `[SmallTensorOps R Rs]` and
written once on the wrappers `SmallTensor.get` and `SmallTensor.ofFn`: no operation is a field of the
class. Each instance is `ofFn` of the scalar operation per component, and the component laws are
`@[simp]` in the normal form `x[i]` (`OperationsLemmas.lean`): `getElem_zero`, `getElem_add`, `getElem_sub`,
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
`const 0`; every other instance here has a component function that depends on `get`. -/

section Ops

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

/-! ### Functional update -/

/-- `x` with its component at `i` replaced by `v`. The index test compares the row-major offsets
`flatIndex j = flatIndex i` on `Fin s.numel`: the offset is non-recursive at ranks 1 and 2, so at
literal indices the test folds and `set` is one constructor; the derived `DecidableEq` of `HTuple`
is recursive and never inlined. -/
@[inline] def set (x : SmallTensor R s) (i : FinHTuple s) (v : R) : SmallTensor R s :=
  ofFn fun j => if flatIndex j = flatIndex i then v else x.get j

end SmallTensor

end Ops

/-! ## Elementwise `min`, `max` and `abs`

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
`toReal_getElem_abs`) are in `NumLean/Rounding/SmallTensorLemmas.lean`. -/

section Elementwise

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

end SmallTensor

end Elementwise

/-! ## Componentwise maps

`x.map f` applies `f : R → S` to every component, between two families
(`[SmallTensorOps R Rs] [SmallTensorOps S Ss]`). `x.toReal` is the map by `ToReal.toReal`, the image in
`SmallTensor ℝ s` (the specification model, `Real.lean`); `Convert.lean` converts only between tensors
of the same scalar, so nothing there applies.

The commutation of `map` with `det`, `perm`, `dot` and `cross` under a ring homomorphism
(`map_det`, `map_perm`, `map_dot`, `map_cross`), and the exact results at `ℚ` through `toReal`
(`toReal_det`, `toReal_perm`, `toReal_dot`, `toReal_cross`), are in `LinAlgLemmas.lean`. -/

section Map

open Tensor FinHTuple

namespace SmallTensor

variable {R S : Type} {Rs Ss : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] [SmallTensorOps S Ss]
  {r : Rank} {s : Shape r}

/-- Applies `f` to every component. -/
@[inline] protected def map (f : R → S) (x : SmallTensor R s) : SmallTensor S s :=
  ofFn fun i => f x[i]

/-- The image of `x` in `SmallTensor ℝ s`, componentwise. `protected`, so that `toReal` inside this
namespace stays the scalar map. -/
protected noncomputable def toReal [ToReal R] (x : SmallTensor R s) : SmallTensor ℝ s :=
  x.map ToReal.toReal

end SmallTensor

end Map

/-! ## Flat storage

A small tensor is an element of a `Tensor`: it is stored row-major as `s.numel` scalars of any
`ArrayType Ks R`. -/

section FlatRepr

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs]
  {r : Rank} {s : Shape r}

/-- The small tensors are stored flat, row-major, in any `ArrayType Ks R` (`Internal.hasFlatRepr`). -/
instance instHasFlatRepr {Ks : Type} [ArrayType Ks R] : HasFlatRepr (SmallTensor R s) Ks s.numel :=
  Internal.hasFlatRepr

/-- The default storage of a small tensor is the default storage of its scalar. -/
instance instHasDefaultFlatRepr {Ks : Type} [HasDefaultFlatRepr R Ks] :
    HasDefaultFlatRepr (SmallTensor R s) Ks :=
  Internal.hasDefaultFlatRepr

end SmallTensor

end FlatRepr

end NumLean
