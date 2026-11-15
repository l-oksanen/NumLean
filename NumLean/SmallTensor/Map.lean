module

public import NumLean.SmallTensor.Basic
public import NumLean.SmallTensor.GetElemLemmas
public import NumLean.SmallTensor.Internal.Scalars.Real
public import NumLean.Scalar.ToReal

/-!
# Componentwise maps of `SmallTensor`, and the bridge to `ℝ`

`x.map f` applies `f : R → S` to every component, between two families
(`[SmallTensorOps R Rs] [SmallTensorOps S Ss]`). `x.toReal` is the map by `ToReal.toReal`, the image in
`SmallTensor ℝ s` (the specification model, `Real.lean`); `Convert.lean` converts only between tensors
of the same scalar, so nothing there applies.

The commutation of `map` with `det`, `perm`, `dot` and `cross` under a ring homomorphism
(`map_det`, `map_perm`, `map_dot`, `map_cross`), and the exact results at `ℚ` through `toReal`
(`toReal_det`, `toReal_perm`, `toReal_dot`, `toReal_cross`), are in `MapLemmas.lean`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

variable {R S : Type} {Rs Ss : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] [SmallTensorOps S Ss]
  {r : Rank} {s : Shape r}

/-- Applies `f` to every component. -/
@[inline] protected def map (f : R → S) (x : SmallTensor R s) : SmallTensor S s :=
  ofFn fun i => f x[i]

@[simp] theorem getElem_map (f : R → S) (x : SmallTensor R s) (i : FinHTuple s) :
    (x.map f)[i] = f x[i] := SmallTensorOps.get_ofFn _ _

section Nat

variable {m n : Nat}

@[simp] theorem getElem_map_nat (f : R → S) (x : SmallTensor R h(n)) (i : ℕ) (hi : i < n) :
    (x.map f)[i] = f x[i] := getElem_map f x _

@[simp] theorem getElem_map_nat₂ (f : R → S) (x : SmallTensor R h(m, n)) (i j : ℕ) (hi : i < m)
    (hj : j < n) : (x.map f)[i, j] = f (x[i, j]) := getElem_map f x _

end Nat

/-- The image of `x` in `SmallTensor ℝ s`, componentwise. `protected`, so that `toReal` inside this
namespace stays the scalar map. -/
protected noncomputable def toReal [ToReal R] (x : SmallTensor R s) : SmallTensor ℝ s :=
  x.map ToReal.toReal

section ToRealLaws

variable [ToReal R]

@[simp] theorem getElem_toReal (x : SmallTensor R s) (i : FinHTuple s) :
    x.toReal[i] = toReal x[i] := getElem_map _ x _

section Nat

variable {m n : Nat}

@[simp] theorem getElem_toReal_nat (x : SmallTensor R h(n)) (i : ℕ) (hi : i < n) :
    x.toReal[i] = toReal x[i] := getElem_toReal x _

@[simp] theorem getElem_toReal_nat₂ (x : SmallTensor R h(m, n)) (i j : ℕ) (hi : i < m) (hj : j < n) :
    x.toReal[i, j] = toReal (x[i, j]) := getElem_toReal x _

end Nat

end ToRealLaws

theorem toReal_real (x : SmallTensor ℝ s) : x.toReal = x := by
  ext i
  simp [ToReal.toReal]

end SmallTensor

end NumLean
