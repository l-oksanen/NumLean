/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Pair
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.Run.SharedLemmas
public import NumLean.Mathlib.Algebra.Star.StarIf

/-!
# Complex numbers as pairs of reals: the theorems

In the namespace `Cx.Lemmas`, about the definitions of `Complex/Pair.lean`:

* `re_mk`, `im_mk`, `mk_re_im`, `ext`, `zero_eq`: a pair is its two parts, and the zero small array is the pair
  `(0, 0)`;
* `ofPair_toPair`, `toPair_ofPair`, `toPair_injective`: the correspondence between a complex scalar and the pairs
  is a bijection (`toPair_ofPair` needs `ComplexPairOps`: the imaginary part of `make a b` is `b`);
* `toPair_zero`, `toPair_add`, `toPair_sub`, `toPair_mul`, `toPair_star`, `toPair_smul`, `toPair_starIf`,
  `toPair_muladd`: **the arithmetic on pairs is the arithmetic of the complex scalar** (`ComplexPairArith`), in the
  direction "pairs of the result";
* `ofPair_zero`, `ofPair_add`, `ofPair_sub`, `ofPair_mul`, `ofPair_conj`, `ofPair_scale`, `ofPair_conjIf`,
  `ofPair_muladd`: the same in the direction "the scalar of the result".
-/

@[expose] public section

namespace NumLean.KernelLang.Cx.Lemmas

open NumLean.Tensor

section

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The real part of a pair. -/
@[simp] theorem re_mk (a b : R) : re (mk a b) = a := by
  unfold re mk
  rw [SmallTensor.Lemmas.getFlat_ofFlat]
  rfl

/-- The imaginary part of a pair. -/
@[simp] theorem im_mk (a b : R) : im (mk a b) = b := by
  unfold im mk
  rw [SmallTensor.Lemmas.getFlat_ofFlat]
  rfl

/-- Two pairs with the same parts are equal. -/
theorem ext {p q : SmallTensor R h(2)} (hr : re p = re q) (hi : im p = im q) : p = q := by
  have h : ∀ k, p.getFlat k = q.getFlat k := fun k =>
    match k with
    | ⟨0, _⟩ => hr
    | ⟨1, _⟩ => hi
    | ⟨n + 2, h⟩ => absurd (show n + 2 < 2 from h) (by omega)
  rw [← SmallTensor.Lemmas.ofFlat_getFlat p, ← SmallTensor.Lemmas.ofFlat_getFlat q]
  exact congrArg SmallTensor.ofFlat (funext h)

/-- A pair is the pair of its parts. -/
@[simp] theorem mk_re_im (p : SmallTensor R h(2)) : mk (re p) (im p) = p :=
  ext (re_mk _ _) (im_mk _ _)

end

section

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The zero small array is the pair `(0, 0)`. -/
theorem zero_eq : (0 : SmallTensor R h(2)) = mk 0 0 :=
  ext (by rw [re_mk]; exact KernelLang.Lemmas.getFlat_zero _) (by rw [im_mk]; exact KernelLang.Lemmas.getFlat_zero _)

end

section

variable {R K : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The scalar of the pair of a scalar is the scalar. -/
@[simp] theorem ofPair_toPair (z : K) : ofPair (toPair z) = z := by
  simp only [ofPair, toPair, re_mk, im_mk]
  exact RCOps.make_re_im z

/-- The correspondence is injective. -/
theorem toPair_injective {z w : K} (h : toPair z = toPair w) : z = w := by
  rw [← ofPair_toPair z, ← ofPair_toPair w, h]

/-- The real part of the pair of a scalar. -/
@[simp] theorem re_toPair (z : K) : re (toPair z) = RCOps.re z := re_mk _ _

/-- The imaginary part of the pair of a scalar. -/
@[simp] theorem im_toPair (z : K) : im (toPair z) = RCOps.im z := im_mk _ _

variable [ComplexPairArith R K]

/-- The pair of the scalar of a pair is the pair. -/
@[simp] theorem toPair_ofPair (p : SmallTensor R h(2)) : toPair (ofPair p : K) = p := by
  refine ext ?_ ?_
  · rw [re_toPair]; exact RCOps.re_make _ _
  · rw [im_toPair]; exact ComplexPairOps.im_make _ _

/-- The pair of zero. -/
theorem toPair_zero : toPair (0 : K) = (0 : SmallTensor R h(2)) := by
  rw [zero_eq, toPair, ComplexPairArith.re_zero, ComplexPairArith.im_zero]

/-- The pair of a sum. -/
theorem toPair_add (z w : K) : toPair (z + w) = add (toPair z) (toPair w) := by
  simp only [toPair, add, re_mk, im_mk, ComplexPairArith.re_add, ComplexPairArith.im_add]

/-- The pair of a difference. -/
theorem toPair_sub (z w : K) : toPair (z - w) = sub (toPair z) (toPair w) := by
  simp only [toPair, sub, re_mk, im_mk, ComplexPairArith.re_sub, ComplexPairArith.im_sub]

/-- **The pair of a product is the product of the pairs.** -/
theorem toPair_mul (z w : K) : toPair (z * w) = mul (toPair z) (toPair w) := by
  simp only [toPair, mul, re_mk, im_mk, ComplexPairArith.re_mul, ComplexPairArith.im_mul]

/-- The pair of a conjugate. -/
theorem toPair_star (z : K) : toPair (star z) = conj (toPair z) := by
  simp only [toPair, conj, re_mk, im_mk, ComplexPairArith.re_star, ComplexPairArith.im_star]

/-- The pair of a conjugate under a flag. -/
theorem toPair_starIf (c : Bool) (z : K) : toPair (starIf c z) = conjIf c (toPair z) := by
  cases c
  · rfl
  · exact toPair_star z

/-- The pair of a product with a real. -/
theorem toPair_smul (r : R) (z : K) : toPair (r • z) = scale r (toPair z) := by
  simp only [toPair, scale, re_mk, im_mk, ComplexPairArith.re_smul, ComplexPairArith.im_smul]

/-- The pair of `acc + a * b`. -/
theorem toPair_muladd (acc a b : K) : toPair (acc + a * b) = muladd (toPair acc) (toPair a) (toPair b) := by
  rw [muladd, toPair_add, toPair_mul]

/-- The scalar of the zero pair. -/
theorem ofPair_zero : ofPair (0 : SmallTensor R h(2)) = (0 : K) :=
  toPair_injective (by rw [toPair_ofPair, toPair_zero])

/-- The scalar of a sum of pairs. -/
theorem ofPair_add (p q : SmallTensor R h(2)) : (ofPair (add p q) : K) = ofPair p + ofPair q :=
  toPair_injective (by rw [toPair_add, toPair_ofPair, toPair_ofPair, toPair_ofPair])

/-- The scalar of a difference of pairs. -/
theorem ofPair_sub (p q : SmallTensor R h(2)) : (ofPair (sub p q) : K) = ofPair p - ofPair q :=
  toPair_injective (by rw [toPair_sub, toPair_ofPair, toPair_ofPair, toPair_ofPair])

/-- **The scalar of a product of pairs is the product of the scalars.** -/
theorem ofPair_mul (p q : SmallTensor R h(2)) : (ofPair (mul p q) : K) = ofPair p * ofPair q :=
  toPair_injective (by rw [toPair_mul, toPair_ofPair, toPair_ofPair, toPair_ofPair])

/-- The scalar of a conjugate pair. -/
theorem ofPair_conj (p : SmallTensor R h(2)) : (ofPair (conj p) : K) = star (ofPair p) :=
  toPair_injective (by rw [toPair_star, toPair_ofPair, toPair_ofPair])

/-- The scalar of a pair conjugated under a flag. -/
theorem ofPair_conjIf (c : Bool) (p : SmallTensor R h(2)) : (ofPair (conjIf c p) : K) = starIf c (ofPair p) :=
  toPair_injective (by rw [toPair_starIf, toPair_ofPair, toPair_ofPair])

/-- The scalar of a pair scaled by a real. -/
theorem ofPair_scale (r : R) (p : SmallTensor R h(2)) : (ofPair (scale r p) : K) = r • ofPair p :=
  toPair_injective (by rw [toPair_smul, toPair_ofPair, toPair_ofPair])

/-- The scalar of `acc + a * b` on pairs. -/
theorem ofPair_muladd (acc a b : SmallTensor R h(2)) :
    (ofPair (muladd acc a b) : K) = ofPair acc + ofPair a * ofPair b := by
  rw [muladd, ofPair_add, ofPair_mul]

end

end NumLean.KernelLang.Cx.Lemmas
