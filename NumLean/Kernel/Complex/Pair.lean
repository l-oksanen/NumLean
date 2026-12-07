/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Eval
public import NumLean.Scalar.RCOps
public import NumLean.Scalar.Complex64
public import NumLean.Scalar.Complex32
public import NumLean.Scalar.Real
public import NumLean.Storage.ByteRepr

/-!
# Complex numbers as pairs of reals

The kernel language has no complex type: a complex number is the small array `real[2]` (`SmallTensor R h(2)`) of
its real and imaginary parts, and complex arithmetic is written on the components. This file is the semantics of
that arithmetic; `Complex/Expr.lean` and `Complex/Fn.lean` are the same operations as trees of the kernel language.

* `Cx.mk a b`, `Cx.re p`, `Cx.im p`: the pair and its parts;
* `Cx.add`, `Cx.sub`, `Cx.mul`, `Cx.conj`, `Cx.scale`, `Cx.muladd`, `Cx.conjIf`: the arithmetic on pairs, in
  every model of the reals;
* `ComplexPairArith R K`: the complex scalar `K` over the real scalar `R` computes its operations by exactly these
  formulas. Instances: `Complex64` over `Float64`, `Complex32` over `Float32` (by definition), `ℂ` over `ℝ`;
* `Cx.toPair z`, `Cx.ofPair p`: the correspondence between `K` and the pairs;
* `PairByteRepr R K`: the assumption on the encoding under which a buffer of `K` and the buffer of `R` of its
  parts are the same bytes: an element of `K` takes twice the bytes of an element of `R`, and reading it gives
  the real part from the first half and the imaginary part from the second half. The instances (`Complex64` over
  `Float64`, `Complex32` over `Float32`) and the reinterpretation are in `Complex/Repr.lean`.

Two rules hold for the kernels of `Kernel/Complex/` and are stated here once:

* **Nothing is fused.** Each operation is written with the real operations of NumLean's `Complex64` (and
  `Complex32`) in the same order: a product is four multiplications, a subtraction and an addition,
  `(a c - b d, a d + b c)`, and `Cx.muladd acc a b` is `acc + a * b` with the product rounded as a complex product
  and then added. So a kernel written with them returns the bits of the operations of the complex scalar, and the
  rounding laws of the scalar apply to it as they are. The one exception is the matrix product of
  `Complex/Lib/GemmFused.lean`, which says what it fuses.
* The conjugation flags are Lean booleans. `Cx.conjIf c p` has the flag as an argument of the Lean function that
  builds a kernel, not as a parameter of the kernel: a family such as `cgemvK conjA` is two kernels, each without a
  test at run time.

The theorems are in `Complex/PairLemmas.lean`. No theorem is kept here; the instances of `ComplexPairArith` are
below their class.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The complex scalar `K` computes on pairs: its zero, sum, difference, product, conjugate and its product
with a real are given, part by part, by the formulas of `Cx.add`, …, `Cx.scale` on the parts. The equations are
literal (not through `toReal`), so they fix the floating-point evaluation: a product is
`(a c - b d, a d + b c)`. -/
class ComplexPairArith (R : outParam Type) (K : Type) [FieldOps R] [RCOps R K] : Prop
    extends ComplexPairOps R K where
  re_zero : RCOps.re (0 : K) = 0
  im_zero : RCOps.im (0 : K) = 0
  re_add : ∀ z w : K, RCOps.re (z + w) = RCOps.re z + RCOps.re w
  im_add : ∀ z w : K, RCOps.im (z + w) = RCOps.im z + RCOps.im w
  re_sub : ∀ z w : K, RCOps.re (z - w) = RCOps.re z - RCOps.re w
  im_sub : ∀ z w : K, RCOps.im (z - w) = RCOps.im z - RCOps.im w
  re_mul : ∀ z w : K, RCOps.re (z * w) = RCOps.re z * RCOps.re w - RCOps.im z * RCOps.im w
  im_mul : ∀ z w : K, RCOps.im (z * w) = RCOps.re z * RCOps.im w + RCOps.im z * RCOps.re w
  re_star : ∀ z : K, RCOps.re (star z) = RCOps.re z
  im_star : ∀ z : K, RCOps.im (star z) = -RCOps.im z
  re_smul : ∀ (r : R) (z : K), RCOps.re (r • z) = r * RCOps.re z
  im_smul : ∀ (r : R) (z : K), RCOps.im (r • z) = r * RCOps.im z

/-- `Complex64` computes on pairs of `Float64`, by definition. -/
instance : ComplexPairArith Float64 Complex64 where
  re_zero := rfl
  im_zero := rfl
  re_add _ _ := rfl
  im_add _ _ := rfl
  re_sub _ _ := rfl
  im_sub _ _ := rfl
  re_mul _ _ := rfl
  im_mul _ _ := rfl
  re_star _ := rfl
  im_star _ := rfl
  re_smul _ _ := rfl
  im_smul _ _ := rfl

/-- `Complex32` computes on pairs of `Float32`, by definition. -/
instance : ComplexPairArith Float32 Complex32 where
  re_zero := rfl
  im_zero := rfl
  re_add _ _ := rfl
  im_add _ _ := rfl
  re_sub _ _ := rfl
  im_sub _ _ := rfl
  re_mul _ _ := rfl
  im_mul _ _ := rfl
  re_star _ := rfl
  im_star _ := rfl
  re_smul _ _ := rfl
  im_smul _ _ := rfl

/-- `ℂ` computes on pairs of `ℝ`. -/
instance : ComplexPairArith ℝ ℂ where
  re_zero := rfl
  im_zero := rfl
  re_add _ _ := rfl
  im_add _ _ := rfl
  re_sub _ _ := rfl
  im_sub _ _ := rfl
  re_mul z w := Complex.mul_re z w
  im_mul z w := Complex.mul_im z w
  re_star _ := rfl
  im_star _ := rfl
  re_smul r z := by show (r • z).re = r * z.re; simp
  im_smul r z := by show (r • z).im = r * z.im; simp

/-- An element of `K` is stored as its real part followed by its imaginary part, each in the encoding of
`R`: the assumption under which a buffer of `K` and the buffer of `R` of its parts are the same bytes. -/
class PairByteRepr (R K : Type) {n nK : Nat} [FieldOps R] [RCOps R K] [ByteRepr R n] [ByteRepr K nK] : Prop where
  size_eq : nK = n + n
  re_read : ∀ (bs : ByteArray) (off : Nat) (h : off + nK ≤ bs.size) (h' : off + n ≤ bs.size),
    RCOps.re (ByteRepr.read bs off h : K) = (ByteRepr.read bs off h' : R)
  im_read : ∀ (bs : ByteArray) (off : Nat) (h : off + nK ≤ bs.size) (h' : off + n + n ≤ bs.size),
    RCOps.im (ByteRepr.read bs off h : K) = (ByteRepr.read bs (off + n) h' : R)

namespace Cx

section

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The pair with the real part `a` and the imaginary part `b`. -/
def mk (a b : R) : SmallTensor R h(2) := SmallTensor.ofFlat fun k => if k.val = 0 then a else b

/-- The real part: the first component. -/
def re (p : SmallTensor R h(2)) : R := p.getFlat ⟨0, by decide⟩

/-- The imaginary part: the second component. -/
def im (p : SmallTensor R h(2)) : R := p.getFlat ⟨1, by decide⟩

end

section

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The sum, part by part. -/
def add (p q : SmallTensor R h(2)) : SmallTensor R h(2) := mk (re p + re q) (im p + im q)

/-- The difference, part by part. -/
def sub (p q : SmallTensor R h(2)) : SmallTensor R h(2) := mk (re p - re q) (im p - im q)

/-- The complex product, `(a c - b d, a d + b c)` for `(a, b) (c, d)`: four products, a difference and a
sum, in the order of NumLean's `Complex64` multiplication. -/
def mul (p q : SmallTensor R h(2)) : SmallTensor R h(2) :=
  mk (re p * re q - im p * im q) (re p * im q + im p * re q)

/-- The conjugate: the imaginary part negated. -/
def conj (p : SmallTensor R h(2)) : SmallTensor R h(2) := mk (re p) (-im p)

/-- The product with a real, part by part. -/
def scale (r : R) (p : SmallTensor R h(2)) : SmallTensor R h(2) := mk (r * re p) (r * im p)

/-- The accumulation `acc + a * b`: the complex product (`Cx.mul`), rounded, then the sum. Not fused: the first
rule of the module docstring. -/
def muladd (acc a b : SmallTensor R h(2)) : SmallTensor R h(2) := add acc (mul a b)

/-- The conjugate when the flag is set. The flag is a Lean boolean: the second rule of the module docstring. -/
def conjIf (c : Bool) (p : SmallTensor R h(2)) : SmallTensor R h(2) := if c then conj p else p

end

section

variable {R K : Type} [FieldOps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The pair of the parts of a complex scalar. -/
def toPair (z : K) : SmallTensor R h(2) := mk (RCOps.re z) (RCOps.im z)

/-- The complex scalar with the parts of a pair. -/
def ofPair (p : SmallTensor R h(2)) : K := RCOps.make (re p) (im p)

end

end Cx

end NumLean.KernelLang
