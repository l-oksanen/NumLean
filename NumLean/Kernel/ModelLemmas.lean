/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Model

/-!
# The entries of the real embedding and of the parts of a complex tensor

The theorems about `Kernel/Model.lean`, in the namespace `NumLean.Tensor.Lemmas`: `getElem_ofReal`, `getElem_re`, `getElem_im`.
-/

@[expose] public section

namespace NumLean.Tensor.Lemmas

/-! ## Real embedding, real and imaginary parts -/

section RealImag

variable {R Rs : Type} [RealModelOps R Rs] {K Ks : Type} [ComplexModelOps R K Ks]
  {I : Type v} {nI : Nat} [IndexType I nI]

@[simp] theorem getElem_ofReal (x : Tensor R I) (i : I) :
    (ofReal (K := K) x)[i] = RCOps.make x[i] 0 := by
  simp [getElem_eq_get, get, ofReal, offset, HasFlatRepr.get]

@[simp] theorem getElem_re (z : Tensor K I) (i : I) : (re z)[i] = RCOps.re z[i] := by
  simp [getElem_eq_get, get, re, offset, HasFlatRepr.get]

@[simp] theorem getElem_im (z : Tensor K I) (i : I) : (im z)[i] = RCOps.im z[i] := by
  simp [getElem_eq_get, get, im, offset, HasFlatRepr.get]

end RealImag

end NumLean.Tensor.Lemmas
