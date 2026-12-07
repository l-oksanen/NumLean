/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.Dense

/-!
# Complex per-element kernels: what a work item computes

The theorems about the kernels of `Complex/Lib/Dense.lean`, in the namespace `Cx.Lemmas`, proved in
`Complex/Internal/Dense.lean`, each in every model:

* `cgatherN_evalAt`: the work item `e` of `cgatherN r` is `x.read (Axes.posZ … e)`;
* `couterK_evalAt`: `(alpha * u[g / J]) * v[g % J]` (`Cx.mul`);
* `cgemvK_evalAt`: `alpha` times `Cx.mulSum` of the terms `conjIf conjA (A[i K + k])` and `x[k]`, `k < K`;
* `cgemmK_evalAt`: `alpha` times `Cx.mulSum` of the terms `conjIf conjA (A[b (I K) + i K + k])` and
  `conjIf conjB (B[b (K J) + k J + j])` with `b = g / (I J)`, `i = g / J % I`, `j = g % J`;
* `cdotK_evalAt`: `Cx.mulSum` of the terms `conj (x[e])` and `y[e]`, `e < N`;
* `csumK_evalAt`: `Cx.sumN` of the entries `x[e]`, `e < N`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **What a work item of `cgatherN` computes.** -/
theorem cgatherN_evalAt (r : Nat) (f : Nat → Int) (x : BufView R (.vec 2)) (i : Nat) (odims : List Nat) :
    (cgatherN r).evalAt (R := R) (Env.ints f (3 * r + 1)) (x, ()) i odims
      = x.read (Axes.posZ f r 0 (2 * r) (i : Int)) :=
  Internal.cgatherN_evalAt r f x i odims

/-- **What a work item of `couterK` computes**: `(alpha * u[g / J]) * v[g % J]`. -/
theorem couterK_evalAt (J : Nat) (alpha : SmallTensor R h(2)) (u v : BufView R (.vec 2)) (g : Nat)
    (odims : List Nat) :
    couterK.evalAt (R := R) ((J : Int), (alpha, ())) (u, (v, ())) g odims
      = Cx.mul (Cx.mul alpha (u.read ((g / J : Nat) : Int))) (v.read ((g % J : Nat) : Int)) :=
  Internal.couterK_evalAt J alpha u v g odims

/-- **What a work item of `cgemvK` computes**: `alpha` times the fold of the `K` terms `op(A[i, k]) * x[k]` in
the order of `k`. -/
theorem cgemvK_evalAt (conjA : Bool) (K : Nat) (alpha : SmallTensor R h(2)) (A x : BufView R (.vec 2)) (i : Nat)
    (odims : List Nat) :
    (cgemvK conjA).evalAt (R := R) ((K : Int), (alpha, ())) (A, (x, ())) i odims
      = Cx.mul alpha (Cx.mulSum (fun k => Cx.conjIf conjA (A.read (((i * K + k : Nat)) : Int)))
          (fun k => x.read ((k : Nat) : Int)) K) :=
  Internal.cgemvK_evalAt conjA K alpha A x i odims

/-- **What a work item of `cgemmK` computes**: `alpha` times the fold of the terms
`op(A[b, i, k]) * op(B[b, k, j])` in the order of `k`, with `b = g / (I J)`, `i = g / J % I`, `j = g % J`. -/
theorem cgemmK_evalAt (conjA conjB : Bool) (I J K : Nat) (alpha : SmallTensor R h(2)) (A B : BufView R (.vec 2))
    (g : Nat) (odims : List Nat) :
    (cgemmK conjA conjB).evalAt (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) g odims
      = Cx.mul alpha (Cx.mulSum
          (fun k => Cx.conjIf conjA (A.read (((g / (I * J) * (I * K) + g / J % I * K + k : Nat) : Int))))
          (fun k => Cx.conjIf conjB (B.read (((g / (I * J) * (K * J) + k * J + g % J : Nat) : Int)))) K) :=
  Internal.cgemmK_evalAt conjA conjB I J K alpha A B g odims

/-- **What the work item of `cdotK` computes**: the fold of the `N` terms `conj(x[e]) * y[e]` in the order of
`e`. -/
theorem cdotK_evalAt (N : Nat) (x y : BufView R (.vec 2)) (g : Nat) (odims : List Nat) :
    cdotK.evalAt (R := R) ((N : Int), ()) (x, (y, ())) g odims
      = Cx.mulSum (fun e => Cx.conj (x.read ((e : Nat) : Int))) (fun e => y.read ((e : Nat) : Int)) N :=
  Internal.cdotK_evalAt N x y g odims

/-- **What the work item of `csumK` computes**: the fold of the `N` entries in their order. -/
theorem csumK_evalAt (N : Nat) (x : BufView R (.vec 2)) (g : Nat) (odims : List Nat) :
    csumK.evalAt (R := R) ((N : Int), ()) (x, ()) g odims = Cx.sumN (fun e => x.read ((e : Nat) : Int)) N :=
  Internal.csumK_evalAt N x g odims

end Cx.Lemmas

end NumLean.KernelLang
