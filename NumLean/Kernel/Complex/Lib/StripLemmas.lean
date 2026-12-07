/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.Strip

/-!
# The complex products by strips: what they compute

The theorems about the kernels and the launches of `Complex/Lib/Strip.lean`, in the namespace `Cx.Lemmas`, proved
in `Complex/Internal/Strip.lean`, each in every model:

* `cgemmStrip_evalAt_get`: the scalar `c` of the pair `n` of the strip of a work item of `cgemmStrip` is the
  scalar `c` of `Cx.mulSum` of the terms `conjIf conjA (A[r, k])` and `conjIf conjB (B[r / I, k, col0 + n])`,
  `k < K`: **the fold of `cgemmK`, unfused, in the order of `k`**;
* `cuntile_evalAt`: the work item `(r, j)` of `cuntile` is `alpha` times the pair of the strip `(r, j / tn)` at
  the position of `j`;
* `getElem_strips`: the scalars of the launch of the strips;
* `getElem_stripped`: **the entries of the product by strips**: `alpha` times the fold over `k` of
  `op(A[r, k]) * op(B[r / I, k, j])`;
* `stripped_eq`: **the product by strips is the launch of `cgemmK`** (`ElemKernel.runArr`), for `0 < tn ≤ J`: the
  same tensor, so every theorem about `Ops.cgemmNewPairs` (its entries, the `Vector` specification of
  `LawfulTensorRingOps`) holds for the strips.

For the matrix-vector product:

* `cgemvStrip_evalAt_get`: the scalar `c` of the pair `m` of the strip of a work item of `cgemvStrip` is the
  scalar `c` of `Cx.mulSum` of the terms `conjIf conjA (A[row0 + m, k])` and `x[k]`, `k < K`: the fold of `cgemvK`;
* `cuntileV_evalAt`, `getElem_vstrips`;
* `vstripped_eq`: **the matrix-vector product by strips of rows is the launch of `cgemvK`**, for `0 < tm ≤ I`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx.Lemmas

open Cx.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **What a work item of `cgemmStrip` computes**: the scalar `c` of the pair `n` of its strip is the scalar `c`
of the fold of the `K` terms `op(A[r, k]) * op(B[b, k, col0 + n])` in the order of `k` (`Cx.mulSum`), where `r`
and the strip `gx` are the indices of the work item on the two axes of the launch, `b = r / I` and `col0` is the
first column of the strip (`Gemm.tileStart J tn gx`). -/
theorem cgemmStrip_evalAt_get (conjA conjB : Bool) (tn : Nat) (I J K : Nat) (A B : BufView R (.vec 2)) (g : Nat)
    (odims : List Nat) (n : Fin tn) (c : Fin 2) :
    ((cgemmStrip conjA conjB tn).evalAt (R := R) ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ())) g odims)[(n, c)]
      = SmallTensor.getFlat (Cx.mulSum
          (fun k => Cx.conjIf conjA (A.read (((axisIndex odims g 2 0 : Nat) : Int) * (K : Int) + (k : Int))))
          (fun k => Cx.conjIf conjB (B.read (((axisIndex odims g 2 0 : Nat) : Int).tdiv (I : Int) * ((K : Int) * (J : Int))
            + (k : Int) * (J : Int) + (Gemm.tileStart J tn (axisIndex odims g 2 1) + (n.val : Int))))) K) c :=
  Internal.cgemmStrip_evalAt_get conjA conjB tn I J K A B g odims n c

/-- **What a work item of `cuntile` computes**: for the entry `(r, j)` of a launch over `Rn x J`, `alpha` times
the pair of the strip `(r, j / tn)` at the position of `j` in that strip. -/
theorem cuntile_evalAt (tn : Nat) (GX : Nat) (alpha : SmallTensor R h(2)) (T : BufView R .real) (Rn J r j : Nat)
    (hj : j < J) :
    (cuntile tn).evalAt (R := R) ((GX : Int), (alpha, ())) (T, ()) (r * J + j) [Rn, J]
      = Cx.mul alpha (Cx.mk
          (T.read ((((r : Int) * (GX : Int) + ((j / tn : Nat) : Int)) * (tn : Int)
            + ((j : Int) - Gemm.tileStart J tn (j / tn))) * 2))
          (T.read ((((r : Int) * (GX : Int) + ((j / tn : Nat) : Int)) * (tn : Int)
            + ((j : Int) - Gemm.tileStart J tn (j / tn))) * 2 + 1))) :=
  Internal.cuntile_evalAt tn GX alpha T Rn J r j hj

/-- **What a work item of `cgemvStrip` computes**: the scalar `c` of the pair `m` of the strip `g` is the scalar
`c` of the fold of the `K` terms `op(A[row0 + m, k]) * x[k]` in the order of `k` (`Cx.mulSum`), where `row0` is
the first row of the strip (`Gemm.tileStart I tm g`). -/
theorem cgemvStrip_evalAt_get (conjA : Bool) (tm : Nat) (I K : Nat) (A x : BufView R (.vec 2)) (g : Nat)
    (odims : List Nat) (m : Fin tm) (c : Fin 2) :
    ((cgemvStrip conjA tm).evalAt (R := R) ((I : Int), ((K : Int), ())) (A, (x, ())) g odims)[(m, c)]
      = SmallTensor.getFlat (Cx.mulSum
          (fun k => Cx.conjIf conjA (A.read ((Gemm.tileStart I tm g + (m.val : Int)) * (K : Int) + (k : Int))))
          (fun k => x.read (k : Int)) K) c :=
  Internal.cgemvStrip_evalAt_get conjA tm I K A x g odims m c

/-- **What a work item of `cuntileV` computes**: for the entry `i` of a launch over `I` rows, `alpha` times the
pair of the strip `i / tm` at the position of `i` in that strip. -/
theorem cuntileV_evalAt (tm : Nat) (alpha : SmallTensor R h(2)) (T : BufView R .real) (I i : Nat) :
    (cuntileV tm).evalAt (R := R) (alpha, ()) (T, ()) i [I]
      = Cx.mul alpha (Cx.mk
          (T.read ((((i / tm : Nat) : Int) * (tm : Int) + ((i : Int) - Gemm.tileStart I tm (i / tm))) * 2))
          (T.read ((((i / tm : Nat) : Int) * (tm : Int) + ((i : Int) - Gemm.tileStart I tm (i / tm))) * 2 + 1))) :=
  Internal.cuntileV_evalAt tm alpha T I i

end Cx.Lemmas

end NumLean.KernelLang

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

section

variable {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

/-- **The scalars of the launch of the strips**: the scalar `c` of the pair `n` of the strip `(r, gx)` of
`Cx.strips`, at the position `tn * 2 * (r GX + gx) + (n * 2 + c)` with `GX = ⌈J / tn⌉` strips a row, is the
scalar `c` of the fold over `k` of the products of the entries of the row `r` of `A` and the column `start + n` of
`B` (of the batch element `r / I`). For every extent. -/
theorem getElem_strips (conjA conjB : Bool) (tn Rn I J K : Nat) (A B : AnyBuf R (.vec 2)) (r gx : Nat)
    (hr : r < Rn) (hgx : gx < (J + tn - 1) / tn) (n : Fin tn) (c : Fin 2)
    (hp : tn * 2 * (r * ((J + tn - 1) / tn) + gx) + (n.val * 2 + c.val)
      < axesSize [Rn, (J + tn - 1) / tn] * (tn * 2)) :
    (Cx.strips conjA conjB tn Rn I J K A B)[(⟨tn * 2 * (r * ((J + tn - 1) / tn) + gx) + (n.val * 2 + c.val), hp⟩ : Fin _)]
      = SmallTensor.getFlat (Cx.mulSum
          (fun k => Cx.conjIf conjA (A.view.read ((r : Int) * (K : Int) + (k : Int))))
          (fun k => Cx.conjIf conjB (B.view.read ((r : Int).tdiv (I : Int) * ((K : Int) * (J : Int))
            + (k : Int) * (J : Int) + (Gemm.tileStart J tn gx + (n.val : Int))))) K) c :=
  Internal.getElem_strips conjA conjB tn Rn I J K A B r gx hr hgx n c hp

/-- **The entries of the product by strips, in every model**: `alpha` times the fold over `k` of the products
`op(A[r, k]) * op(B[r / I, k, j])` of the entries of the two row-major operands (`Cx.mulSum`: unfused, in the
order of `k`). -/
theorem getElem_stripped (conjA conjB : Bool) (tn Rn I J K : Nat) (htn : 0 < tn) (hJ : tn ≤ J)
    (alpha : SmallTensor R h(2)) (A B : AnyBuf R (.vec 2)) (r : Fin Rn) (j : Fin J) :
    (Cx.stripped conjA conjB tn Rn I J K alpha A B)[(r, j)]
      = Cx.mul alpha (Cx.mulSum
          (fun k => Cx.conjIf conjA (A.view.read ((r.val : Int) * (K : Int) + (k : Int))))
          (fun k => Cx.conjIf conjB (B.view.read ((r.val : Int).tdiv (I : Int) * ((K : Int) * (J : Int))
            + (k : Int) * (J : Int) + (j.val : Int)))) K) :=
  Internal.getElem_stripped conjA conjB tn Rn I J K htn hJ alpha A B r j

/-- **The product by strips is the launch of `cgemmK`**: the same tensor, in every model and on every backend.
The entry `e = r J + j` of both is `alpha` times the fold `Cx.mulSum` of the terms
`op(A[r, k]) * op(B[r / I, k, j])`, `k < K`. For `0 < tn ≤ J`. -/
theorem stripped_eq (conjA conjB : Bool) (tn nb I J K : Nat) (htn : 0 < tn) (hJ : tn ≤ J)
    (alpha : SmallTensor R h(2)) (A B : AnyBuf R (.vec 2)) {N : Nat} (hN : nb * I * J = N) :
    (Cx.stripped conjA conjB tn (nb * I) I J K alpha A B).reindex (J := Fin N) hN
      = (cgemmK conjA conjB).runArr ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) (Fin N) :=
  Internal.stripped_eq conjA conjB tn nb I J K htn hJ alpha A B hN

end

section

variable {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

/-- **The scalars of the launch of the strips of the matrix-vector product**: the scalar `c` of the pair `m` of
the strip `gy` of `Cx.vstrips`, at the position `tm * 2 * gy + (m * 2 + c)`. -/
theorem getElem_vstrips (conjA : Bool) (tm I K : Nat) (A x : AnyBuf R (.vec 2)) (gy : Nat)
    (hgy : gy < (I + tm - 1) / tm) (m : Fin tm) (c : Fin 2)
    (hp : tm * 2 * gy + (m.val * 2 + c.val) < axesSize [(I + tm - 1) / tm] * (tm * 2)) :
    (Cx.vstrips conjA tm I K A x)[(⟨tm * 2 * gy + (m.val * 2 + c.val), hp⟩ : Fin _)]
      = SmallTensor.getFlat (Cx.mulSum
          (fun k => Cx.conjIf conjA (A.view.read ((Gemm.tileStart I tm gy + (m.val : Int)) * (K : Int) + (k : Int))))
          (fun k => x.view.read (k : Int)) K) c :=
  Internal.getElem_vstrips conjA tm I K A x gy hgy m c hp

/-- **The product by strips of rows is the launch of `cgemvK`**: the same tensor, in every model and on every
backend. The entry `i` of both is `alpha` times the fold `Cx.mulSum` of the terms `op(A[i, k]) * x[k]`, `k < K`.
For `0 < tm ≤ I`. -/
theorem vstripped_eq (conjA : Bool) (tm I K : Nat) (htm : 0 < tm) (hI : tm ≤ I) (alpha : SmallTensor R h(2))
    (A x : AnyBuf R (.vec 2)) :
    Cx.vstripped conjA tm I K alpha A x
      = (cgemvK conjA).runArr ((K : Int), (alpha, ())) (A, (x, ())) (Fin I) :=
  Internal.vstripped_eq conjA tm I K htm hI alpha A x

end

end Cx.Lemmas

end NumLean.KernelLang
