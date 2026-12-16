/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib.Strip
public import NumLean.Kernel.Complex.Ops.Products

/-!
# The complex products by strips

The matrix product and the matrix-vector product of a complex scalar for a CPU (`Complex/Lib/Strip.lean`): `tn` consecutive entries
of a row of the product side by side, `tm` consecutive rows of the matrix-vector product side by side, each entry the fold of
`cgemmK`, `cgemvK` in its order. **The same tensors as the plain products** `Ops.cgemmNew`, `cgemm`, `cgemvNew`, `cgemv`
(`Ops.Lemmas.cgemmNewByStrips_eq`, … in `Complex/Ops/StripsLemmas.lean`), several times faster.

Each takes the strips it may use, widest first: the first that the product has room for runs (`Cx.pickStrip`, `Cx.pickVStrip`);
a product without room for any is the plain one, entry by entry. An operand is gathered only when its layout is not plain
(`Cx.gather`).

| operation | the arguments of |
|---|---|
| `cgemvNewByStrips`, `cgemvByStrips` | `tensorGemvNew`, `tensorGemv` |
| `cgemmNewByStrips`, `cgemmByStrips` | `tensorGemmNew`, `tensorGemm` |

`cgemvNewByStripsPairs`, `cgemmNewByStripsPairs`: the fresh products as buffers of `real[2]`.

Proof obligation kept here: `Lemmas.numel_rows` (the entries of a batched product, for the type of `cgemmNewByStripsPairs`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **The strips of a product with `J` columns**: the first of the list whose strip is not wider than the product; none when no
strip fits. -/
def Cx.pickStrip (l : List Cx.Strip) (J : Nat) : Option Cx.Strip :=
  l.find? fun S => decide (S.tn ≤ J)

/-- **The strips of a matrix-vector product with `I` rows**: the first of the list whose strip is not higher than the product; none
when no strip fits. -/
def Cx.pickVStrip (l : List Cx.VStrip) (I : Nat) : Option Cx.VStrip :=
  l.find? fun S => decide (S.tm ≤ I)

namespace Ops

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

section Gemv

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The fresh product `alpha * op(A) x` as a row-major buffer of `real[2]` over `rows`, by strips of rows when the product has
room for one, else row by row (`cgemvNewPairs`). -/
@[jit_unfold]
def cgemvNewByStripsPairs (strips : List Cx.VStrip) {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    Tensor (SmallTensor R h(2)) (Fin rows.numel) :=
  match Cx.pickVStrip strips rows.numel with
  | some S =>
    Cx.vstripped conjA S.tm rows.numel cols.numel (Cx.toPair alpha)
      (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) A) amap))
      (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) x) xmap)) (S.strip conjA) (S.strip_eq conjA) S.untile S.untile_eq
  | none => cgemvNewPairs conjA alpha A amap x xmap

/-- The fresh complex matrix-vector product `alpha * op(A) x` by strips of rows, row-major over `rows`: `cgemvNew`. -/
@[jit_unfold]
def cgemvNewByStrips (strips : List Cx.VStrip) {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    Tensor K (Fin rows.numel) :=
  Cx.ofPairs (cgemvNewByStripsPairs strips conjA alpha A amap x xmap)

/-- `y := alpha * op(A) x + beta * y` on complex tensors through layouts of any rank, the product by strips of rows: `cgemv`. -/
@[jit_unfold]
def cgemvByStrips (strips : List Cx.VStrip) {an xn yn : Nat} (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn)) (hy : ymap.Injective) : Tensor K (Fin yn) :=
  cscatterOpt beta (cgemvNewByStripsPairs strips conjA alpha A amap x xmap) y ymap hy

end Gemv

section Gemm

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- The batched product has the entries of `nb * I` rows of `J` entries. (For the type of `cgemmNewByStripsPairs`.) -/
theorem Lemmas.numel_rows : bs.numel * is.numel * js.numel = (bs.prod (is.prod js)).numel := by
  show _ = bs.numel * (is.numel * js.numel)
  exact Nat.mul_assoc _ _ _

/-- The fresh batched product as a row-major buffer of `real[2]` over `bs x (is x js)`, by strips of a row when the product has
room for one, else entry by entry (`cgemmNewPairs`). -/
@[jit_unfold]
def cgemmNewByStripsPairs (strips : List Cx.Strip) {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    Tensor (SmallTensor R h(2)) (Fin (bs.prod (is.prod js)).numel) :=
  match Cx.pickStrip strips js.numel with
  | some S =>
    (Cx.stripped conjA conjB S.tn (bs.numel * is.numel) is.numel js.numel ks.numel (Cx.toPair alpha)
      (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) A) amap))
      (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) B) bmap))
      (S.strip conjA conjB) (S.strip_eq conjA conjB) S.untile S.untile_eq).reindex
        (J := Fin (bs.prod (is.prod js)).numel) Lemmas.numel_rows
  | none => cgemmNewPairs conjA conjB alpha A amap B bmap

/-- The fresh batched complex matrix product `alpha * op(A[b]) op(B[b])` by strips, row-major over `bs x (is x js)`:
`cgemmNew`. -/
@[jit_unfold]
def cgemmNewByStrips (strips : List Cx.Strip) {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) : Tensor K (Fin (bs.prod (is.prod js)).numel) :=
  Cx.ofPairs (cgemmNewByStripsPairs strips conjA conjB alpha A amap B bmap)

/-- `C[b] := alpha * op(A[b]) op(B[b]) + beta * C[b]` on complex tensors through layouts of any rank, the product by strips:
`cgemm`. -/
@[jit_unfold]
def cgemmByStrips (strips : List Cx.Strip) {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) : Tensor K (Fin cn) :=
  cscatterOpt beta (cgemmNewByStripsPairs strips conjA conjB alpha A amap B bmap) C cmap hc

end Gemm

end Ops

end NumLean.KernelLang
