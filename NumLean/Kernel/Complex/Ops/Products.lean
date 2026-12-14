/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib.Dense
public import NumLean.Kernel.Complex.Ops
public import NumLean.Mathlib.Algebra.Star.StarIf
public import NumLean.Kernel.Run.ElemKernel
public import NumLean.Kernel.Run.Layout

/-!
# Complex operations through NumLean's layouts of any rank: products and reductions

The complex counterparts of `Ops.axpySelf` (`Ops/Update.lean`), `Ops/Ger.lean`, `Ops/Gemv.lean` and `Ops/Gemm.lean`,
on tensors of a complex scalar `K` over its real scalar `R`, **in the order of NumLean's specification**: with
`Complex/Ops.lean` these are the methods of `Cx.tensorRingOps`, which the host compiles. An operand is gathered
through its layout into a fresh row-major buffer, a per-element kernel of `Complex/Lib/Dense.lean` computes a fresh
row-major result, and one update in place puts it into the destination layout.

On pairs:

* `Cx.gather P xmap`: the entries a layout selects from a buffer of `real[2]`, row-major (one launch of
  `cgatherN`);
* `Cx.outer alpha u v N`: the outer product of two row-major vectors (one launch of `couterK`);
* `cgerFlatMat`: the rank-one update of the flat storage of a matrix, one launch of `cgerS` over its entries.

On tensors of the complex scalar, in the namespace `Ops`:

* updates: `cupdRow op a P ys ymap hy` is `ys[ymap t] := op(a, ys[ymap t], P[t])` for a row-major operand `P`
  (`cupd` with the row-major layout of the operand); `cscatterOpt beta P ys ymap hy` puts a row-major result into
  a destination: for `beta = none` the destination is not read (the update `set`), for `beta = some β` the new
  entry is `P[t] + β * ys[ymap t]` (the update `xpby`), the order of NumLean's specification;
  `caxpySelf a data src dst hd` is `data[dst t] := data[dst t] + a * data[src t]`, the arguments of
  `tensorAxpySelf` (the source is gathered first: the update reads the old contents);
* reductions: `cdot xs xmap ys ymap`, the sesquilinear dot product `∑ star xs[xmap t] * ys[ymap t]` (the arguments
  of `tensorDot`), and `csum xs xmap` (the arguments of `tensorSum`). The operands are gathered and one work item
  folds them in the order of the specification, so the fold is not parallel; the parallel reductions are
  `csumByLanes` and `cdotByLanes` (`Complex/Ops/Lanes.lean`), which add in another order;
* the rank-one update: `cger alpha x xmap y ymap A amap ha`, which adds `alpha * x[xmap i] * y[ymap j]` to
  `A[amap (i, j)]`, the arguments of `tensorGer` (the outer product row-major, then the update `add`);
  `cgerByEntry`, the same tensor (`Ops.Lemmas.cgerByEntry_eq`) for a device backend: for a matrix one launch of
  `cgerS`, the vectors read through their layouts (`cgerByEntryMat`), else `cger`;
* the matrix-vector product: `cgemvNew conjA alpha A amap x xmap` and
  `cgemv conjA alpha beta A amap x xmap y ymap hy`, fresh and into a destination layout: the arguments of
  `tensorGemvNew` and `tensorGemv` (`cgemvNewPairs`: the fresh product as pairs; the kernel is `cgemvK conjA`);
* the matrix product: `cgemmNew conjA conjB alpha A amap B bmap` and
  `cgemm conjA conjB alpha beta A amap B bmap C cmap hc`, the batched product: the arguments of `tensorGemmNew`
  and `tensorGemm` (`cgemmNewPairs`; the kernel is `cgemmK conjA conjB`);
* the specifications on the complex scalar, with which the theorems are stated: `cdotSpec`, `csumSpec`,
  `cgemvEntry`, `cgemmEntry`, the left folds from `0` over the row-major order of the summation index.

The theorems are listed in `Complex/Ops/ProductsLemmas.lean` and proved in `Complex/Internal/Products.lean`.

Proof obligation kept here: `Lemmas.cgerS_dest_inj` (an injective layout of a matrix sends different work items of
`cgerFlatMat` to different entries). The other proofs the launches take are `Cx.Lemmas.cgerS_independent` and
`Cx.Lemmas.cgerS_inPlace` (`Complex/LibLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The complex entries a layout selects, as a fresh row-major buffer of `real[2]`: the entry `e` is the
entry of `P` the layout sends the index `fromFin e` to (`Cx.Lemmas.getElem_gather`). One launch of `cgatherN`. -/
@[jit_unfold]
def Cx.gather {q : Rank} {shape : Shape q} {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n))
    (xmap : Layout shape h(n)) : Tensor (SmallTensor R h(2)) (Fin shape.numel) :=
  (cgatherN (Layout.dims1 xmap).length).runArr (K := cgatherN.built (Layout.dims1 xmap).length)
    (Env.ints (Layout.ints1 xmap) _) (AnyBuf.ofTensorArr P, ()) (Fin shape.numel)

/-- The complex outer product of two row-major vectors, row-major: the entry `i J + j` is
`(alpha * u[i]) * v[j]`. One launch of `couterK`. -/
@[jit_unfold]
def Cx.outer {I J : Nat} (alpha : SmallTensor R h(2)) (u : Tensor (SmallTensor R h(2)) (Fin I))
    (v : Tensor (SmallTensor R h(2)) (Fin J)) (N : Nat) : Tensor (SmallTensor R h(2)) (Fin N) :=
  couterK.runArr (K := couterK.built) ((J : Int), (alpha, ())) (AnyBuf.ofTensorArr u, (AnyBuf.ofTensorArr v, ()))
    (Fin N)

/-- An injective layout of a matrix with `J` columns sends different work items `g < I * J` (the entry of the row
`g / J` and the column `g % J`) to different entries: the hypothesis of the independence of the launch of
`cgerFlatMat`. A proof obligation of that definition. -/
theorem Lemmas.cgerS_dest_inj {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) (hl : l.Injective) :
    ∀ g g' : Nat, g < I * J → g' < I * J →
      Layout.offZ l + ((g / J : Nat) : Int) * Layout.rowStride l + ((g % J : Nat) : Int) * Layout.colStride l
        = Layout.offZ l + ((g' / J : Nat) : Int) * Layout.rowStride l + ((g' % J : Nat) : Int) * Layout.colStride l →
      g = g' := by
  intro g g' hg hg' he
  have hJ : 0 < J := Nat.pos_of_ne_zero fun h => by simp [h] at hg
  have hq : ∀ t : Nat, t < I * J → t / J < I := fun t ht => Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  obtain ⟨h1, h2⟩ := Layout.Lemmas.mat_inj l hl _ _ _ _ (hq g hg) (Nat.mod_lt g hJ) (hq g' hg')
    (Nat.mod_lt g' hJ) he
  rw [← Nat.div_add_mod g J, ← Nat.div_add_mod g' J, h1, h2]

/-- `A := A + (alpha x) yᵀ` on the flat storage of a complex matrix, a work item per entry, in place: one
launch of `cgerS` over the two axes `I x J`, with the offsets and the strides of the three layouts. `x` and `y`
are buffers of `real[2]`; nothing is gathered. -/
@[jit_unfold]
def cgerFlatMat {I J an xn yn : Nat} (alpha : SmallTensor R h(2)) (x : Tensor (SmallTensor R h(2)) (Fin xn))
    (xmap : Layout (.leaf I) h(xn)) (y : Tensor (SmallTensor R h(2)) (Fin yn)) (ymap : Layout (.leaf J) h(yn))
    (A : Tensor R (Fin (an * 2))) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) :
    Tensor R (Fin (an * 2)) :=
  cgerS.runInPlace (K := cgerS.built)
    (alpha, (Layout.offZ xmap, (Layout.leafStride xmap, (Layout.offZ ymap, (Layout.leafStride ymap,
      (Layout.offZ amap, (Layout.rowStride amap, (Layout.colStride amap, ()))))))))
    (AnyBuf.ofTensor A, (AnyBuf.ofTensorArr x, (AnyBuf.ofTensorArr y, ()))) (Grid.ofDims [I, J]) .here
    (Cx.Lemmas.cgerS_independent _ _ _ _ _ _ _ _ _ _ _ I J (an * 2) (Lemmas.cgerS_dest_inj amap ha))
    (Cx.Lemmas.cgerS_inPlace _ _ _ _ _ _ _ _ _ _ _ I J (an * 2))

end Pairs

namespace Ops

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

section Update

variable {q : Rank} {shape : Shape q}

/-! ### Updates from a row-major operand -/

/-- `ys[ymap t] := op(a, ys[ymap t], P[t])` for a row-major operand `P`, in place: `cupd` with the row-major
layout of the operand. -/
@[jit_unfold]
def cupdRow (op : Cx.Op) {m : Nat} (a : K) (P : Tensor (SmallTensor R h(2)) (Fin shape.numel))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) : Tensor K (Fin m) :=
  cupd op a P (FinHTupleMap.rowMajorMap shape) ys ymap hymap

/-- A row-major operand into a destination layout, overwriting (`none`: the destination is not read) or
added to `β` times the destination (`some β`: `P[t] + β * ys[ymap t]`). -/
@[jit_unfold]
def cscatterOpt {m : Nat} (beta : Option K) (P : Tensor (SmallTensor R h(2)) (Fin shape.numel))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) : Tensor K (Fin m) :=
  match beta with
  | none => cupdRow .set (RCOps.make 0 0) P ys ymap hymap
  | some β => cupdRow .xpby β P ys ymap hymap

/-- `data[dst t] := data[dst t] + a * data[src t]` on a complex tensor: what NumLean's `tensorAxpySelf`
takes. The source is gathered first, so the update reads the old contents (the disjointness of the layouts is
not used). Two launches. -/
@[jit_unfold]
def caxpySelf {n : Nat} (a : K) (data : Tensor K (Fin n)) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) : Tensor K (Fin n) :=
  cupdRow .axpy a (Cx.gather (Cx.toPairs data) srcMap) data dstMap hd

/-! ### Reductions -/

/-- The sesquilinear dot product `∑ star xs[xmap t] * ys[ymap t]` of the entries two layouts select: what
NumLean's `tensorDot` takes (the first argument is conjugated). The operands are gathered and one work item
(`cdotK`) folds the products in the order of the indices: `cdotSpec`. -/
@[jit_unfold]
def cdot {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) : K :=
  Cx.ofPair ((cdotK.runArr (K := cdotK.built) ((shape.numel : Int), ())
    (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) xs) xmap),
      (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) ys) ymap), ())) (Fin 1))[(0 : Fin 1)])

/-- The sum of the entries a layout selects: what NumLean's `tensorSum` takes. The entries are gathered and
one work item (`csumK`) adds them in the order of the indices: `csumSpec`. -/
@[jit_unfold]
def csum {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : K :=
  Cx.ofPair ((csumK.runArr (K := csumK.built) ((shape.numel : Int), ())
    (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) xs) xmap), ()) (Fin 1))[(0 : Fin 1)])

end Update

section Ger

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-! ### The rank-one update -/

/-- `A := A + alpha x yᵀ` on complex tensors through layouts of any rank, in place: what NumLean's
`tensorGer` takes (no conjugation: the update is bilinear). The two vectors are gathered, the outer product is
computed row-major, and one update adds it to `A` through its layout. -/
@[jit_unfold]
def cger {an xn yn : Nat} (alpha : K) (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn)) (y : Tensor K (Fin yn))
    (ymap : Layout cols h(yn)) (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (ha : amap.Injective) : Tensor K (Fin an) :=
  cupdRow .add (RCOps.make 0 0)
    (Cx.outer (Cx.toPair alpha) (Cx.gather (Cx.toPairs (R := R) x) xmap) (Cx.gather (Cx.toPairs (R := R) y) ymap)
      (rows.prod cols).numel) A amap ha

/-- `A := A + alpha x yᵀ` on a complex matrix, a work item per entry, in place: the storage of `A` read as
pairs and updated by one launch of `cgerS` over the entries (`cgerFlatMat`), the vectors read through their
layouts. -/
@[jit_unfold]
def cgerByEntryMat {I J an xn yn : Nat} (alpha : K) (x : Tensor K (Fin xn)) (xmap : Layout (.leaf I) h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout (.leaf J) h(yn)) (A : Tensor K (Fin an))
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) : Tensor K (Fin an) :=
  Cx.ofFlatPairs (cgerFlatMat (Cx.toPair alpha) (Cx.toPairs (R := R) x) xmap (Cx.toPairs (R := R) y) ymap
    (Cx.flatPairs A) amap ha)

/-- `A := A + alpha x yᵀ` on complex tensors through layouts of any rank, in place, for a device backend: what
NumLean's `tensorGer` takes. For a matrix (`rows` and `cols` of one axis each) one launch over the entries, nothing
gathered (`cgerByEntryMat`); otherwise `cger`. It is `cger` (`Ops.Lemmas.cgerByEntry_eq`). -/
@[jit_unfold]
def cgerByEntry {an xn yn : Nat} (alpha : K) (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn)) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) : Tensor K (Fin an) :=
  match rr, rows, rc, cols, xmap, ymap, amap, ha with
  | _, .leaf _, _, .leaf _, xmap, ymap, amap, ha => cgerByEntryMat alpha x xmap y ymap A amap ha
  | _, _, _, _, xmap, ymap, amap, ha => cger alpha x xmap y ymap A amap ha

/-! ### The matrix-vector product -/

/-- The fresh product `alpha * op(A) x` as a row-major buffer of `real[2]` over `rows`: the operands gathered, then
one launch of `cgemvK conjA`. -/
@[jit_unfold]
def cgemvNewPairs {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    Tensor (SmallTensor R h(2)) (Fin rows.numel) :=
  (cgemvK conjA).runArr (K := cgemvK.built conjA) ((cols.numel : Int), (Cx.toPair alpha, ()))
    (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) A) amap),
      (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) x) xmap), ())) (Fin rows.numel)

/-- The fresh complex matrix-vector product `alpha * op(A) x`, row-major over `rows`: what NumLean's
`tensorGemvNew` takes; `op` conjugates the entries of `A` when `conjA` is set. Its entries are `cgemvEntry`. -/
@[jit_unfold]
def cgemvNew {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    Tensor K (Fin rows.numel) :=
  Cx.ofPairs (cgemvNewPairs conjA alpha A amap x xmap)

/-- `y := alpha * op(A) x + beta * y` on complex tensors through layouts of any rank: what NumLean's
`tensorGemv` takes. The fresh product, then one update that puts it into `y` through `ymap`. -/
@[jit_unfold]
def cgemv {an xn yn : Nat} (conjA : Bool) (alpha : K) (beta : Option K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn)) (hy : ymap.Injective) : Tensor K (Fin yn) :=
  cscatterOpt beta (cgemvNewPairs conjA alpha A amap x xmap) y ymap hy

end Ger

section Gemm

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-! ### The matrix product -/

/-- The fresh batched product as a row-major buffer of `real[2]` over `bs x (is x js)`: the operands gathered, then
one launch of `cgemmK conjA conjB`. -/
@[jit_unfold]
def cgemmNewPairs {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    Tensor (SmallTensor R h(2)) (Fin (bs.prod (is.prod js)).numel) :=
  (cgemmK conjA conjB).runArr (K := cgemmK.built conjA conjB)
    ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), (Cx.toPair alpha, ()))))
    (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) A) amap),
      (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) B) bmap), ())) (Fin (bs.prod (is.prod js)).numel)

/-- The fresh batched complex matrix product `alpha * op(A[b]) op(B[b])`, row-major over `bs x (is x js)`:
what NumLean's `tensorGemmNew` takes; `op` conjugates the entries of the operand whose flag is set. Its entries are
`cgemmEntry`. -/
@[jit_unfold]
def cgemmNew {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) : Tensor K (Fin (bs.prod (is.prod js)).numel) :=
  Cx.ofPairs (cgemmNewPairs conjA conjB alpha A amap B bmap)

/-- `C[b] := alpha * op(A[b]) op(B[b]) + beta * C[b]` on complex tensors through layouts of any rank: what
NumLean's `tensorGemm` takes. The fresh product, then one update that puts it into `C` through `cmap`. -/
@[jit_unfold]
def cgemm {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) : Tensor K (Fin cn) :=
  cscatterOpt beta (cgemmNewPairs conjA conjB alpha A amap B bmap) C cmap hc

end Gemm

/-! ### The specifications on the complex scalar

The left folds from `0` over the row-major order of the summation index, which the kernels compute in every
model; the statements of the entries of the operations (`Ops.Lemmas.getElem_cgemvNew`, `cdot_eq_spec`, …). -/

section ReduceSpec

variable {q : Rank} {shape : Shape q}

/-- **The specification of `cdot`**: the left fold from `0` of `star xs[xmap t] * ys[ymap t]` over the indices `t`
in row-major order, on the complex scalar. -/
def cdotSpec {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) : K :=
  Fin.foldl shape.numel (fun acc e =>
    acc + star (xs.atLayout xmap (IndexType.fromFin e)) * ys.atLayout ymap (IndexType.fromFin e)) 0

/-- **The specification of `csum`**: the left fold from `0` of `xs[xmap t]` over the indices `t` in row-major
order, on the complex scalar. -/
def csumSpec {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : K :=
  Fin.foldl shape.numel (fun acc e => acc + xs.atLayout xmap (IndexType.fromFin e)) 0

end ReduceSpec

section GemvSpec

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **The specification of an entry of the matrix-vector product**: `alpha` times the left fold from `0` of
`op(A[amap (i, k)]) * x[xmap k]` over the column indices `k` in row-major order, on the complex scalar. -/
def cgemvEntry {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (i : FinHTuple rows) : K :=
  alpha * Fin.foldl cols.numel (fun acc k =>
    acc + starIf conjA (A.atLayout amap (i.prod (IndexType.fromFin k))) * x.atLayout xmap (IndexType.fromFin k)) 0

end GemvSpec

section GemmSpec

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- **The specification of an entry of the batched matrix product**: `alpha` times the left fold from `0` of
`op(A[amap (b, i, k)]) * op(B[bmap (b, k, j)])` over the indices `k` in row-major order, on the complex
scalar. -/
def cgemmEntry {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) : K :=
  alpha * Fin.foldl ks.numel (fun acc k =>
    acc + starIf conjA (A.atLayout amap (b.prod (i.prod (IndexType.fromFin k))))
      * starIf conjB (B.atLayout bmap (b.prod ((IndexType.fromFin k : FinHTuple ks).prod j)))) 0

end GemmSpec

end Ops

end NumLean.KernelLang
