module

public import NumLean.Kernel.Complex.Lib.Dense
public import NumLean.Kernel.Complex.Ops
public import NumLean.Mathlib.Algebra.Star.StarIf
public import NumLean.Kernel.Run.ElemKernel
public import NumLean.Kernel.Run.Layout

/-!
# Complex operations through NumLean's layouts of any rank: products and reductions

The complex counterparts of `Ops/Update.lean` (`axpySelfRef`), `Ops/Ger.lean`, `Ops/Gemv.lean` and `Ops/Gemm.lean`,
on tensors of a complex scalar `K` over its real scalar `R`. As for the real operations, an operand is gathered
through its layout into a fresh row-major buffer, a per-element kernel computes a fresh row-major result, and one
update in place puts it into the destination layout (`cupdRow`: `cupdK` with the row-major layout of the
operand).

* `Cx.gather P xmap`: the entries a layout selects from a buffer of `real[2]`, row-major (one launch of
  `cgatherN`);
* `cupdRow op a P ys ymap hy`: `ys[ymap t] := op(a, ys[ymap t], P[t])` for a row-major operand `P`;
* `caxpySelfR a data src dst hd`: `data[dst t] := data[dst t] + a * data[src t]`, the arguments of
  `tensorAxpySelf` (the source is gathered first: the update reads the old contents);
* `cgerR alpha x xmap y ymap A amap ha`: `A[amap (i, j)] := A[amap (i, j)] + alpha * x[xmap i] * y[ymap j]`, the
  arguments of `tensorGer` (`Cx.outer`: the outer product row-major, then the update `add`);
* `cgemvNewR conjA alpha A amap x xmap`, `cgemvR conjA alpha beta A amap x xmap y ymap hy`: the matrix-vector
  product, fresh and into a destination layout: the arguments of `tensorGemvNew` and `tensorGemv`;
* `cgemmNewR conjA conjB alpha A amap B bmap`, `cgemmR conjA conjB alpha beta A amap B bmap C cmap hc`: the
  batched matrix product: the arguments of `tensorGemmNew` and `tensorGemm`;
* `cdotR xs xmap ys ymap`: the sesquilinear dot product `∑ star xs[xmap t] * ys[ymap t]`, the arguments of
  `tensorDot`;
* `csumR xs xmap`: the sum of the selected entries, the arguments of `tensorSum`;
* `cgemvEntry`, `cgemmEntry`, `cdotSpec`, `csumSpec`: **the specifications on the complex scalar**: the left
  folds from `0` over the row-major order of the summation index, which the kernels compute in every model.

**The conjugation flags are Lean booleans of the kernel family** (`cgemvK conjA`, `cgemmK conjA conjB`): the
kernel that is launched has the conjugation or does not.

**`beta`.** With `beta = none` the destination is not read (the update `set`); with `beta = some β` the new
entry is `product + β * old` (the update `xpby`), the order of NumLean's specification.

**The reductions are one work item.** `cdotR` and `csumR` gather their operands (in parallel) and fold them in
the order of NumLean's specification by one work item, so they return its bits; the fold itself is not parallel.
A parallel sum would be two real sums (`Ops.sumRef`) over the flat storage, with the layouts `2 * xmap` and
`2 * xmap + 1`; it is not written here.

The theorems are listed in `Complex/Ops/ProductsLemmas.lean` and proved in `Complex/Internal/Products.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The complex entries a layout selects, as a fresh row-major buffer of `real[2]`**: the entry `e` is the
entry of `P` the layout sends the index `fromFin e` to (`Cx.Lemmas.getElem_gather`). One launch. -/
def Cx.gather {q : Rank} {shape : Shape q} {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n))
    (xmap : Layout shape h(n)) : Tensor (SmallTensor R h(2)) (Fin shape.numel) :=
  (cgatherN (Layout.dims1 xmap).length).runArrWith (cgatherN.built (Layout.dims1 xmap).length) rfl
    (Env.ints (Layout.ints1 xmap) _) (AnyBuf.ofTensorArr P, ()) (Fin shape.numel)

/-- **The complex outer product of two row-major vectors, row-major**: the entry `i J + j` is
`(alpha * u[i]) * v[j]`. One launch of `couterK`. -/
def Cx.outer {I J : Nat} (alpha : SmallTensor R h(2)) (u : Tensor (SmallTensor R h(2)) (Fin I))
    (v : Tensor (SmallTensor R h(2)) (Fin J)) (N : Nat) : Tensor (SmallTensor R h(2)) (Fin N) :=
  couterK.runArrWith couterK.built rfl ((J : Int), (alpha, ())) (AnyBuf.ofTensorArr u, (AnyBuf.ofTensorArr v, ()))
    (Fin N)

end Pairs

namespace Ops

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

section Update

variable {q : Rank} {shape : Shape q}

/-- **`ys[ymap t] := op(a, ys[ymap t], P[t])` for a row-major operand `P`**, in place: `cupdK` with the row-major
layout of the operand. -/
def cupdRow (op : Cx.Op) {m : Nat} (a : K) (P : Tensor (SmallTensor R h(2)) (Fin shape.numel))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) : Tensor K (Fin m) :=
  cupdK op a P (FinHTupleMap.rowMajorMap shape) ys ymap hymap

/-- **A row-major operand into a destination layout**, overwriting (`none`: the destination is not read) or
added to `β` times the destination (`some β`: `P[t] + β * ys[ymap t]`). -/
def cscatterOpt {m : Nat} (beta : Option K) (P : Tensor (SmallTensor R h(2)) (Fin shape.numel))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) : Tensor K (Fin m) :=
  match beta with
  | none => cupdRow .set (RCOps.make 0 0) P ys ymap hymap
  | some β => cupdRow .xpby β P ys ymap hymap

/-- **`data[dst t] := data[dst t] + a * data[src t]` on a complex tensor**: what NumLean's `tensorAxpySelf`
takes. The source is gathered first, so the update reads the old contents (the disjointness of the layouts is
not used). Two launches. -/
def caxpySelfR {n : Nat} (a : K) (data : Tensor K (Fin n)) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) : Tensor K (Fin n) :=
  cupdRow .axpy a (Cx.gather (Cx.toPairs data) srcMap) data dstMap hd

/-- **The specification of `cdotR`**: the left fold from `0` of `star xs[xmap t] * ys[ymap t]` over the indices `t`
in row-major order, on the complex scalar. -/
def cdotSpec {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) : K :=
  Fin.foldl shape.numel (fun acc e =>
    acc + star (xs.atLayout xmap (IndexType.fromFin e)) * ys.atLayout ymap (IndexType.fromFin e)) 0

/-- **The specification of `csumR`**: the left fold from `0` of `xs[xmap t]` over the indices `t` in row-major
order, on the complex scalar. -/
def csumSpec {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : K :=
  Fin.foldl shape.numel (fun acc e => acc + xs.atLayout xmap (IndexType.fromFin e)) 0

/-- **The sesquilinear dot product `∑ star xs[xmap t] * ys[ymap t]`** of the entries two layouts select: what
NumLean's `tensorDot` takes (the first argument is conjugated). The operands are gathered and one work item
folds the products in the order of the indices. -/
def cdotR {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) : K :=
  Cx.ofPair ((cdotK.runArrWith cdotK.built rfl ((shape.numel : Int), ())
    (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) xs) xmap),
      (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) ys) ymap), ())) (Fin 1))[(0 : Fin 1)])

/-- **The sum of the entries a layout selects**: what NumLean's `tensorSum` takes. The entries are gathered and
one work item adds them in the order of the indices. -/
def csumR {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : K :=
  Cx.ofPair ((csumK.runArrWith csumK.built rfl ((shape.numel : Int), ())
    (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) xs) xmap), ()) (Fin 1))[(0 : Fin 1)])

end Update

section Ger

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **`A := A + alpha x yᵀ` on complex tensors through layouts of any rank**, in place: what NumLean's
`tensorGer` takes (no conjugation: the update is bilinear). The two vectors are gathered, the outer product is
computed row-major, and one update adds it to `A` through its layout. -/
def cgerR {an xn yn : Nat} (alpha : K) (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn)) (y : Tensor K (Fin yn))
    (ymap : Layout cols h(yn)) (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (ha : amap.Injective) : Tensor K (Fin an) :=
  cupdRow .add (RCOps.make 0 0)
    (Cx.outer (Cx.toPair alpha) (Cx.gather (Cx.toPairs (R := R) x) xmap) (Cx.gather (Cx.toPairs (R := R) y) ymap)
      (rows.prod cols).numel) A amap ha

/-- **The specification of an entry of the matrix-vector product**: `alpha` times the left fold from `0` of
`op(A[amap (i, k)]) * x[xmap k]` over the column indices `k` in row-major order, on the complex scalar. -/
def cgemvEntry {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (i : FinHTuple rows) : K :=
  alpha * Fin.foldl cols.numel (fun acc k =>
    acc + starIf conjA (A.atLayout amap (i.prod (IndexType.fromFin k))) * x.atLayout xmap (IndexType.fromFin k)) 0

/-- The fresh product `alpha * op(A) x` as a row-major buffer of `real[2]` over `rows`. -/
def cgemvNewP {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    Tensor (SmallTensor R h(2)) (Fin rows.numel) :=
  (cgemvK conjA).runArrWith (cgemvK.built conjA) rfl ((cols.numel : Int), (Cx.toPair alpha, ()))
    (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) A) amap),
      (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) x) xmap), ())) (Fin rows.numel)

/-- **The fresh complex matrix-vector product `alpha * op(A) x`**, row-major over `rows`: what NumLean's
`tensorGemvNew` takes; `op` conjugates the entries of `A` when `conjA` is set. -/
def cgemvNewR {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    Tensor K (Fin rows.numel) :=
  Cx.ofPairs (cgemvNewP conjA alpha A amap x xmap)

/-- **`y := alpha * op(A) x + beta * y` on complex tensors through layouts of any rank**: what NumLean's
`tensorGemv` takes. The fresh product, then one update that puts it into `y` through `ymap`. -/
def cgemvR {an xn yn : Nat} (conjA : Bool) (alpha : K) (beta : Option K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn)) (hy : ymap.Injective) : Tensor K (Fin yn) :=
  cscatterOpt beta (cgemvNewP conjA alpha A amap x xmap) y ymap hy

end Ger

section Gemm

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

/-- The fresh batched product as a row-major buffer of `real[2]` over `bs x (is x js)`. -/
def cgemmNewP {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    Tensor (SmallTensor R h(2)) (Fin (bs.prod (is.prod js)).numel) :=
  (cgemmK conjA conjB).runArrWith (cgemmK.built conjA conjB) rfl
    ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), (Cx.toPair alpha, ()))))
    (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) A) amap),
      (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) B) bmap), ())) (Fin (bs.prod (is.prod js)).numel)

/-- **The fresh batched complex matrix product `alpha * op(A[b]) op(B[b])`**, row-major over `bs x (is x js)`:
what NumLean's `tensorGemmNew` takes; `op` conjugates the entries of the operand whose flag is set. -/
def cgemmNewR {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) : Tensor K (Fin (bs.prod (is.prod js)).numel) :=
  Cx.ofPairs (cgemmNewP conjA conjB alpha A amap B bmap)

/-- **`C[b] := alpha * op(A[b]) op(B[b]) + beta * C[b]` on complex tensors through layouts of any rank**: what
NumLean's `tensorGemm` takes. The fresh product, then one update that puts it into `C` through `cmap`. -/
def cgemmR {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) : Tensor K (Fin cn) :=
  cscatterOpt beta (cgemmNewP conjA conjB alpha A amap B bmap) C cmap hc

end Gemm

end Ops

end NumLean.KernelLang
