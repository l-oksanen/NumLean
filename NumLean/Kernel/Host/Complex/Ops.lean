/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib.Strip
public import NumLean.Kernel.Complex.LibLemmas
public import NumLean.Kernel.Complex.Ops
public import NumLean.Kernel.Complex.Ops.Products
public import NumLean.Kernel.Host.Compiled.Kernels
public import NumLean.Kernel.Host.Ops.Gemm
public import NumLean.Kernel.Host.Ops

/-!
# Complex operations with compiled launches

`Host.CxCodes R` is the compiled code of the complex kernels of the library at the real scalar `R`: one
`Host.Code` or `Host.Family` per kernel that an operation of `NumLean/Kernel/Complex/Ops.lean` and
`Complex/Ops/Products.lean` launches (`Host/Codes.lean`; `Host.cxCodes32`, `Host.cxCodes64` in `Host/Lib.lean` are the two values).

**The compiled form of a complex operation is its text with every launch replaced by the compiled launch**, as
`Host/Ops.lean` does for the real operations, and takes the codes `L : Host.CxCodes R`:

| `Complex/` | compiled form |
|---|---|
| `Cx.gather` | `Host.Cx.gather L` (always a launch), `Host.Cx.rowMajor L` (no launch for a plain layout) |
| `Cx.outer` | `Host.Cx.outer L` |
| `Ops.cupdFlat`, `Ops.cupd`, `Ops.cupdRow`, `Ops.cscatterOpt` | `Host.Ops.cupdFlat L`, `cupd L`, `cupdRow L`, `cscatterOpt L` |
| `Ops.caxpy`, `Ops.cmul`, `Ops.cscal`, `Ops.caxpySelf` | `Host.Ops.caxpy L`, `cmul L`, `cscal L`, `caxpySelf L` |
| `Ops.cger` | `Host.Ops.cger L` |
| `Ops.cgemvNewPairs`, `Ops.cgemvNew`, `Ops.cgemv` | `Host.Ops.cgemvNewPairs L` (by strips of rows, `Host.Cx.vstrippedH`, when a strip fits; else `Host.Ops.cgemvNewPK L`, row by row), `cgemvNew L`, `cgemv L` |
| `Ops.cgemmNewPairs`, `Ops.cgemmNew`, `Ops.cgemm` | `Host.Ops.cgemmNewPairs L` (by strips, `Host.Cx.strippedH`, when a strip fits; else `Host.Ops.cgemmNewPK L`, entry by entry), `cgemmNew L`, `cgemm L` |
| `Ops.cdot`, `Ops.csum` | `Host.Ops.cdot L`, `csum L` |

**The numbers of a launch are computed once**: a launch through layouts takes its grid and its integer
parameters from one normalisation of the axes (`Host.Ops.cupdWith`, `Host.Cx.gatherWith`, with the parameters
built from a list, `Env.ofList`), as the real operations do.

**An operand whose layout is row-major from position 0 and covers its storage is not gathered**
(`Host.Cx.rowMajor`: `Layout.plain`, `Run/Layout.lean`, a walk over the strides; the operand itself is then
the row-major buffer). Every operation that gathers an operand (`caxpySelf`, `cdot`, `csum`, `cger`, the
products) does it through `Host.Cx.rowMajor`: a product of whole row-major matrices, a dot product or a sum of
whole vectors launch the kernel on the storage of their operands, and a transposed, strided or sliced operand
costs one launch of `cgatherN` more.

**The matrix product runs by strips of a row** (`cgemmStrip`, `Complex/Lib/Strip.lean`) when the product has
at least the columns of a strip of `L.strips` (`Host.CxStrip`: one width of strip with its compiled kernels;
`Host.pickStrip`): `tn` sums side by side, each the fold of `cgemmK` in its order, so the same bits several times
faster. The strips are launched by the C with 64-bit integers, as every launch (`Host.Compiled.runAt`: from
that text the C compiler loads the consecutive entries of a row of `B` as vectors). A product with fewer columns runs
`cgemmK`, entry by entry. The matrix-vector product runs by strips of rows in the same way (`cgemvStrip`,
`Host.CxVStrip`, `Host.pickVStrip`, `L.vstrips`): `tm` rows side by side, each the fold of `cgemvK`.

The complex gather is launched by `Host.Family.runArrElemKernel` (`Host/Compiled/Kernels.lean`: a member of a family of per-element
kernels of small arrays).

Each is equal to the operation it copies, through any instance of `KernelOps R`
(`Host.Ops.Lemmas.caxpy_eq`, … in `Host/Complex/OpsLemmas.lean`), so every theorem about the operation holds for
it.

Proof obligation kept here: `Host.Ops.Lemmas.numel_rows` (the entries of a batched product, for the type of
`Host.Ops.cgemmNewPairs`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor NumLean.KernelLang.Ops

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {q : Rank} {shape : Shape q}

/-- The launch of `Cx.gather` on the axes `d` and the integers `l` of the layout. -/
@[specialize] def Cx.gatherWith (L : CxCodes R) {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n))
    (xmap : Layout shape h(n)) (d : List Nat) (_hd : d = Layout.dims1 xmap) (l : List Int)
    (_hl : (fun j => l.getD j 0) = Layout.ints1 xmap) : Tensor (SmallTensor R h(2)) (Fin shape.numel) :=
  L.cgatherN.runArrElemKernel d.length (Env.ofList l _) (AnyBuf.ofTensorArr P, ()) (Fin shape.numel)

/-- `Cx.gather` with the compiled launch: **the complex entries a layout selects, as a fresh row-major buffer of
`real[2]`**. -/
@[specialize] def Cx.gather (L : CxCodes R) {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n))
    (xmap : Layout shape h(n)) : Tensor (SmallTensor R h(2)) (Fin shape.numel) :=
  let ax := Layout.axes1 xmap
  let d := ax.map (·.1)
  Cx.gatherWith L P xmap d rfl (Layout.ints1List d (Layout.offZ xmap) (Axes.strides ax 0))
    (Layout.Lemmas.ints1List_ints1 xmap)

/-- **An operand as a row-major buffer of `real[2]`**: the operand itself when its layout is row-major from
position `0` (`Layout.plain`) and covers its storage, else its entries gathered through the layout (one launch).
The same tensor as `Cx.gather` (`Host.Cx.Lemmas.rowMajor_eq`). -/
@[specialize] def Cx.rowMajor (L : CxCodes R) {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n))
    (xmap : Layout shape h(n)) : Tensor (SmallTensor R h(2)) (Fin shape.numel) :=
  if h : Layout.plain xmap = true ∧ n = shape.numel then P.reindex (J := Fin shape.numel) h.2
  else Cx.gather L P xmap

/-- `Cx.outer` with the compiled launch: **the complex outer product of two row-major vectors, row-major**. -/
@[specialize] def Cx.outer (L : CxCodes R) {I J : Nat} (alpha : SmallTensor R h(2))
    (u : Tensor (SmallTensor R h(2)) (Fin I)) (v : Tensor (SmallTensor R h(2)) (Fin J)) (N : Nat) :
    Tensor (SmallTensor R h(2)) (Fin N) :=
  couterK.runArrHost L.couterK ((J : Int), (alpha, ())) (AnyBuf.ofTensorArr u, (AnyBuf.ofTensorArr v, ())) (Fin N)

/-- `Cx.strips` with the compiled launch: the scalars of the strips of the batched
product of two row-major operands. -/
@[specialize] def Cx.stripsH (S : CxStrip R) (conjA conjB : Bool) (Rn I J K : Nat) (A B : AnyBuf R (.vec 2)) :
    Tensor R (Fin (axesSize [Rn, (J + S.tn - 1) / S.tn] * (S.tn * 2))) :=
  (S.strip conjA conjB).run ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ())) [Rn, (J + S.tn - 1) / S.tn]
    (Tensor.ofFn fun _ => 0)
    (ElemKernel.Lemmas.independent_toKernel (cgemmStrip conjA conjB S.tn) _ _ _ _)
    (teamOf S.parFloor S.parTeam (4 * (Rn * J * K)))

/-- `Cx.stripped` with the compiled launches: **`alpha` times the batched complex matrix product of two row-major
operands, by strips**, over the `Rn = nb * I` rows and the `J` columns. -/
@[specialize] def Cx.strippedH (S : CxStrip R) (conjA conjB : Bool) (Rn I J K : Nat) (alpha : SmallTensor R h(2))
    (A B : AnyBuf R (.vec 2)) : Tensor (SmallTensor R h(2)) (Fin Rn × Fin J) :=
  (cuntile S.tn).runArrHost S.untile ((((J + S.tn - 1) / S.tn : Nat) : Int), (alpha, ()))
    (AnyBuf.ofTensor (Cx.stripsH S conjA conjB Rn I J K A B), ()) (Fin Rn × Fin J)

/-- `Cx.vstrips` with the compiled launch: the scalars of the strips of the
matrix-vector product. -/
@[specialize] def Cx.vstripsH (S : CxVStrip R) (conjA : Bool) (I K : Nat) (A x : AnyBuf R (.vec 2)) :
    Tensor R (Fin (axesSize [(I + S.tm - 1) / S.tm] * (S.tm * 2))) :=
  (S.strip conjA).run ((I : Int), ((K : Int), ())) (A, (x, ())) [(I + S.tm - 1) / S.tm]
    (Tensor.ofFn fun _ => 0) (ElemKernel.Lemmas.independent_toKernel (cgemvStrip conjA S.tm) _ _ _ _)
    (S.sched.team (4 * (I * K)))

/-- `Cx.vstripped` with the compiled launches: **`alpha` times the complex matrix-vector product of a row-major
matrix and a vector, by strips of rows**. -/
@[specialize] def Cx.vstrippedH (S : CxVStrip R) (conjA : Bool) (I K : Nat) (alpha : SmallTensor R h(2))
    (A x : AnyBuf R (.vec 2)) : Tensor (SmallTensor R h(2)) (Fin I) :=
  (cuntileV S.tm).runArrHost S.untile (alpha, ()) (AnyBuf.ofTensor (Cx.vstripsH S conjA I K A x), ()) (Fin I)

namespace Ops

/-- The launch of `cupdFlat` on the grid `g` and the integers `l` of the two layouts. -/
@[specialize] def cupdWith (L : CxCodes R) (op : Cx.Op) {n m k : Nat} (a : SmallTensor R h(2))
    (P : Tensor (SmallTensor R h(2)) (Fin k)) (xmap : Layout shape h(n)) (ys : Tensor R (Fin (m * 2)))
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (g : Grid) (hg : g = Layout.grid2 xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints2 xmap ymap) : Tensor R (Fin (m * 2)) :=
  (L.cupdN op).runInPlaceStoreKernel g.dims.length (a, Env.ofList l _) (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ())) g
    .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Cx.Lemmas.cupdN_independent op _ a _ _ _ (Layout.grid2 xmap ymap) (m * 2)
        (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Cx.Lemmas.cupdN_inPlace op _ a _ _ _ (Layout.grid2 xmap ymap) (m * 2))
    (L.team m)

/-- `Ops.cupdFlat` with the compiled launch: **`ys[ymap t] := op(a, ys[ymap t], P[xmap t])` on complex entries,
in place**, on the flat storage of `m` complex entries. The axes are normalised once, and not at all for a shape
of one axis (its grid and its integers are read from the layouts: `Layout.Lemmas.one_grid2`, `Layout.Lemmas.one_ints2`). -/
@[specialize] def cupdFlat (L : CxCodes R) (op : Cx.Op) {n m k : Nat} (a : SmallTensor R h(2))
    (P : Tensor (SmallTensor R h(2)) (Fin k)) (xmap : Layout shape h(n)) (ys : Tensor R (Fin (m * 2)))
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : Tensor R (Fin (m * 2)) :=
  match q, shape, xmap, ymap, hymap with
  | _, .leaf e, xmap, ymap, hymap =>
    if he : e = 1 then
      cupdWith L op a P xmap ys ymap hymap (Layout.grid2 xmap ymap) rfl
        ((Layout.offZ xmap :: Axes.strides (Layout.axes2 xmap ymap) 0) ++
          (Layout.offZ ymap :: Axes.strides (Layout.axes2 xmap ymap) 1)) rfl
    else
      cupdWith L op a P xmap ys ymap hymap ⟨e, [e], rfl⟩ (Layout.Lemmas.one_grid2 xmap ymap he)
        [Layout.offZ xmap, Layout.leafStride xmap, Layout.offZ ymap, Layout.leafStride ymap] (Layout.Lemmas.one_ints2 xmap ymap he)
  | _, shape, xmap, ymap, hymap =>
    let ax := Layout.axes2 xmap ymap
    cupdWith L op a P xmap ys ymap hymap (Grid.ofAxes shape.numel ax (Layout.grid2 xmap ymap).n_eq) rfl
      ((Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)) rfl

end Ops

end Pairs

namespace Ops

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]

section Update

variable {q : Rank} {shape : Shape q}

/-- `Ops.cupd` with the compiled launch: **`ys[ymap t] := op(a, ys[ymap t], P[xmap t])` on a complex tensor**,
in place. -/
@[specialize] def cupd (L : CxCodes R) (op : Cx.Op) {n m k : Nat} (a : K) (P : Tensor (SmallTensor R h(2)) (Fin k))
    (xmap : Layout shape h(n)) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    Tensor K (Fin m) :=
  Cx.ofFlatPairs (cupdFlat L op (Cx.toPair a) P xmap (Cx.flatPairs ys) ymap hymap)

/-- `Ops.caxpy` with the compiled launch: **`y := y + a x` on complex tensors through two layouts of any
shape**, in place. -/
@[specialize] def caxpy (L : CxCodes R) {n m : Nat} (a : K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) : Tensor K (Fin m) :=
  cupd L .axpy a (Cx.toPairs xs) xmap ys ymap hymap

/-- `Ops.cmul` with the compiled launch: **`ys[ymap t] := ys[ymap t] * xs[xmap t]` on complex tensors**, in
place. -/
@[specialize] def cmul (L : CxCodes R) {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) : Tensor K (Fin m) :=
  cupd L .mul (RCOps.make 0 0) (Cx.toPairs xs) xmap ys ymap hymap

/-- `Ops.cscal` with the compiled launch: **`xs[xmap t] := a * xs[xmap t]` on a complex tensor**, in place. -/
@[specialize] def cscal (L : CxCodes R) {n : Nat} (a : K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) : Tensor K (Fin n) :=
  cupd L .scal a (Tensor.replicate 0 : Tensor (SmallTensor R h(2)) (Fin 1)) xmap xs xmap hxmap

/-- `Ops.cupdRow` with the compiled launch: **`ys[ymap t] := op(a, ys[ymap t], P[t])` for a row-major operand**,
in place. -/
@[specialize] def cupdRow (L : CxCodes R) (op : Cx.Op) {m : Nat} (a : K)
    (P : Tensor (SmallTensor R h(2)) (Fin shape.numel)) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) : Tensor K (Fin m) :=
  cupd L op a P (FinHTupleMap.rowMajorMap shape) ys ymap hymap

/-- `Ops.cscatterOpt` with the compiled launch: **a row-major operand into a destination layout**, overwriting
(`none`) or added to `β` times the destination (`some β`). -/
@[specialize] def cscatterOpt (L : CxCodes R) {m : Nat} (beta : Option K)
    (P : Tensor (SmallTensor R h(2)) (Fin shape.numel)) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) : Tensor K (Fin m) :=
  match beta with
  | none => cupdRow L .set (RCOps.make 0 0) P ys ymap hymap
  | some β => cupdRow L .xpby β P ys ymap hymap

/-- `Ops.caxpySelf` with the compiled launches: **`data[dst t] := data[dst t] + a * data[src t]` on a complex
tensor**, the source gathered first. -/
@[specialize] def caxpySelf (L : CxCodes R) {n : Nat} (a : K) (data : Tensor K (Fin n))
    (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective) : Tensor K (Fin n) :=
  cupdRow L .axpy a (Cx.rowMajor L (Cx.toPairs data) srcMap) data dstMap hd

/-- `Ops.cdot` with the compiled launches: **the sesquilinear dot product `∑ star xs[xmap t] * ys[ymap t]`**. -/
@[specialize] def cdot (L : CxCodes R) {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) : K :=
  Cx.ofPair ((cdotK.runArrHost L.cdotK ((shape.numel : Int), ())
    (AnyBuf.ofTensorArr (Cx.rowMajor L (Cx.toPairs (R := R) xs) xmap),
      (AnyBuf.ofTensorArr (Cx.rowMajor L (Cx.toPairs (R := R) ys) ymap), ())) (Fin 1))[(0 : Fin 1)])

/-- `Ops.csum` with the compiled launches: **the sum of the entries a layout selects**. -/
@[specialize] def csum (L : CxCodes R) {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : K :=
  Cx.ofPair ((csumK.runArrHost L.csumK ((shape.numel : Int), ())
    (AnyBuf.ofTensorArr (Cx.rowMajor L (Cx.toPairs (R := R) xs) xmap), ()) (Fin 1))[(0 : Fin 1)])

end Update

section Ger

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- `Ops.cger` with the compiled launches: **`A := A + alpha x yᵀ` on complex tensors through layouts of any
rank**, in place. -/
@[specialize] def cger (L : CxCodes R) {an xn yn : Nat} (alpha : K) (x : Tensor K (Fin xn))
    (xmap : Layout rows h(xn)) (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn)) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) : Tensor K (Fin an) :=
  cupdRow L .add (RCOps.make 0 0)
    (Cx.outer L (Cx.toPair alpha) (Cx.rowMajor L (Cx.toPairs (R := R) x) xmap)
      (Cx.rowMajor L (Cx.toPairs (R := R) y) ymap) (rows.prod cols).numel) A amap ha

/-- `Ops.cgemvNewPairs` with the compiled launches, row by row (`cgemvK`): the fresh product `alpha * op(A) x` as a
row-major buffer of `real[2]` over `rows`. -/
@[specialize] def cgemvNewPK (L : CxCodes R) {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    Tensor (SmallTensor R h(2)) (Fin rows.numel) :=
  (cgemvK conjA).runArrHost (L.cgemvK conjA) ((cols.numel : Int), (Cx.toPair alpha, ()))
    (AnyBuf.ofTensorArr (Cx.rowMajor L (Cx.toPairs (R := R) A) amap),
      (AnyBuf.ofTensorArr (Cx.rowMajor L (Cx.toPairs (R := R) x) xmap), ())) (Fin rows.numel)

/-- `Ops.cgemvNewPairs` with the compiled launches: **the fresh product `alpha * op(A) x` as a row-major buffer of
`real[2]` over `rows`, by strips of rows** when the product has the rows of a strip of `L.vstrips`
(`Host.Cx.vstrippedH`), and row by row otherwise (`cgemvNewPK`). The same tensor either way
(`Host.Ops.Lemmas.cgemvNewPairs_eq`). -/
@[specialize] def cgemvNewPairs (L : CxCodes R) {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    Tensor (SmallTensor R h(2)) (Fin rows.numel) :=
  match pickVStrip L.vstrips rows.numel with
  | some S =>
    Cx.vstrippedH S conjA rows.numel cols.numel (Cx.toPair alpha)
      (AnyBuf.ofTensorArr (Cx.rowMajor L (Cx.toPairs (R := R) A) amap))
      (AnyBuf.ofTensorArr (Cx.rowMajor L (Cx.toPairs (R := R) x) xmap))
  | none => cgemvNewPK L conjA alpha A amap x xmap

/-- `Ops.cgemvNew` with the compiled launches: **the fresh complex matrix-vector product `alpha * op(A) x`**,
row-major over `rows`. -/
@[specialize] def cgemvNew (L : CxCodes R) {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    Tensor K (Fin rows.numel) :=
  Cx.ofPairs (cgemvNewPairs L conjA alpha A amap x xmap)

/-- `Ops.cgemv` with the compiled launches: **`y := alpha * op(A) x + beta * y` on complex tensors through
layouts of any rank**. -/
@[specialize] def cgemv (L : CxCodes R) {an xn yn : Nat} (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn))
    (xmap : Layout cols h(xn)) (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn)) (hy : ymap.Injective) :
    Tensor K (Fin yn) :=
  cscatterOpt L beta (cgemvNewPairs L conjA alpha A amap x xmap) y ymap hy

end Ger

section Gemm

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- The batched product has the entries of `nb * I` rows of `J` entries. (For the type of
`Host.Ops.cgemmNewPairs`.) -/
theorem Lemmas.numel_rows :
    bs.numel * is.numel * js.numel = (bs.prod (is.prod js)).numel := by
  show _ = bs.numel * (is.numel * js.numel)
  exact Nat.mul_assoc _ _ _

/-- `Ops.cgemmNewPairs` with the compiled launches, entry by entry (`cgemmK`): the fresh batched product as a
row-major buffer of `real[2]` over `bs x (is x js)`. -/
@[specialize] def cgemmNewPK (L : CxCodes R) {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    Tensor (SmallTensor R h(2)) (Fin (bs.prod (is.prod js)).numel) :=
  (cgemmK conjA conjB).runArrHost (L.cgemmK conjA conjB)
    ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), (Cx.toPair alpha, ()))))
    (AnyBuf.ofTensorArr (Cx.rowMajor L (Cx.toPairs (R := R) A) amap),
      (AnyBuf.ofTensorArr (Cx.rowMajor L (Cx.toPairs (R := R) B) bmap), ())) (Fin (bs.prod (is.prod js)).numel)

/-- `Ops.cgemmNewPairs` with the compiled launches: **the fresh batched product as a row-major buffer of `real[2]`
over `bs x (is x js)`, by strips of a row** when the product has the columns of a strip of `L.strips`
(`Host.Cx.strippedH`), and entry by entry otherwise (`cgemmNewPK`). The same tensor either way
(`Host.Ops.Lemmas.cgemmNewPairs_eq`). -/
@[specialize] def cgemmNewPairs (L : CxCodes R) {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    Tensor (SmallTensor R h(2)) (Fin (bs.prod (is.prod js)).numel) :=
  match pickStrip L.strips js.numel with
  | some S =>
    (Cx.strippedH S conjA conjB (bs.numel * is.numel) is.numel js.numel ks.numel (Cx.toPair alpha)
      (AnyBuf.ofTensorArr (Cx.rowMajor L (Cx.toPairs (R := R) A) amap))
      (AnyBuf.ofTensorArr (Cx.rowMajor L (Cx.toPairs (R := R) B) bmap))).reindex
        (J := Fin (bs.prod (is.prod js)).numel) Lemmas.numel_rows
  | none => cgemmNewPK L conjA conjB alpha A amap B bmap

/-- `Ops.cgemmNew` with the compiled launches: **the fresh batched complex matrix product
`alpha * op(A[b]) op(B[b])`**, row-major over `bs x (is x js)`. -/
@[specialize] def cgemmNew (L : CxCodes R) {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) : Tensor K (Fin (bs.prod (is.prod js)).numel) :=
  Cx.ofPairs (cgemmNewPairs L conjA conjB alpha A amap B bmap)

/-- `Ops.cgemm` with the compiled launches: **`C[b] := alpha * op(A[b]) op(B[b]) + beta * C[b]` on complex
tensors through layouts of any rank**. -/
@[specialize] def cgemm (L : CxCodes R) {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) : Tensor K (Fin cn) :=
  cscatterOpt L beta (cgemmNewPairs L conjA conjB alpha A amap B bmap) C cmap hc

end Gemm

end Ops

end NumLean.KernelLang.Host
