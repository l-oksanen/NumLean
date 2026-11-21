module

public import NumLean.Kernel.Host.Front
public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Ops.Gemm
public import NumLean.Kernel.Ops.Gemv
public import NumLean.Kernel.Ops.Ger
public import NumLean.Kernel.Ops.Reduce
public import NumLean.Kernel.Ops.Scatter
public import NumLean.Kernel.Ops.Update

/-!
# Operations of `Ops/` with compiled launches

`Host.LibCodes R` is the compiled code of the kernels of the library at the scalar `R`: one `Host.Code` or
`Host.Family` per kernel that an operation of `NumLean/Kernel/Ops/` launches (`Host.codes32`, `Host.codes64` in
`Host/Lib.lean` are the two values).

An operation of `Ops/` is written with the launches of `KernelOps`. **Its compiled form is its text with every
launch replaced by the compiled launch** of `Host/Front.lean`, and takes the codes `L : Host.LibCodes R`. Written
here, as the first set and as the pattern for the rest:

| `Ops/` | compiled form |
|---|---|
| `Ops.axpyR` | `Host.Ops.axpyR L` |
| `sumPartials`, `Ops.sumPartialsR`, `Ops.sumR` | `Host.Ops.sumPartials L`, `sumPartialsR L`, `sumR L` |
| `dotPartials`, `Ops.dotPartialsR`, `Ops.dotR` | `Host.Ops.dotPartials L`, `dotPartialsR L`, `dotR L` |
| `Layout.gather` | `Host.Ops.gather L` |
| `Ops.scalAll`, `Ops.gemmNewR`, `Ops.gemmNewFast` | `Host.Ops.scalAll L`, `gemmNewR L`, `gemmNewFast L` |
| `Ops.scatterOp`, `Ops.scalR`, `Ops.mulR`, `Ops.axpySelfR` | `Host.Ops.scatterOp L`, `scalR L`, `mulR L`, `axpySelfR L` |
| `Ops.scatterR`, `Ops.scatterAddR`, `Ops.scatterOpt` | `Host.Ops.scatterR L`, `scatterAddR L`, `scatterOpt L` |
| `Ops.gemvRows`, `Ops.gemvNewR`, `Ops.gemvR` | `Host.Ops.gemvRows L`, `gemvNewR L`, `gemvR L` |
| `Ops.gerR` | `Host.Ops.gerR L` |
| `sliceT`, `placeT`, `Ops.gemmPart`, `Ops.gemmNewLoop`, `Ops.gemmNew`, `Ops.gemmR` | `Host.Ops.sliceT L`, `placeT L`, `gemmPart L`, `gemmNewLoop L`, `gemmNew L`, `gemmR L` |

Each is equal to the operation it copies, through any instance of `KernelOps R`
(`Host.Ops.Lemmas.axpyR_eq`, … in `Host/OpsLemmas.lean`), so every theorem about the operation holds for it.
Every operation behind `tensorRingOpsOfKernels` (`Ring/TensorRingOps.lean`) has its compiled form here;
`Host/Ring.lean` makes the `TensorRingOps` of them.

There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor NumLean.KernelLang.Ops

/-- **The compiled code of the kernels of the library** at the scalar `R`: every kernel that an operation of
`Ops/` launches. -/
structure LibCodes (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- `y := a x + y` through two layouts of `r` axes (`Ops.axpyR`). -/
  axpyN : Family (fun r => (axpyN r).toKernel) R
  /-- The update `op` through a layout of `r` axes (`Ops.scatterOp`: `scalR`, `axpySelfR`). -/
  scatterOpK : (op : Update.Op) → Family (fun r => (scatterOpK op r).toKernel) R
  /-- The entry-wise product through two layouts of `r` axes (`Ops.mulR`). -/
  mulK : Family (fun r => (mulK r).toKernel) R
  /-- The scatter through a layout of `r` axes (`Ops.scatterR`). -/
  scatterK : Family (fun r => (scatterK r).toKernel) R
  /-- The fused scatter-add through a layout of `r` axes (`Ops.scatterAddR`). -/
  scatterAddK : Family (fun r => (scatterAddK r).toKernel) R
  /-- The rank-one update through a layout of `r` axes (`Ops.gerR`). -/
  gerK : Family (fun r => (gerK r).toKernel) R
  /-- `y := a * y` (`Ops.scalAll`). -/
  scalS : Code scalS.toKernel R
  /-- A part put at its place (`placeT`). -/
  placeS : Code placeS.toKernel R
  /-- The partial sums of a vector (`sumPartials`). -/
  sumLanes8 : Code sumLanes8 R
  /-- The partial dot products of two vectors (`dotPartials`). -/
  dotLanes8 : Code dotLanes8 R
  /-- The partial sums through a layout of `r` axes (`Ops.sumPartialsR`). -/
  sumLanesN8 : Family sumLanesN8 R
  /-- The partial dot products through two layouts of `r` axes (`Ops.dotPartialsR`). -/
  dotLanesN8 : Family dotLanesN8 R
  /-- The rows of a matrix-vector product through a layout of `r` axes (`Ops.gemvRows`). -/
  gemvLanesN8 : Family gemvLanesN8 R
  /-- The entries a layout of `r` axes selects (`Layout.gather`). -/
  gatherK : Family (fun r => (gatherK r).toKernel) R
  /-- The batched matrix product, entry by entry (`Ops.gemmNewR`). -/
  gemmBatch : Code gemmBatch.toKernel R
  /-- A part taken out (`sliceT`). -/
  sliceK : Code sliceK.toKernel R
  /-- The register-blocked matrix product (`Ops.gemmNewFast`, `Ops.gemmPart`). -/
  gemmRegStd : Code gemmRegStd R

namespace Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {q : Rank} {shape : Shape q}

/-- `Ops.axpyR` with the compiled launch: **`y := a x + y` through two layouts of any shape**, in place. -/
def axpyR (L : LibCodes R) {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : R^[m] :=
  L.axpyN.runInPlaceS (axpyGrid xmap ymap).dims.length (a, Env.ints (axpyInts xmap ymap) _)
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (axpyGrid xmap ymap) .here
    (Update.Lemmas.axpyN_independent _ a _ _ _ _ m (Ops.Lemmas.axpy_posY_inj xmap ymap hymap))
    (Update.Lemmas.axpyN_inPlace _ a _ _ _ _ m)

/-- `sumPartials` with the compiled launch: the partial sums of `x` over `G` groups of `256` lanes. -/
def sumPartials (L : LibCodes R) (G : Nat) {n : Nat} (x : R^[n]) (zero : R^[G]) : R^[G] :=
  L.sumLanes8.run ((n : Int), (((G * 2 ^ 8 : Nat) : Int), ())) (AnyBuf.ofTensor x, ()) [G] zero
    (Reduce.Lemmas.sum_independent 8 _ _ _ G G)

/-- `Ops.sumPartialsR` with the compiled launch: the partial sums of the entries of a layout. -/
def sumPartialsR (L : LibCodes R) (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G]) :
    R^[G] :=
  L.sumLanesN8.run (Layout.dims1 xmap).length
    ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (Layout.ints1 xmap) _))
    (AnyBuf.ofTensor xs, ()) [G] zero (Reduce.Lemmas.sumN_independent 8 _ _ _ _ _ G G)

/-- `Ops.sumR` with the compiled launches: **the sum of the entries of a layout of any shape**. -/
def sumR (L : LibCodes R) (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G])
    (zero1 : R^[1]) : R^[1] :=
  sumPartials L 1 (sumPartialsR L G xs xmap zero) zero1

/-- `dotPartials` with the compiled launch: the partial dot products of `x` and `y` over `G` groups. -/
def dotPartials (L : LibCodes R) (G : Nat) {n : Nat} (x y : R^[n]) (zero : R^[G]) : R^[G] :=
  L.dotLanes8.run ((n : Int), (((G * 2 ^ 8 : Nat) : Int), ())) (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ())) [G]
    zero (Reduce.Lemmas.dot_independent 8 _ _ _ _ G G)

/-- `Ops.dotPartialsR` with the compiled launch: the partial dot products of the entries of two layouts. -/
def dotPartialsR (L : LibCodes R) (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[G]) : R^[G] :=
  L.dotLanesN8.run (dotDims xmap ymap).length
    ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (dotInts xmap ymap) _))
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [G] zero (Reduce.Lemmas.dotN_independent 8 _ _ _ _ _ _ G G)

/-- `Ops.dotR` with the compiled launches: **the dot product of the entries of two layouts of any shape**. -/
def dotR (L : LibCodes R) (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[G]) (zero1 : R^[1]) : R^[1] :=
  sumPartials L 1 (dotPartialsR L G xs xmap ys ymap zero) zero1

/-- `Layout.gather` with the compiled launch: **the entries a layout selects, as a fresh row-major tensor**. -/
def gather (L : LibCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[shape.numel] :=
  L.gatherK.runE (Layout.dims1 xmap).length (Env.ints (Layout.ints1 xmap) _) (AnyBuf.ofTensor xs, ())
    (Fin shape.numel)

/-- `Ops.scalAll` with the compiled launch: `y := a * y`, every entry, in place. -/
def scalAll (L : LibCodes R) {m : Nat} (a : R) (y : R^[m]) : R^[m] :=
  scalS.runInPlaceHost L.scalS (a, (0, (1, ()))) (AnyBuf.ofTensor y, ()) m .here
    (Update.Lemmas.scalS_independent a 0 1 (by decide) _ m m) (Update.Lemmas.scalS_inPlace a 0 1 _ m m)

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- `Ops.gemmNewR` with the compiled launches: **the batched product through layouts of any rank**, into a fresh
row-major tensor. -/
def gemmNewR (L : LibCodes R) {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) : R^[(bs.prod (is.prod js)).numel] :=
  gemmBatch.runHost L.gemmBatch ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), (alpha, ()))))
    (AnyBuf.ofTensor (gather L A amap), (AnyBuf.ofTensor (gather L B bmap), ()))
    (Fin (bs.prod (is.prod js)).numel)

/-- `Ops.gemmNewFast` with the compiled launches: **the product without a batch, by the register-blocked
kernel**. -/
def gemmNewFast (L : LibCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (zero : R^[(bs.prod (is.prod js)).numel]) : R^[(bs.prod (is.prod js)).numel] :=
  scalAll L alpha
    (L.gemmRegStd.run ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), ())))
      (AnyBuf.ofTensor (gather L A amap), (AnyBuf.ofTensor (gather L B bmap), ()))
      [(is.numel + 128 - 1) / 128, (js.numel + 128 - 1) / 128] zero
      (Gemm.Lemmas.reg_independent 16 16 2 2 4 4 (by decide) (by decide) _ _ _ _ _ _ _ _))

/-! ### The updates through one layout, and the scatters -/

/-- `Ops.scatterOp` with the compiled launch: **an update of the entries of a destination layout from a row-major
operand**, in place. -/
def scatterOp (L : LibCodes R) {cn k : Nat} (op : Update.Op) (c : R) (P : R^[k]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) : R^[cn] :=
  (L.scatterOpK op).runInPlaceS (Layout.grid1 cmap).dims.length (c, Env.ints (Layout.ints0 cmap) _)
    (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here
    (Update.Lemmas.scatterOpN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (Update.Lemmas.scatterOpN_inPlace op _ c _ _ _ _ cn)

/-- `Ops.scalR` with the compiled launch: **`xs[xmap t] := a * xs[xmap t]`**. -/
def scalR (L : LibCodes R) {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    R^[n] :=
  scatterOp L .scal a (Tensor.ofFn (fun _ => 0) : R^[1]) xs xmap hx

/-- `Ops.mulR` with the compiled launch: **`ys[ymap t] := ys[ymap t] * xs[xmap t]`**. -/
def mulR (L : LibCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) : R^[m] :=
  L.mulK.runInPlaceS (axpyGrid xmap ymap).dims.length ((0 : R), Env.ints (axpyInts xmap ymap) _)
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (axpyGrid xmap ymap) .here
    (Update.Lemmas.scatterOp2N_independent .mul _ (0 : R) _ _ _ _ m (Ops.Lemmas.axpy_posY_inj xmap ymap hy))
    (Update.Lemmas.scatterOp2N_inPlace .mul _ (0 : R) _ _ _ _ m)

/-- `Ops.axpySelfR` with the compiled launches: **`data[dst t] := a * data[src t] + data[dst t]`**, the source
gathered first. -/
def axpySelfR (L : LibCodes R) {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) : R^[n] :=
  scatterOp L .axpy a (gather L data srcMap) data dstMap hd

/-- `Ops.scatterR` with the compiled launch: `C[cmap t] := P[t]`. -/
def scatterR (L : LibCodes R) {cn : Nat} (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) : R^[cn] :=
  L.scatterK.runS (Layout.grid1 cmap).dims.length (Env.ints (Layout.ints0 cmap) _) (AnyBuf.ofTensor P, ())
    (Layout.grid1 cmap) C
    (Update.Lemmas.scatterN_independent _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))

/-- `Ops.scatterAddR` with the compiled launch: `C[cmap t] := β * C[cmap t] + P[t]`, fused, in place. -/
def scatterAddR (L : LibCodes R) {cn : Nat} (beta : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) : R^[cn] :=
  L.scatterAddK.runInPlaceS (Layout.grid1 cmap).dims.length (beta, Env.ints (Layout.ints0 cmap) _)
    (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here
    (Update.Lemmas.scatterAddN_independent _ beta _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (Update.Lemmas.scatterAddN_inPlace _ beta _ _ _ _ cn)

/-- `Ops.scatterOpt` with the compiled launches: **a row-major tensor into a destination layout**, overwriting
(`none`) or added to `β` times the destination (`some β`). -/
def scatterOpt (L : LibCodes R) {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) : R^[cn] :=
  match beta with
  | none => scatterR L P C cmap hc
  | some β => scatterAddR L β P C cmap hc

/-! ### The matrix-vector product and the rank-one update -/

section

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The launch of `gemvRows` on the gathered vector `gx`. -/
def gemvRowsG (L : LibCodes R) {an : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (gx : R^[cols.numel]) (zero : R^[rows.numel]) : R^[rows.numel] :=
  L.gemvLanesN8.run (Layout.dims1 amap).length ((cols.numel : Int), Env.ints (Layout.ints1 amap) _)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor gx, ())) [rows.numel] zero
    (Reduce.Lemmas.gemvN_independent 8 _ _ _ _ _ rows.numel rows.numel)

/-- `Ops.gemvRows` with the compiled launches: the rows of `A x`, row-major over `rows`, into `zero`. -/
def gemvRows (L : LibCodes R) {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  gemvRowsG L A amap (gather L x xmap) zero

/-- `Ops.gemvNewR` with the compiled launches: the fresh product `alpha * A x`, row-major over `rows`. -/
def gemvNewR (L : LibCodes R) {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  scalAll L alpha (gemvRows L A amap x xmap zero)

/-- `Ops.gemvR` with the compiled launches: **`y := alpha A x + beta y` through layouts of any rank**. -/
def gemvR (L : LibCodes R) {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn])
    (ymap : Layout rows h(yn)) (hy : ymap.Injective) (zero : R^[rows.numel]) : R^[yn] :=
  scatterOpt L beta (gemvNewR L alpha A amap x xmap zero) y ymap hy

/-- The launch of `gerR` on the gathered vectors `gx`, `gy`. -/
def gerG (L : LibCodes R) {an : Nat} (alpha : R) (gx : R^[rows.numel]) (gy : R^[cols.numel]) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) : R^[an] :=
  L.gerK.runInPlaceS (Layout.grid1 amap).dims.length (alpha, Env.ints (gerInts amap) _)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor gx, (AnyBuf.ofTensor gy, ())))
    (Layout.grid1 amap) .here
    (Update.Lemmas.gerN_independent _ alpha _ _ _ _ _ an (Ops.Lemmas.ger_posA_inj amap ha))
    (Update.Lemmas.gerN_inPlace _ alpha _ _ _ _ _ an)

/-- `Ops.gerR` with the compiled launches: **`A := alpha x yᵀ + A` through layouts of any rank**, in place. -/
def gerR (L : LibCodes R) {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    R^[an] :=
  gerG L alpha (gather L x xmap) (gather L y ymap) A amap ha

end

/-! ### The products of a batch of large matrices, and into a destination layout -/

/-- `sliceT` with the compiled launch: the `len` entries of `x` from the position `off`, as a fresh tensor. -/
def sliceT (L : LibCodes R) {n : Nat} (off len : Nat) (x : R^[n]) : R^[len] :=
  sliceK.runHost L.sliceK ((off : Int), ()) (AnyBuf.ofTensor x, ()) (Fin len)

/-- `placeT` with the compiled launch: `y` with the `k` entries of `x` put at the positions
`off, …, off + k - 1`. -/
def placeT (L : LibCodes R) {k m : Nat} (off : Nat) (x : R^[k]) (y : R^[m]) : R^[m] :=
  placeS.runHost L.placeS ((off : Int), ()) (AnyBuf.ofTensor x, ()) k y (placeS.Lemmas.independent _ _ k m)

/-- The register-blocked product of two row-major matrices `I x K` and `K x J`, into `zero`. -/
def gemmReg (L : LibCodes R) (I J K : Nat) {na nb : Nat} (GA : R^[na]) (GB : R^[nb]) {m : Nat} (zero : R^[m]) :
    R^[m] :=
  L.gemmRegStd.run ((I : Int), ((J : Int), ((K : Int), ()))) (AnyBuf.ofTensor GA, (AnyBuf.ofTensor GB, ()))
    [(I + 128 - 1) / 128, (J + 128 - 1) / 128] zero
    (Gemm.Lemmas.reg_independent 16 16 2 2 4 4 (by decide) (by decide) _ _ _ _ _ _ _ _)

/-- `Ops.gemmPart` with the compiled launches: the product of the batch element `b`, by the register-blocked
kernel. -/
def gemmPart (L : LibCodes R) {na nb : Nat} (I J K : Nat) (GA : R^[na]) (GB : R^[nb]) (b : Nat)
    (zeroB : R^[I * J]) : R^[I * J] :=
  gemmReg L I J K (sliceT L (b * (I * K)) (I * K) GA) (sliceT L (b * (K * J)) (K * J) GB) zeroB

/-- `Ops.gemmNewLoop` with the compiled launches: **the batched product by the register-blocked kernel, one batch
element after the other**. -/
def gemmNewLoop (L : LibCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (zero : R^[(bs.prod (is.prod js)).numel]) : R^[(bs.prod (is.prod js)).numel] :=
  let GA := gather L A amap
  let GB := gather L B bmap
  let zeroB : R^[is.numel * js.numel] := sliceT L 0 (is.numel * js.numel) zero
  scalAll L alpha ((List.range bs.numel).foldl
    (fun (P : R^[(bs.prod (is.prod js)).numel]) b =>
      placeT L (b * (is.numel * js.numel)) (gemmPart L is.numel js.numel ks.numel GA GB b zeroB) P) zero)

/-- `Ops.gemmNew` with the compiled launches: **the product through layouts of any rank**, by the register-blocked
kernel when there is no batch or for every element of a batch of large matrices, else by the batched kernel. -/
def gemmNew (L : LibCodes R) {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (zero : R^[(bs.prod (is.prod js)).numel]) :
    R^[(bs.prod (is.prod js)).numel] :=
  if bs.numel = 1 then gemmNewFast L alpha A amap B bmap zero
  else if gemmLoopWorth is.numel js.numel ks.numel then gemmNewLoop L alpha A amap B bmap zero
  else gemmNewR L alpha A amap B bmap

/-- `Ops.gemmR` with the compiled launches: **the batched product into a destination layout**. -/
def gemmR (L : LibCodes R) {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective)
    (zero : R^[(bs.prod (is.prod js)).numel]) : R^[cn] :=
  scatterOpt L beta (gemmNew L alpha A amap B bmap zero) C cmap hc

end Ops

end NumLean.KernelLang.Host
