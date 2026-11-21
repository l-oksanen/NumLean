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

Each is equal to the operation it copies, through any instance of `KernelOps R`
(`Host.Ops.Lemmas.axpyR_eq`, … in `Host/OpsLemmas.lean`), so every theorem about the operation holds for it.
Not written yet: `scalR`, `mulR`, `axpySelfR`, `gemvR`, `gemvNewR`, `gerR`, `gemmNewLoop`, `gemmNew`, `gemmR`
(their kernels are compiled: the fields of `Host.LibCodes`).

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

end Ops

end NumLean.KernelLang.Host
