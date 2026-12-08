/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Ops.AxpySelf
public import NumLean.Kernel.Host.Ops.Gemv
public import NumLean.Kernel.Host.Ops.Ger
public import NumLean.Kernel.Host.Ops
public import NumLean.Kernel.Host.Ops.Reduce

/-!
# Launches on the operands themselves: the kernels of the vector operations

`Host.Direct R`: **the launches of the kernels of the library over one axis, on their operands** (scalars,
integers, tensors; no tuple, no list), at the scalar `R`, each with the law that it is the reference semantics of
its kernel. The instances at `Float32` and `Float64` (`Host/Lib/Direct.lean`) are the launches `X.launch<p>`,
`X.launchIn<p>` that `@[kernel_extern]` writes (`Host/Extern/Attr.lean`).

It is a class so that an operation written over it is compiled per scalar: at `Float64` a field is the launch of
that kernel, inlined, and the operation is the straight-line test of the launch and one call of the C.

The operations with these launches (the compiled operation by the launch on the operands for a shape of one axis,
for a matrix in `gerByRowsDirect`): `Host.Ops.axpyDirect`, `scalDirect`, `mulDirect`, `axpySelfDirect`,
`sumByChunksDirect`, `dotByChunksDirect`, `gerByRowsDirect`. They are the methods of the compiled structure
`Host.tensorRingOps` (`Host/Ring.lean`). A call large enough for several threads (`Host.LibCodes.team`) takes the
launch through the layout instead, whose groups run on the team (the launches on the operands run on the calling
thread). Each is the compiled operation of `Host/Ops.lean`, `Host/Ops/AxpySelf.lean`, `Host/Ops/Reduce.lean`
(`sumByChunksDense`, `dotByChunksDense`) or `Host/Ops/Ger.lean` it is named after, so it is the operation of
`Ops/` (`Host.Ops.Lemmas.axpyDirect_eq`, …, `Host/Ops/DirectLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor NumLean.KernelLang.Ops

/-- **The launches of the kernels of the library over one axis, on their operands**, at the scalar `R` (see the
module documentation). -/
class Direct (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- `y[oy + i sy] := a * x[ox + i sx] + y[oy + i sy]` for `i < e`, in place on `y`: `updN .axpy 1`. -/
  axpyLeaf : R → Int → Int → Int → Int → {m n : Nat} → R^[m] → R^[n] → Nat → R^[m]
  /-- `axpyLeaf` is the reference semantics of `updN .axpy 1`. -/
  axpyLeaf_eq : ∀ (a : R) (ox sx oy sy : Int) {m n : Nat} (y : R^[m]) (x : R^[n]) (e : Nat),
    axpyLeaf a ox sx oy sy y x e
      = (updN .axpy 1).toKernel.evalTensorAt (a, (ox, (sx, (oy, (sy, ())))))
          (AnyBuf.ofTensor y, (AnyBuf.ofTensor x, ())) [e] 0 y
  /-- `y[o + i s] := c * y[o + i s]` for `i < e`, in place on `y`: `scalN 1`, with the one buffer `y`. -/
  scalLeaf : R → Int → Int → {m : Nat} → R^[m] → Nat → R^[m]
  /-- `scalLeaf` is the reference semantics of `scalN 1`. -/
  scalLeaf_eq : ∀ (c : R) (o s : Int) {m : Nat} (y : R^[m]) (e : Nat),
    scalLeaf c o s y e = (scalN 1).toKernel.evalTensorAt (c, (o, (s, ()))) (AnyBuf.ofTensor y, ()) [e] 0 y
  /-- `y[oy + i sy] := y[oy + i sy] * x[ox + i sx]` for `i < e`, in place on `y`: `updN .mul 1` (its real
  parameter is not read). -/
  mulLeaf : R → Int → Int → Int → Int → {m n : Nat} → R^[m] → R^[n] → Nat → R^[m]
  /-- `mulLeaf` is the reference semantics of `updN .mul 1`. -/
  mulLeaf_eq : ∀ (z : R) (ox sx oy sy : Int) {m n : Nat} (y : R^[m]) (x : R^[n]) (e : Nat),
    mulLeaf z ox sx oy sy y x e
      = (updN .mul 1).toKernel.evalTensorAt (z, (ox, (sx, (oy, (sy, ())))))
          (AnyBuf.ofTensor y, (AnyBuf.ofTensor x, ())) [e] 0 y
  /-- `d[od + i sd] := a * d[os + i ss] + d[od + i sd]` for `i < e`, in place on `d`: `axpySelfN 1`. -/
  axpySelfLeaf : R → Int → Int → Int → Int → {n : Nat} → R^[n] → Nat → R^[n]
  /-- `axpySelfLeaf` is the reference semantics of `axpySelfN 1`. -/
  axpySelfLeaf_eq : ∀ (a : R) (os ss od sd : Int) {n : Nat} (d : R^[n]) (e : Nat),
    axpySelfLeaf a os ss od sd d e
      = (axpySelfN 1).toKernel.evalTensorAt (a, (os, (ss, (od, (sd, ()))))) (AnyBuf.ofTensor d, ()) [e] 0 d
  /-- The sum of the `N` entries of a layout of one axis, in the order of the host, into `zero1`: `sumChunkN4 1`
  over one group, with the integers of `Layout.ints1`. -/
  sumLeaf : Int → Int → Int → Int → Int → {n : Nat} → R^[n] → R^[1] → R^[1]
  /-- `sumLeaf` is the reference semantics of `sumChunkN4 1`. -/
  sumLeaf_eq : ∀ (N a0 a1 a2 a3 : Int) {n : Nat} (x : R^[n]) (zero1 : R^[1]),
    sumLeaf N a0 a1 a2 a3 x zero1
      = (sumChunkN4 1).evalTensorAt (N, (a0, (a1, (a2, (a3, ()))))) (AnyBuf.ofTensor x, ()) [1] 0 zero1
  /-- The dot product of the `N` entries of two layouts of one axis, in the order of the host, into `zero1`:
  `dotChunkN4 1` over one group, with the integers of `Ops.dotInts`. -/
  dotLeaf : Int → Int → Int → Int → Int → Int → Int → {n m : Nat} → R^[n] → R^[m] → R^[1] → R^[1]
  /-- `dotLeaf` is the reference semantics of `dotChunkN4 1`. -/
  dotLeaf_eq : ∀ (N a0 a1 a2 a3 a4 a5 : Int) {n m : Nat} (x : R^[n]) (y : R^[m]) (zero1 : R^[1]),
    dotLeaf N a0 a1 a2 a3 a4 a5 x y zero1
      = (dotChunkN4 1).evalTensorAt (N, (a0, (a1, (a2, (a3, (a4, (a5, ())))))))
          (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ())) [1] 0 zero1
  /-- `A := alpha x yᵀ + A` for a matrix, by rows, in place on `A`: `gerRows` on the grid of the `I` rows. -/
  gerRows : R → Int → Int → Int → Int → Int → Int → Int → Int → {an xn yn : Nat} → R^[an] → R^[xn] → R^[yn] →
    Nat → R^[an]
  /-- `gerRows` is the reference semantics of the kernel `gerRows`. -/
  gerRows_eq : ∀ (alpha : R) (J xo xs yo ys ao ar ac : Int) {an xn yn : Nat} (A : R^[an]) (x : R^[xn])
      (y : R^[yn]) (I : Nat),
    gerRows alpha J xo xs yo ys ao ar ac A x y I
      = KernelLang.gerRows.toKernel.evalTensorAt (alpha, (J, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))))
          (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) [I] 0 A
  /-- `A := alpha x yᵀ + A` for a matrix, by columns, in place on `A`: `gerCols` on the grid of the `J`
  columns. -/
  gerCols : R → Int → Int → Int → Int → Int → Int → Int → Int → {an xn yn : Nat} → R^[an] → R^[xn] → R^[yn] →
    Nat → R^[an]
  /-- `gerCols` is the reference semantics of the kernel `gerCols`. -/
  gerCols_eq : ∀ (alpha : R) (I xo xs yo ys ao ar ac : Int) {an xn yn : Nat} (A : R^[an]) (x : R^[xn])
      (y : R^[yn]) (J : Nat),
    gerCols alpha I xo xs yo ys ao ar ac A x y J
      = KernelLang.gerCols.toKernel.evalTensorAt (alpha, (I, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))))
          (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) [J] 0 A

namespace Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {q : Rank} {shape : Shape q}

/-! The calls that several threads run take the launch through the layout in a function of its own, not inlined
(`axpyThreaded`, …): the hot path of a small call (the launch on the operands) builds nothing for them
(`Tests/Kernel/Host/CallerIR.lean`). -/

/-- `Host.Ops.axpy` on the team of `L`, as a call. -/
@[specialize, noinline] def axpyThreaded (L : LibCodes R) {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective) : R^[m] :=
  axpy L a xs xmap ys ymap hymap

/-- `Host.Ops.scal` on the team of `L`, as a call. -/
@[specialize, noinline] def scalThreaded (L : LibCodes R) {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (hx : xmap.Injective) : R^[n] :=
  scal L a xs xmap hx

/-- `Host.Ops.mul` on the team of `L`, as a call. -/
@[specialize, noinline] def mulThreaded (L : LibCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) (hy : ymap.Injective) : R^[m] :=
  mul L xs xmap ys ymap hy

/-- `Host.Ops.axpySelf` on the team `t`, as a call. -/
@[specialize, noinline] def axpySelfThreaded (F : Family (fun r => (axpySelfN r).toKernel) R) {n : Nat} (a : R)
    (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) (t : Nat) : R^[n] :=
  axpySelf F a data srcMap dstMap hd h t

/-- `Host.Ops.axpy` by the launch on the operands for a shape of one axis: **`y := a x + y` through two
layouts**, in place. -/
@[specialize] def axpyDirect [Direct R] (L : LibCodes R) {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective) : R^[m] :=
  match q, shape, xmap, ymap, hymap with
  | _, .leaf e, xmap, ymap, hymap =>
    if e = 1 then axpy L a xs xmap ys ymap hymap
    else if 1 < L.team e then axpyThreaded L a xs xmap ys ymap hymap
    else Direct.axpyLeaf Rt a (Layout.offZ xmap) (Layout.leafStride xmap) (Layout.offZ ymap) (Layout.leafStride ymap) ys xs e
  | _, _, xmap, ymap, hymap => axpy L a xs xmap ys ymap hymap

/-- `Host.Ops.scal` by the launch on the operands for a shape of one axis: **`xs[xmap t] := a * xs[xmap t]`**. -/
@[specialize] def scalDirect [Direct R] (L : LibCodes R) {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (hx : xmap.Injective) : R^[n] :=
  match q, shape, xmap, hx with
  | _, .leaf e, xmap, hx =>
    if e = 1 then scal L a xs xmap hx
    else if 1 < L.team e then scalThreaded L a xs xmap hx
    else Direct.scalLeaf Rt a (Layout.offZ xmap) (Layout.leafStride xmap) xs e
  | _, _, xmap, hx => scal L a xs xmap hx

/-- `Host.Ops.mul` by the launch on the operands for a shape of one axis:
**`ys[ymap t] := ys[ymap t] * xs[xmap t]`**. -/
@[specialize] def mulDirect [Direct R] (L : LibCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) : R^[m] :=
  match q, shape, xmap, ymap, hy with
  | _, .leaf e, xmap, ymap, hy =>
    if e = 1 then mul L xs xmap ys ymap hy
    else if 1 < L.team e then mulThreaded L xs xmap ys ymap hy
    else Direct.mulLeaf Rt 0 (Layout.offZ xmap) (Layout.leafStride xmap) (Layout.offZ ymap) (Layout.leafStride ymap) ys xs e
  | _, _, xmap, ymap, hy => mul L xs xmap ys ymap hy

/-- `Host.Ops.axpySelf` by the launch on the operands for a shape of one axis:
**`data[dst t] := a * data[src t] + data[dst t]`**, one launch in place. -/
@[specialize] def axpySelfDirect [Direct R] (F : Family (fun r => (axpySelfN r).toKernel) R) {n : Nat} (a : R)
    (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) (team : Nat → Nat := fun _ => 1) : R^[n] :=
  match q, shape, srcMap, dstMap, hd, h with
  | _, .leaf e, srcMap, dstMap, hd, h =>
    if e = 1 then axpySelf F a data srcMap dstMap hd h
    else if 1 < team e then axpySelfThreaded F a data srcMap dstMap hd h (team e)
    else Direct.axpySelfLeaf Rt a (Layout.offZ srcMap) (Layout.leafStride srcMap) (Layout.offZ dstMap) (Layout.leafStride dstMap) data e
  | _, shape, srcMap, dstMap, hd, h => axpySelf F a data srcMap dstMap hd h (team shape.numel)

/-- `Host.Ops.sumByChunksDense` by the launch on the operands for a shape of one axis: **the sum of the entries of a
layout, in the order of the host** (a matrix stored by columns as its contiguous range). -/
@[inline] def sumByChunksDirect [Direct R] (C : ChunkCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) :
    R^[1] :=
  match q, shape, xmap with
  | _, .leaf e, xmap =>
    if e = 1 then sumByChunks C xs xmap
    else Direct.sumLeaf Rt (e : Int) 1 (e : Int) (Layout.offZ xmap) (Layout.leafStride xmap) xs (Tensor.replicate 0)
  | _, _, xmap => sumByChunksDense C xs xmap

/-- `Host.Ops.dotByChunksDense` by the launch on the operands for a shape of one axis: **the dot product of the
entries of two layouts, in the order of the host** (two matrices stored by columns as their ranges). -/
@[inline] def dotByChunksDirect [Direct R] (C : ChunkCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) : R^[1] :=
  match q, shape, xmap, ymap with
  | _, .leaf e, xmap, ymap =>
    if e = 1 then dotByChunks C xs xmap ys ymap
    else Direct.dotLeaf Rt (e : Int) 1 (e : Int) (Layout.offZ xmap) (Layout.leafStride xmap) (Layout.offZ ymap) (Layout.leafStride ymap)
      xs ys (Tensor.replicate 0)
  | _, _, xmap, ymap => dotByChunksDense C xs xmap ys ymap

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- `Host.Ops.gerByRowsMat` by the launches on the operands: **`A := alpha x yᵀ + A` for a matrix**, in place, by
rows when the stride of the columns is at most the stride of the rows, by columns otherwise; on several threads
the launch of `gerByRowsMat`. -/
@[specialize] def gerMatDirect [Direct R] (G : GerCodes R) (L : LibCodes R) {I J an xn yn : Nat} (alpha : R)
    (x : R^[xn]) (xmap : Layout (.leaf I) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf J) h(yn)) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf J)) h(an)) (ha : amap.Injective) : R^[an] :=
  if 1 < L.team (I * J) then gerByRowsMat G alpha x xmap y ymap A amap ha (L.team (I * J))
  else if Layout.colStride amap ≤ Layout.rowStride amap then
    Direct.gerRows Rt alpha (J : Int) (Layout.offZ xmap) (Layout.leafStride xmap) (Layout.offZ ymap) (Layout.leafStride ymap)
      (Layout.offZ amap) (Layout.rowStride amap) (Layout.colStride amap) A x y I
  else
    Direct.gerCols Rt alpha (I : Int) (Layout.offZ xmap) (Layout.leafStride xmap) (Layout.offZ ymap) (Layout.leafStride ymap)
      (Layout.offZ amap) (Layout.rowStride amap) (Layout.colStride amap) A x y J

/-- `Host.Ops.gerByRows` by the launches on the operands for a matrix: **`A := alpha x yᵀ + A`**, in place
(`gerMatDirect`), after the gather of a strided vector that `gerByRows` gathers (`gerGatherY`, `gerGatherX`). -/
@[specialize] def gerByRowsDirect [Direct R] (G : GerCodes R) (L : LibCodes R) {an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn)) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) : R^[an] :=
  match rr, rows, rc, cols, xmap, ymap, amap, ha with
  | _, .leaf I, _, .leaf J, xmap, ymap, amap, ha =>
    if gerGatherY G amap ymap then gerMatDirect G L alpha x xmap (gather L y ymap) (Layout.rowMajor (.leaf J)) A amap ha
    else if gerGatherX G amap xmap then
      gerMatDirect G L alpha (gather L x xmap) (Layout.rowMajor (.leaf I)) y ymap A amap ha
    else gerMatDirect G L alpha x xmap y ymap A amap ha
  | _, _, _, _, xmap, ymap, amap, ha => gerByRows G L alpha x xmap y ymap A amap ha

end Ops

end NumLean.KernelLang.Host
