/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib.LanesLemmas
public import NumLean.Kernel.Complex.Lib.Lanes
public import NumLean.Kernel.Complex.Ops.Products
public import NumLean.Kernel.Ops.Gemv
public import NumLean.Kernel.Run.Layout
public import NumLean.Kernel.Run.Launch

/-!
# Complex reductions and the matrix-vector product through NumLean's layouts, in parallel

For a device backend: the operations of `Complex/Ops/Products.lean` whose kernels fold serially (`csum`, `cdot`,
`cgemvNew`, `cgemv`), on the lane kernels of `Complex/Lib/Lanes.lean` (lanes and the halving tree). The operands are
read through their layouts (nothing is gathered), every launch is into a fresh output (`Kernel.runNew`), and
`alpha` is a parameter of the kernel.

* `csumByLanes G xs xmap`: the sum of the entries a layout selects: the arguments of NumLean's `tensorSum` after
  the number of groups `G`, each of `2 ^ 8` lanes. One launch for one group (`csumLanesN8`,
  `csumPartialsByLanes 1`), else two: `csumLanesN8` over `G` groups, then the sum of the `G` values by one group
  (`Cx.sumPairs`). The result is the entry `0` of the fresh pairs read as complex scalars (`Cx.ofPairs`: the same
  storage), so a device returns a pending scalar on the buffer of the launch;
* `cdotByLanes G xs xmap ys ymap`: the sesquilinear dot product `∑ star xs[xmap t] * ys[ymap t]`: the arguments of
  `tensorDot`. One launch for one group (`cdotLanesN8`, `cdotPartialsByLanes 1`), else two (then `Cx.sumPairs`);
* `cgemvNewByLanes conjA alpha A amap x xmap lg`: the fresh product `alpha * op(A) x`, row-major over `rows`: the
  arguments of `tensorGemvNew`, then the number of lanes. One launch of `cgemvLanesNc conjA lg`: a group of
  `2 ^ lg` lanes per row, `lg = 8` unless given (`cgemvNewByLanesPairs` is the result as pairs);
* `cgemvByLanes conjA alpha beta A amap x xmap y ymap hy lg`: `y := alpha * op(A) x + beta * y`: the arguments of
  `tensorGemv`. Two launches: the fresh product, then the update that puts it into `y` through `ymap`
  (`cscatterOpt`: `set`, or `product + beta * y`);
* `cgemvRowL conjA A amap x xmap i lg`: the row `i` of the product before `alpha`, as the complex scalar of the
  tree over its lanes (the specification);
* `Cx.gemvInts amap xmap`: the integers of `cgemvLanesN` (the layout of `A`, then the layout of `x`); `Cx.idInts`:
  the integers of the identity layout of one axis (the second launch of a reduction).

**These are not the left folds of NumLean's specification**: what is added to what is fixed by the number of
entries, `G` and `lg` (lanes and a tree), so on floats the results differ from those of `csum`, … in the last
places. What holds: over `ℂ` they are NumLean's `TensorRingOps` methods, and on floats the rounding law
`LawfulRoundingComplexTensorRingOps` (`Complex/TensorRingOpsLemmas.lean`).

The theorems are listed in `Complex/Ops/LanesLemmas.lean` and proved in `Complex/Internal/LanesOps.lean`.

No theorem is kept here: the proofs the launches take are `Cx.Lemmas.csumLanesN_independent`,
`cdotLanesN_independent`, `cgemvLanesN_independent` (`Complex/Lib/LanesLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx

/-- The integers of the identity layout of one axis for `Expr.posAt` with `D = 0`, `B = 2`: offset `0`, stride
`1` (the entry at the row-major position `e` is at `e`). -/
def idInts : Nat → Int := fun j => if j = 3 then 1 else 0

/-- The integers of `cgemvLanesN` for the layouts of the matrix and of the vector: the `3 ra + 1` integers of
the layout of `A` on its normalised axes (`Layout.ints1`), then the `3 rx + 1` integers of the layout of `x`. -/
def gemvInts {ra rc : Rank} {rows : Shape ra} {cols : Shape rc} {an xn : Nat}
    (amap : Layout (.prod rows cols) h(an)) (xmap : Layout cols h(xn)) : Nat → Int :=
  fun j => if j < 3 * (Layout.dims1 amap).length + 1 then Layout.ints1 amap j
    else Layout.ints1 xmap (j - (3 * (Layout.dims1 amap).length + 1))

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The sum of `G` pairs by one group of `2 ^ 8` lanes: the second launch of a reduction (`csumLanesN8` on
the identity layout of one axis). The entry `0` is the tree over the lanes of the `G` pairs. -/
@[jit_unfold]
def sumPairs {G : Nat} (part : Tensor (SmallTensor R h(2)) (Fin G)) : Tensor (SmallTensor R h(2)) (Fin 1) :=
  pairsOfFlat ((csumLanesN8 1).runNew ((G : Int), (((1 * 2 ^ 8 : Nat) : Int), Env.ints idInts _))
    (AnyBuf.ofTensorArr part, ()) [1] (1 * 2) (Lemmas.csumLanesN_independent 8 _ _ _ _ _ 1 (1 * 2)))

end Pairs

end Cx

namespace Ops

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

section Reduce

variable {q : Rank} {shape : Shape q}

/-- The partial sums of the entries of a layout over `G` groups of `2 ^ 8` lanes, as `G` pairs: one launch of
`csumLanesN8` into a fresh output. -/
@[jit_unfold]
def csumPartialsByLanes (G : Nat) {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    Tensor (SmallTensor R h(2)) (Fin G) :=
  Cx.pairsOfFlat ((csumLanesN8 (Layout.dims1 xmap).length).runNew
    ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (Layout.ints1 xmap) _))
    (AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs), ()) [G] (G * 2)
    (Cx.Lemmas.csumLanesN_independent 8 _ _ _ _ _ G (G * 2)))

/-- The sum of the entries a layout selects, in parallel: what NumLean's `tensorSum` takes, after the number
of groups `G`. One group: one launch, its pair the result; else the partial sums of `G` groups of `2 ^ 8` lanes,
then their sum by one group: two launches. No gather; the result is the entry `0` of the fresh pairs read as
complex scalars (on a device a pending scalar on that buffer: no further launch). -/
@[jit_unfold]
def csumByLanes (G : Nat) {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : K :=
  (Cx.ofPairs (if G = 1 then csumPartialsByLanes (R := R) 1 xs xmap else Cx.sumPairs (csumPartialsByLanes (R := R) G xs xmap)))[(0 : Fin 1)]

/-- The partial dot products of the entries of two layouts over `G` groups of `2 ^ 8` lanes, as `G` pairs: one
launch of `cdotLanesN8` into a fresh output. -/
@[jit_unfold]
def cdotPartialsByLanes (G : Nat) {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) : Tensor (SmallTensor R h(2)) (Fin G) :=
  Cx.pairsOfFlat ((cdotLanesN8 (Layout.dims2 xmap ymap).length).runNew
    ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (dotInts xmap ymap) _))
    (AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs), (AnyBuf.ofTensorArr (Cx.toPairs (R := R) ys), ())) [G] (G * 2)
    (Cx.Lemmas.cdotLanesN_independent 8 _ _ _ _ _ _ G (G * 2)))

/-- The sesquilinear dot product `∑ star xs[xmap t] * ys[ymap t]`, in parallel: what NumLean's `tensorDot`
takes (the first argument is conjugated), after the number of groups `G`. One group: one launch; else the partial
products of `G` groups of `2 ^ 8` lanes, then their sum by one group: two launches. No gather; the result is the
entry `0` of the fresh pairs read as complex scalars. -/
@[jit_unfold]
def cdotByLanes (G : Nat) {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) : K :=
  (Cx.ofPairs (if G = 1 then cdotPartialsByLanes (R := R) 1 xs xmap ys ymap
    else Cx.sumPairs (cdotPartialsByLanes (R := R) G xs xmap ys ymap)))[(0 : Fin 1)]

end Reduce

section Gemv

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The row of the product by lanes, before `alpha`: the complex scalar of the tree over the lanes of the row
`i`. The entry of `cgemvNewByLanes` is `alpha` times it
(`Ops.Lemmas.getElem_cgemvNewByLanesPairs_row`): the specification of the lanes of a row, on the complex scalar. -/
def cgemvRowL {an xn : Nat} (conjA : Bool) (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) (i : FinHTuple rows) (lg : Nat := 8) : K :=
  Cx.ofPair (Cx.tree lg (fun v => Cx.laneMulAdd
    (fun e => Cx.conjIf conjA ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) A)).view.read
      (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length)
        (((IndexType.toFin i).val : Int) * (cols.numel : Int) + e))))
    (fun e => (AnyBuf.ofTensorArr (Cx.toPairs (R := R) x)).view.read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) e))
    (cols.numel : Int) ((2 ^ lg : Nat) : Int) (v : Int)) lg 0)

/-- The fresh product `alpha * op(A) x` as a row-major buffer of `real[2]` over `rows`: one launch of
`cgemvLanesNc conjA lg`, a group of `2 ^ lg` lanes per row, the operands read through their layouts. -/
@[jit_unfold]
def cgemvNewByLanesPairs {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) (lg : Nat := 8) :
    Tensor (SmallTensor R h(2)) (Fin rows.numel) :=
  Cx.pairsOfFlat ((cgemvLanesNc conjA lg (Layout.dims1 amap).length (Layout.dims1 xmap).length).runNew
    ((cols.numel : Int), (Cx.toPair alpha, Env.ints (Cx.gemvInts amap xmap) _))
    (AnyBuf.ofTensorArr (Cx.toPairs (R := R) A), (AnyBuf.ofTensorArr (Cx.toPairs (R := R) x), ()))
    [rows.numel] (rows.numel * 2)
    (Cx.Lemmas.cgemvLanesN_independent conjA lg _ _ _ _ _ _ _ rows.numel (rows.numel * 2)))

/-- The fresh complex matrix-vector product `alpha * op(A) x`, in parallel, row-major over `rows`: what
NumLean's `tensorGemvNew` takes, then the number of lanes; `op` conjugates the entries of `A` when `conjA` is set.
One launch of `cgemvLanesNc conjA lg`, `2 ^ lg` lanes per row. -/
@[jit_unfold]
def cgemvNewByLanes {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) (lg : Nat := 8) :
    Tensor K (Fin rows.numel) :=
  Cx.ofPairs (cgemvNewByLanesPairs conjA alpha A amap x xmap lg)

/-- `y := alpha * op(A) x + beta * y` on complex tensors through layouts of any rank, in parallel: what
NumLean's `tensorGemv` takes. The fresh product by lanes, then one update that puts it into `y` through `ymap`:
two launches. -/
@[jit_unfold]
def cgemvByLanes {an xn yn : Nat} (conjA : Bool) (alpha : K) (beta : Option K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn)) (hy : ymap.Injective) (lg : Nat := 8) : Tensor K (Fin yn) :=
  cscatterOpt beta (cgemvNewByLanesPairs conjA alpha A amap x xmap lg) y ymap hy

end Gemv

end Ops

end NumLean.KernelLang
