/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.LanesOps
public import NumLean.Kernel.Complex.Internal.LanesRounding

/-!
# Complex reductions and the matrix-vector product by lanes: what the operations compute

The theorems about the operations of `Complex/Ops/Lanes.lean`. They are proved in
`Complex/Internal/LanesOps.lean` and `Complex/Internal/LanesRounding.lean`:

**In every model** (namespace `Ops.Lemmas`):

* `getElem_csumPartialsByLanes`, `getElem_cdotPartialsByLanes`: the entry `g` of the first launch of a reduction
  is the halving tree over the lanes of the group `g`; `Cx.Lemmas.getElem_sumPairs`: the second launch;
* `csumByLanes_eq_reduceL`, `cdotByLanes_eq_reduceL`: **the reductions are `Cx.reduceL`** (the launches on pairs:
  one for one group, else two, `Cx.reduce2`) over the lanes of the pairs the layouts select;
* `getElem_cgemvNewByLanesPairs`, `getElem_cgemvNewByLanesPairs_row`: the entry of the fresh product for the row
  `i` is `alpha` times the tree over the lanes of the row (`cgemvRowL`);
* `Cx.Lemmas.getElem_pairs_runNew`: the pairs of a launch into a fresh flat output whose groups store one pair
  each.

**The rounding bounds** (namespace `Ops.Lemmas`; for `[LawfulRoundingROps R] [LawfulRoundingRCOps K]
[ComplexPairArith R K]` and `AddZeroExact R`), each with the statement of the field of
`LawfulRoundingComplexTensorRingOps`: `csumByLanes_error_le`, `cdotByLanes_error_le` (for every number of groups
`G > 0`), `cgemvNewByLanes_error_le`, `cgemvByLanes_error_le`; `cgemvRowL_approx`: a row approximates the sum of
its products within the bound of a sum of `N` complex products.

**Over `ℂ`** (namespace `Ops.Internal`, `Complex/Internal/TensorRingOpsLanes.lean`, listed in
`Complex/TensorRingOpsLemmas.lean`): `csumByLanes_eq_tensorSum`, `cdotByLanes_eq_tensorDot`,
`cgemvNewByLanes_eq_tensorGemvNew`, `cgemvByLanes_eq_tensorGemv`: the operations are NumLean's `TensorRingOps`
methods.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor NumLean.Rounding IndexType

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] [ComplexPairArith R K]

section Reduce

variable {q : Rank} {shape : Shape q} [KernelOps R]

omit [LawfulRoundingRCOps K] in
/-- **`csumByLanes`, for every number of groups**: `‖fl(Σ xⱼ) - Σ xⱼ‖ ≤ γ (N - 1) Σ ‖xⱼ‖`, `N` the number of entries:
the statement of `LawfulRoundingComplexTensorRingOps.tensorSum_error_le`. -/
theorem csumByLanes_error_le (h0 : AddZeroExact R) (G : Nat) (hG : 0 < G) {n : Nat} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) :
    let N := shape.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let s := csumByLanes G xs xmap
    let x' := fun j : FinHTuple shape => RCOps.toComplex (xs.atLayout xmap j)
    RCOps.IsFinite s → Rounding.GammaValid u (N - 1) →
    ‖RCOps.toComplex s - ∑ j : FinHTuple shape, x' j‖ ≤ γ (N - 1) * ∑ j : FinHTuple shape, ‖x' j‖ :=
  Internal.csumByLanes_error_le h0 G hG xs xmap

/-- **`cdotByLanes`, for every number of groups**:
`‖fl(Σ conj xⱼ yⱼ) - Σ conj xⱼ yⱼ‖ ≤ √2 γ (N + 1) Σ ‖xⱼ‖ ‖yⱼ‖ + cdotAbsErr R N`: the statement of
`LawfulRoundingComplexTensorRingOps.tensorDot_error_le`. -/
theorem cdotByLanes_error_le (h0 : AddZeroExact R) (G : Nat) (hG : 0 < G) {n m : Nat} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    let N := shape.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let s := cdotByLanes G xs xmap ys ymap
    let x' := fun j : FinHTuple shape => RCOps.toComplex (xs.atLayout xmap j)
    let y' := fun j : FinHTuple shape => RCOps.toComplex (ys.atLayout ymap j)
    RCOps.IsFinite s → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex s - ∑ j : FinHTuple shape, (starRingEnd ℂ) (x' j) * y' j‖ ≤
      Real.sqrt 2 * γ (N + 1) * ∑ j : FinHTuple shape, ‖x' j‖ * ‖y' j‖ +
        cdotAbsErr R N :=
  Internal.cdotByLanes_error_le h0 G hG xs xmap ys ymap

end Reduce

section Gemv

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} [KernelOps R]

omit [KernelOps R] in
/-- **A row of the product by lanes approximates the sum of its `N = cols.numel` products** within the bound of a
sum of `N` complex products, when it is finite; and the norm of the exact sum is at most the sum of the norms. -/
theorem cgemvRowL_approx (h0 : AddZeroExact R) {an xn : Nat} (conjA : Bool) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (i : FinHTuple rows) (hn : GammaValid (unitRoundoff R) (cols.numel + 2)) (lg : Nat := 8) :
    let A' := fun j : FinHTuple cols => starIf conjA (RCOps.toComplex (A.atLayout amap (i.prod j)))
    let x' := fun j : FinHTuple cols => RCOps.toComplex (x.atLayout xmap j)
    ‖∑ j : FinHTuple cols, A' j * x' j‖ ≤ ∑ j : FinHTuple cols, ‖A' j‖ * ‖x' j‖ ∧
    (RCOps.IsFinite (cgemvRowL (R := R) conjA A amap x xmap i lg) →
      ‖RCOps.toComplex (cgemvRowL (R := R) conjA A amap x xmap i lg) - ∑ j : FinHTuple cols, A' j * x' j‖
        ≤ Real.sqrt 2 * gamma (unitRoundoff R) (cols.numel + 1) * (∑ j : FinHTuple cols, ‖A' j‖ * ‖x' j‖)
          + cdotAbsErr R cols.numel) :=
  Internal.cgemvRowL_approx h0 conjA A amap x xmap i hn lg

/-- **`cgemvNewByLanes`**: the bound of `LawfulRoundingComplexTensorRingOps.tensorGemvNew_error_le` at the row-major
position of the index `i`, with `N = cols.numel`. -/
theorem cgemvNewByLanes_error_le (h0 : AddZeroExact R) {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (i : FinHTuple rows) (lg : Nat := 8) :
    let N := cols.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let out := (cgemvNewByLanes conjA alpha A amap x xmap lg)[toFin i]
    let α' := RCOps.toComplex alpha
    let A' := fun j : FinHTuple cols => starIf conjA (RCOps.toComplex (A.atLayout amap (i.prod j)))
    let x' := fun j : FinHTuple cols => RCOps.toComplex (x.atLayout xmap j)
    RCOps.IsFinite out → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex out - α' * ∑ j : FinHTuple cols, A' j * x' j‖ ≤
      ((1 + u) * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) - 1) * ‖α'‖ *
          ∑ j : FinHTuple cols, ‖A' j‖ * ‖x' j‖ +
        (1 + u) * ((1 + μ) * ‖α'‖ * cdotAbsErr R N + 2 * κ) :=
  Internal.cgemvNewByLanes_error_le h0 conjA alpha A amap x xmap i lg

/-- **`cgemvByLanes`**: the bound of `LawfulRoundingComplexTensorRingOps.tensorGemv_error_le` at the entry `i` of the
destination layout, with `N = cols.numel`; `beta = none` is the value `β = 0`. -/
theorem cgemvByLanes_error_le (h0 : AddZeroExact R) {an xn yn : Nat} (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn))
    (xmap : Layout cols h(xn)) (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn)) (hymap : ymap.Injective)
    (i : FinHTuple rows) (lg : Nat := 8) :
    let N := cols.numel
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    let out := (cgemvByLanes conjA alpha beta A amap x xmap y ymap hymap lg).atLayout ymap i
    let α' := RCOps.toComplex alpha
    let β' := (beta.map RCOps.toComplex).getD 0
    let A' := fun j : FinHTuple cols => starIf conjA (RCOps.toComplex (A.atLayout amap (i.prod j)))
    let x' := fun j : FinHTuple cols => RCOps.toComplex (x.atLayout xmap j)
    let y' := RCOps.toComplex (y.atLayout ymap i)
    RCOps.IsFinite out → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex out - (α' * ∑ j : FinHTuple cols, A' j * x' j + β' * y')‖ ≤
      ((1 + u) * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) - 1) * ‖α'‖ *
          ∑ j : FinHTuple cols, ‖A' j‖ * ‖x' j‖ +
        ((1 + u) * (1 + μ) - 1) * ‖β'‖ * ‖y'‖ +
        (1 + u) * ((1 + μ) * ‖α'‖ * cdotAbsErr R N + 2 * κ) :=
  Internal.cgemvByLanes_error_le h0 conjA alpha beta A amap x xmap y ymap hymap i lg

end Gemv

end NumLean.KernelLang.Ops.Lemmas

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Ops.Lemmas

open Ops.Lemmas

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]

section Reduce

variable {q : Rank} {shape : Shape q}

variable [KernelOps R]

/-- **`csumByLanes` on pairs, in every model**: the launches (`Cx.reduceL`: one for one group, else two) over the
lanes of the pairs of the entries, read at the positions of the layout. -/
theorem csumByLanes_eq_reduceL (G : Nat) {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    csumByLanes G xs xmap = Cx.ofPair (Cx.reduceL G fun p =>
      Cx.laneAdd (fun e => (AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view.read
          (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) e))
        (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) (p : Int)) :=
  Internal.csumByLanes_eq_reduceL G xs xmap

/-- **`cdotByLanes` on pairs, in every model**: the launches (`Cx.reduceL`) over the lanes of the products
`conj(x) * y` of the pairs of the entries, read at the positions of the two layouts. -/
theorem cdotByLanes_eq_reduceL (G : Nat) {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    cdotByLanes G xs xmap ys ymap = Cx.ofPair (Cx.reduceL G fun p =>
      Cx.laneMulAdd
        (fun e => Cx.conjIf true ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view.read
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length) e)))
        (fun e => (AnyBuf.ofTensorArr (Cx.toPairs (R := R) ys)).view.read
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1) e))
        (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) (p : Int)) :=
  Internal.cdotByLanes_eq_reduceL G xs xmap ys ymap

end Reduce

end Ops.Lemmas

end NumLean.KernelLang

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor NumLean.Rounding IndexType

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] [ComplexPairArith R K]

section Gemv

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} [KernelOps R]

omit [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
/-- The pair of the fresh product by lanes at a row is the pair of `alpha` times the row. -/
theorem getElem_cgemvNewByLanesPairs_row {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (i : FinHTuple rows) (lg : Nat := 8) :
    Cx.ofPair (cgemvNewByLanesPairs conjA alpha A amap x xmap lg)[IndexType.toFin i]
      = alpha * cgemvRowL (R := R) conjA A amap x xmap i lg :=
  Internal.getElem_cgemvNewByLanesPairs_row conjA alpha A amap x xmap i lg

end Gemv

end NumLean.KernelLang.Ops.Lemmas

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx.Lemmas

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

variable [KernelOps R]

/-- **The pairs of a launch into a fresh flat output whose groups store one pair each**: when the stores of the
launch are the two parts of `V g` at `2 g` and `2 g + 1` for every group `g`, the entry `g` of the output read as
pairs is `V g`. -/
theorem getElem_pairs_runNew (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (G : Nat)
    (h : k.Independent params (Ins.views k.sig.bufs ins) [G] (G * 2)) (V : Nat → SmallTensor R h(2))
    (hs : k.outStores params (Ins.views k.sig.bufs ins) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 2).map fun c : Nat =>
          ((2 : Int) * (g : Int) + (c : Int), part c (V g)))
    (g : Fin G) : (pairsOfFlat (k.runNew params ins [G] (G * 2) h))[g] = V g.val :=
  Internal.getElem_pairs_runNew k params ins G h V hs g

/-- **The sum of `G` pairs by one group**: the tree over the `2 ^ 8` lanes of the pairs. In every model. -/
theorem getElem_sumPairs {G : Nat} (part : Tensor (SmallTensor R h(2)) (Fin G)) :
    (sumPairs part)[(0 : Fin 1)]
      = tree 8 (fun v => laneAdd (fun e => (AnyBuf.ofTensorArr part).view.read e) (G : Int) ((2 ^ 8 : Nat) : Int)
          (v : Int)) 8 0 :=
  Internal.getElem_sumPairs part

end Pairs

end Cx.Lemmas

namespace Ops.Lemmas

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]

section Reduce

variable {q : Rank} {shape : Shape q}

variable [KernelOps R]

/-- **The entries of the lane sums of a layout, in every model**: the halving tree over the lane sums of the
group. -/
theorem getElem_csumPartialsByLanes (G : Nat) {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (g : Fin G) :
    (csumPartialsByLanes (R := R) G xs xmap)[g]
      = Cx.tree 8 (fun v => Cx.laneSumF (AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view
          (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length))
          (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0 :=
  Internal.getElem_csumPartialsByLanes G xs xmap g

/-- **The entries of the lane dot products of two layouts, in every model**: the halving tree over the lane dot
products of the group. -/
theorem getElem_cdotPartialsByLanes (G : Nat) {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (g : Fin G) :
    (cdotPartialsByLanes (R := R) G xs xmap ys ymap)[g]
      = Cx.tree 8 (fun v => Cx.laneDotF (AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view
          (AnyBuf.ofTensorArr (Cx.toPairs (R := R) ys)).view
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length))
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1))
          (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0 :=
  Internal.getElem_cdotPartialsByLanes G xs xmap ys ymap g

end Reduce

section Gemv

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} [KernelOps R]

/-- **The entries of the fresh product by lanes, on pairs, in every model**: `alpha` times the halving tree over
the `2 ^ lg` lanes of the products `op(A[amap (i, k)]) * x[xmap k]` of the row, read at the positions of the two
layouts. -/
theorem getElem_cgemvNewByLanesPairs {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (i : FinHTuple rows) (lg : Nat := 8) :
    (cgemvNewByLanesPairs conjA alpha A amap x xmap lg)[IndexType.toFin i]
      = Cx.mul (Cx.toPair alpha) (Cx.tree lg (fun v => Cx.laneMulAdd
          (fun e => Cx.conjIf conjA ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) A)).view.read
            (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length)
              (((IndexType.toFin i).val : Int) * (cols.numel : Int) + e))))
          (fun e => (AnyBuf.ofTensorArr (Cx.toPairs (R := R) x)).view.read
            (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) e))
          (cols.numel : Int) ((2 ^ lg : Nat) : Int) (v : Int)) lg 0) :=
  Internal.getElem_cgemvNewByLanesPairs conjA alpha A amap x xmap i lg

end Gemv

end Ops.Lemmas

end NumLean.KernelLang
