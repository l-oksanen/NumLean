/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.Internal.ComplexMap

/-!
# Element-wise maps of complex tensors: what they compute

The theorems about `cmap`, `czip`, `gatherRealMap` (`Ops/ComplexMap.lean`), in the namespace `Ops.Lemmas`, proved in
`Ops/Internal/ComplexMap.lean`:

* `getElem_cmap`, `getElem_czip`: every entry, in every model: inside the range of the destination layout the
  complex scalar of the tree on the pairs of the entries, outside it the entry;
* `toVector_cmap`, `toVector_czip`: **exactly `Vector.tensorMap f`, `Vector.tensorZip f`** for a complex scalar that
  computes on pairs (`ComplexPairMapArith`: `Complex64`, `Complex32`) when the tree computes `f`: the laws
  `toVector_tensorMap`, `toVector_tensorZip` of `LawfulComplexTensorKernelOps`;
* `getElem_gatherRealMap`, `getElem_gatherRealMap_eq`: the entry `t` of the gather of a real tree is the tree at the entry of the
  layout at `fromFin t` (on pairs in every model; `f` of the entry when the tree computes `f`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}
variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

open Classical in
/-- **Every entry of `cmap`, in every model**: inside the range of the layout the complex scalar of the tree on the
pair of the entry, outside it the entry. -/
theorem getElem_cmap {nrparam ncparam n : Nat} (k : ComplexMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hx : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (cmap k rparams cparams xs xmap hx)[idx]
      = if idx ∈ xmap.rangeNat then
          Cx.ofPair (k.evalP (fun _ => Cx.toPair xs[idx]) rparams (fun i => Cx.toPair (cparams i)))
        else xs[idx] :=
  Internal.getElem_cmap k rparams cparams xs xmap hx idx hidx

/-- **`cmap` is `Vector.tensorMap f`** for a complex scalar that computes on pairs, when the tree computes `f`. -/
theorem toVector_cmap [ComplexPairMapArith R K] {nrparam ncparam n : Nat} (k : ComplexMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (f : K → K) (hk : IsComplexMap₁ k rparams cparams f)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    (cmap k rparams cparams xs xmap hx).toVector = Vector.tensorMap f xs.toVector xmap hx :=
  Internal.toVector_cmap k rparams cparams f hk xs xmap hx

open Classical in
/-- **Every entry of `czip`, in every model.** -/
theorem getElem_czip {nrparam ncparam n m : Nat} (k : ComplexMapExpr R K 2 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hx : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (idx : Nat) (hidx : idx < n) :
    (czip k rparams cparams xs xmap hx ys ymap)[idx]
      = if hi : idx ∈ xmap.rangeNat then
          Cx.ofPair (k.evalP ![Cx.toPair xs[idx], Cx.toPair (ys[(ymap (xmap.rangeNatInv idx hi) : Nat)]'(
            FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ (xmap.rangeNatInv idx hi).isLt))] rparams
            (fun i => Cx.toPair (cparams i)))
        else xs[idx] :=
  Internal.getElem_czip k rparams cparams xs xmap hx ys ymap idx hidx

/-- **`czip` is `Vector.tensorZip f`** for a complex scalar that computes on pairs, when the tree computes `f`. -/
theorem toVector_czip [ComplexPairMapArith R K] {nrparam ncparam n m : Nat} (k : ComplexMapExpr R K 2 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (f : K → K → K) (hk : IsComplexMap₂ k rparams cparams f)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) :
    (czip k rparams cparams xs xmap hx ys ymap).toVector = Vector.tensorZip f xs.toVector xmap hx ys.toVector ymap :=
  Internal.toVector_czip k rparams cparams f hk xs xmap hx ys ymap

/-- **The entry `t` of `gatherRealMap`, in every model**: the real tree on the pair of the entry of the layout at
`fromFin t`. -/
theorem getElem_gatherRealMap {nrparam ncparam n : Nat} (k : RealMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (t : Fin shape.numel) :
    (gatherRealMap k rparams cparams xs xmap)[t]
      = k.evalP (fun _ => Cx.toPair (xs[(xmap.eval (IndexType.fromFin (I := FinHTuple shape) t).val).toScalar]'(
          FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ (IndexType.fromFin (I := FinHTuple shape) t).isLt)))
          rparams (fun i => Cx.toPair (cparams i)) :=
  Internal.getElem_gatherRealMap k rparams cparams xs xmap t

/-- **The entry `t` of `gatherRealMap` is `f` of the entry of the layout at `fromFin t`** for a complex scalar that computes
on pairs, when the tree computes `f`. -/
theorem getElem_gatherRealMap_eq [ComplexPairMapArith R K] {nrparam ncparam n : Nat} (k : RealMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (f : K → R) (hk : IsRealMap₁ k rparams cparams f)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (t : Fin shape.numel) :
    (gatherRealMap k rparams cparams xs xmap)[t]
      = f (xs[(xmap.eval (IndexType.fromFin (I := FinHTuple shape) t).val).toScalar]'(
          FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ (IndexType.fromFin (I := FinHTuple shape) t).isLt)) := by
  rw [getElem_gatherRealMap, RealMapExpr.Lemmas.evalP_toPair]
  exact hk _

end NumLean.KernelLang.Ops.Lemmas
