/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.Internal.Map
public import NumLean.Kernel.Ops.Internal.MapLayout

/-!
# Element-wise maps of tensors by the kernel of their tree: what they compute

The theorems about `map`, `zip`, `mapAll`, `zipAll` (`Ops/Map.lean`), in the namespace `Ops.Lemmas`, proved in
`Ops/Internal/MapLayout.lean` and `Ops/Internal/Map.lean`:

* `getElem_map`, `getElem_zip`: every entry of the maps through layouts, in every model: inside the range of the
  destination layout the tree at the entries, outside it the entry;
* `toVector_map`, `toVector_zip`: **exactly `Vector.tensorMap f` and `Vector.tensorZip f`** when the tree computes
  `f` (`IsMap₁`, `IsMap₂`), in every model: the laws `toVector_tensorMap`, `toVector_tensorZip` of
  `LawfulTensorKernelOps`;

* `getElem_mapAll`, `getElem_zipAll`: every entry is the tree at the entries, in every model;
* `toVector_mapAll`, `toVector_zipAll`: **the map (zip) of `f`** when the tree computes `f` (`IsMap₁`, `IsMap₂`): the
  result of `TensorKernelOps.tensorMap` and `tensorZip` (`Vector.tensorMap`, `Vector.tensorZip`) on a tensor
  read whole and in order.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **An entry of `mapAll`**: the tree at the entry, in every model. -/
theorem getElem_mapAll {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n]) (i : Fin n) :
    (mapAll k params xs)[i] = k.eval (fun _ => xs[i]) params :=
  Internal.getElem_mapAll k params xs i

/-- **An entry of `zipAll`**: the tree at the two entries, in every model. -/
theorem getElem_zipAll {nparam n : Nat} (k : MapExpr R 2 nparam) (params : Fin nparam → R) (xs ys : R^[n]) (i : Fin n) :
    (zipAll k params xs ys)[i] = k.eval ![xs[i], ys[i]] params :=
  Internal.getElem_zipAll k params xs ys i

/-- **`mapAll` is the map of `f`** when the tree computes `f` (`IsMap₁`), in every model. -/
theorem toVector_mapAll {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ k params f) (xs : R^[n]) : (mapAll k params xs).toVector = xs.toVector.map f :=
  Internal.toVector_mapAll k params f hk xs

/-- **`zipAll` is the zip of `f`** when the tree computes `f` (`IsMap₂`), in every model. -/
theorem toVector_zipAll {nparam n : Nat} (k : MapExpr R 2 nparam) (params : Fin nparam → R) (f : R → R → R)
    (hk : IsMap₂ k params f) (xs ys : R^[n]) :
    (zipAll k params xs ys).toVector = Vector.zipWith f xs.toVector ys.toVector :=
  Internal.toVector_zipAll k params f hk xs ys

variable {q : Rank} {shape : Shape q}

open Classical in
/-- **An entry of `map`**: inside the range of the layout the tree at the entry, outside it the entry, in every
model. -/
theorem getElem_map {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (map k params xs xmap hx)[idx]
      = if idx ∈ xmap.rangeNat then k.eval (fun _ => xs[idx]) params else xs[idx] :=
  Internal.getElem_map k params xs xmap hx idx hidx

open Classical in
/-- **An entry of `zip`**: inside the range of the destination layout the tree at the entry and at the entry of
`ys` of the same index, outside it the entry, in every model. -/
theorem getElem_zip {nparam n m : Nat} (k : MapExpr R 2 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : R^[m]) (ymap : Layout shape h(m)) (idx : Nat)
    (hidx : idx < n) :
    (zip k params xs xmap hx ys ymap)[idx]
      = if hi : idx ∈ xmap.rangeNat then
          k.eval ![xs[idx], ys[(ymap (xmap.rangeNatInv idx hi) : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
            (xmap.rangeNatInv idx hi).isLt)] params
        else xs[idx] :=
  Internal.getElem_zip k params xs xmap hx ys ymap idx hidx

/-- **`map` is `Vector.tensorMap f`** when the tree computes `f` (`IsMap₁`), in every model. -/
theorem toVector_map {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ k params f) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    (map k params xs xmap hx).toVector = Vector.tensorMap f xs.toVector xmap hx :=
  Internal.toVector_map k params f hk xs xmap hx

/-- **`zip` is `Vector.tensorZip f`** when the tree computes `f` (`IsMap₂`), in every model. -/
theorem toVector_zip {nparam n m : Nat} (k : MapExpr R 2 nparam) (params : Fin nparam → R) (f : R → R → R)
    (hk : IsMap₂ k params f) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : R^[m])
    (ymap : Layout shape h(m)) :
    (zip k params xs xmap hx ys ymap).toVector = Vector.tensorZip f xs.toVector xmap hx ys.toVector ymap :=
  Internal.toVector_zip k params f hk xs xmap hx ys ymap

end

end NumLean.KernelLang.Ops.Lemmas
