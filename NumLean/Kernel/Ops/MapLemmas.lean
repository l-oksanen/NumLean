module

public import NumLean.Kernel.Ops.Internal.Map

/-!
# Element-wise maps of tensors by the kernel of their tree: what they compute

The theorems about `mapK`, `zipK` (`Ops/Map.lean`), in the namespace `Ops.Lemmas`, proved in
`Ops/Internal/Map.lean`:

* `getElem_mapK`, `getElem_zipK`: every entry is the tree at the entries, in every model;
* `toVector_mapK`, `toVector_zipK`: **the map (zip) of `f`** when the tree computes `f` (`IsMap₁`, `IsMap₂`): the
  result of `TensorKernelOps.tensorMap` and `tensorZip` (`Vector.tensorMap`, `Vector.tensorZip`) on a tensor
  read whole and in order.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **An entry of `mapK`**: the tree at the entry, in every model. -/
theorem getElem_mapK {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n]) (i : Fin n) :
    (mapK k params xs)[i] = k.eval (fun _ => xs[i]) params :=
  Internal.getElem_mapK k params xs i

/-- **An entry of `zipK`**: the tree at the two entries, in every model. -/
theorem getElem_zipK {nparam n : Nat} (k : MapExpr R 2 nparam) (params : Fin nparam → R) (xs ys : R^[n]) (i : Fin n) :
    (zipK k params xs ys)[i] = k.eval ![xs[i], ys[i]] params :=
  Internal.getElem_zipK k params xs ys i

/-- **`mapK` is the map of `f`** when the tree computes `f` (`IsMap₁`), in every model. -/
theorem toVector_mapK {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ k params f) (xs : R^[n]) : (mapK k params xs).toVector = xs.toVector.map f :=
  Internal.toVector_mapK k params f hk xs

/-- **`zipK` is the zip of `f`** when the tree computes `f` (`IsMap₂`), in every model. -/
theorem toVector_zipK {nparam n : Nat} (k : MapExpr R 2 nparam) (params : Fin nparam → R) (f : R → R → R)
    (hk : IsMap₂ k params f) (xs ys : R^[n]) :
    (zipK k params xs ys).toVector = Vector.zipWith f xs.toVector ys.toVector :=
  Internal.toVector_zipK k params f hk xs ys

end

end NumLean.KernelLang.Ops.Lemmas
