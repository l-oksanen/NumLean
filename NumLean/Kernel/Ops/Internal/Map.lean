/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.Map
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.ElemKernelLemmas
public import NumLean.Interface.MapExpr.BasicLemmas
public import NumLean.Tensor.BasicLemmas

/-!
# Element-wise maps of tensors by the kernel of their tree: the proofs

The proofs of the theorems about `mapAll`, `zipAll` (`Ops/Map.lean`), in the namespace `Ops.Internal`; they are
stated in `Ops/MapLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **An entry of `mapAll`**: the tree at the entry, in every model. -/
theorem getElem_mapAll {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n]) (i : Fin n) :
    (mapAll k params xs)[i] = k.eval (fun _ => xs[i]) params := by
  unfold mapAll
  refine (ElemKernel.Lemmas.getElem_runInPlace k.elemKernel (k.kernelParams params) (AnyBuf.ofTensor xs, ()) .here _
    i).trans ?_
  refine (MapExpr.Lemmas.evalAt_elemKernel k params _ _ _).trans ?_
  congr 1
  funext v
  have hv : v = 0 := Subsingleton.elim _ _
  subst hv
  exact AnyBuf.Lemmas.read_ofTensor xs i

/-- **An entry of `zipAll`**: the tree at the two entries, in every model. -/
theorem getElem_zipAll {nparam n : Nat} (k : MapExpr R 2 nparam) (params : Fin nparam → R) (xs ys : R^[n]) (i : Fin n) :
    (zipAll k params xs ys)[i] = k.eval ![xs[i], ys[i]] params := by
  unfold zipAll
  refine (ElemKernel.Lemmas.getElem_runInPlace k.elemKernel (k.kernelParams params)
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) .here _ i).trans ?_
  refine (MapExpr.Lemmas.evalAt_elemKernel k params _ _ _).trans ?_
  congr 1
  funext v
  match v with
  | ⟨0, _⟩ => exact AnyBuf.Lemmas.read_ofTensor xs i
  | ⟨1, _⟩ => exact AnyBuf.Lemmas.read_ofTensor ys i

/-- **`mapAll` is the map of `f`** when the tree computes `f` (`IsMap₁`), in every model. -/
theorem toVector_mapAll {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ k params f) (xs : R^[n]) : (mapAll k params xs).toVector = xs.toVector.map f := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_map, Tensor.Lemmas.getElem_toVector, Tensor.Lemmas.getElem_toVector]
  exact (getElem_mapAll k params xs ⟨i, hi⟩).trans (hk _)

/-- **`zipAll` is the zip of `f`** when the tree computes `f` (`IsMap₂`), in every model. -/
theorem toVector_zipAll {nparam n : Nat} (k : MapExpr R 2 nparam) (params : Fin nparam → R) (f : R → R → R)
    (hk : IsMap₂ k params f) (xs ys : R^[n]) :
    (zipAll k params xs ys).toVector = Vector.zipWith f xs.toVector ys.toVector := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_zipWith, Tensor.Lemmas.getElem_toVector, Tensor.Lemmas.getElem_toVector,
    Tensor.Lemmas.getElem_toVector]
  exact (getElem_zipAll k params xs ys ⟨i, hi⟩).trans (hk _)

end NumLean.KernelLang.Ops.Internal
