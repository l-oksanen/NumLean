/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Meta.Deriving.Algebra.SigmaOps
public import NumLean.Storage.HasFlatRepr.Equiv
public import NumLean.Storage.Internal.HasFlatReprProd

/-!
# Instances of `HasFlatRepr`

The flat storage of the composite types, so that their values are elements of tensors:

* pairs `X × Y`, the components one after the other (`nX + nY` components), and the default storage of
  a pair when both components have the same one (construction: `Internal/HasFlatReprProd.lean`);
* the non-dependent sigma type `(_ : X) × Y`, through the pair;
* `Unit`, with no component.

The instance of a scalar `R` (`HasFlatRepr R Rs 1`) is in `Storage/HasFlatRepr.lean`, with the class;
the structures derived by `deriving HasFlatRepr` get theirs from the handler of
`Internal/HasFlatReprDeriving.lean`, and the types isomorphic to `Fin n → K` from
`HasFlatRepr.ofFlatFn` (`Internal/OfFlatFn.lean`).
-/

@[expose] public section

namespace NumLean

namespace HasFlatRepr

section Prod

variable {X : Type} {Y : Type} {Ks : Type} {K : Type} {nX nY : Nat}
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [HasFlatRepr Y Ks nY]

/-- Pairs are stored flat: the components of `fst`, then those of `snd`. -/
instance instProd : HasFlatRepr (X × Y) Ks (nX + nY) := Internal.prodHasFlatRepr

end Prod

section DefaultProd

variable {X : Type} {Y : Type} {Ks : Type} {K : Type}

/-- The default storage of a pair is the default storage of its components. `Ks` is an `outParam`,
so both components must have the same default storage: `Float64 × Float32` gets none. -/
instance [HasDefaultFlatRepr X Ks] [HasDefaultFlatRepr Y Ks] : HasDefaultFlatRepr (X × Y) Ks where

end DefaultProd

instance {X : Type} {Y : Type} {Ks : Type} {K : Type} {nX nY : Nat}
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [HasFlatRepr Y Ks nY] :
    HasFlatRepr ((_ : X) × Y) Ks (nX + nY) :=
  HasFlatRepr.ofEquiv Ks (Equiv.sigmaEquivProd X Y).symm

/-- `Unit` is stored with no component. -/
instance instUnit {K : Type v} {Ks : Type w} [ArrayType Ks K] : HasFlatRepr Unit Ks 0 where
  toVector _ := #v[]
  fromVector _ := ()
  left_inv := by intro x; cases x; rfl
  right_inv := by
    intro x
    ext i hi
    omega
  getComp _ i h := by omega
  getComp_spec := by intro _ i h; omega
  setComp _ i _ h := by omega
  setComp_spec := by intro _ i _ h; omega
  get _ _ _ := ()
  getComp_get_eq_array_get := by intro _ _ i _ hi; omega
  set ks _ _ _ := ks
  size_set := by intros; rfl
  array_get_set_eq := by intro _ _ _ _ _ hi; omega
  array_get_set_ne := by intro _ _ _ _ _ _ hi'; rfl
  push ks _ := ks
  size_push := by intros; rfl
  array_get_push_lt := by
    intro ks _ i hi
    rfl
  array_get_push_eq := by intro _ _ i hi; omega
  replicate _ _ := ArrayType.emptyWithCapacity (Ks := Ks) 0
  size_replicate := by intros; simp
  array_get_replicate := by intro _ _ _ j _ hj; omega
  ofFn _ _ := ArrayType.emptyWithCapacity (Ks := Ks) 0
  size_ofFn := by intros; simp
  array_get_ofFn := by intro _ _ _ j _ hj; omega

end HasFlatRepr

end NumLean
