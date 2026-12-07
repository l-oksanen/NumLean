/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.ProxyType
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas

/-!
# `HasFlatRepr` along an equivalence

`HasFlatRepr.ofEquiv` moves the instance of `X` to `Y` along an equivalence `X ≃ Y`. It supports
the derived instances of structures and of other representation-equivalent types (the sigma
instance in `NumLean/Storage/HasFlatRepr/Instances.lean`, the handler in
`NumLean/Storage/Internal/HasFlatReprDeriving.lean`). The class is in
`NumLean/Storage/HasFlatRepr.lean`.
-/

@[expose] public section

namespace NumLean

/-- Move a `HasFlatRepr` instance from `X` to `Y` along an equivalence.

This supports derived instances for structures and representation-equivalent types. -/
@[reducible, inline]
def HasFlatRepr.ofEquiv (Ks : Type v) (equiv : X ≃ Y)
    [ArrayType Ks K] [inst : HasFlatRepr X Ks n] : HasFlatRepr Y Ks n where
  toVector y := HasFlatRepr.toVector (Ks := Ks) (equiv.symm y)
  fromVector v := equiv (HasFlatRepr.fromVector (Ks := Ks) (X := X) v)
  left_inv := by
    intro y
    change equiv (HasFlatRepr.fromVector (Ks := Ks) (HasFlatRepr.toVector (Ks := Ks) (equiv.symm y))) = y
    rw [HasFlatRepr.fromVector_toVector]
    exact equiv.apply_symm_apply y
  right_inv := by
    intro v
    change HasFlatRepr.toVector (Ks := Ks) (equiv.symm (equiv (HasFlatRepr.fromVector (Ks := Ks) (X := X) v))) = v
    rw [Equiv.symm_apply_apply, HasFlatRepr.toVector_fromVector]
  getComp y i h := HasFlatRepr.getComp (Ks := Ks) (equiv.symm y) i h
  getComp_spec := by
    intro y i h
    simp [inst.getComp_spec]
  setComp y i k h := equiv (HasFlatRepr.setComp (Ks := Ks) (equiv.symm y) i k h)
  setComp_spec := by
    intro y i k h
    simp [inst.setComp_spec]
  get ks off h := equiv (HasFlatRepr.get (X := X) ks off h)
  getComp_get_eq_array_get := by
    intro ks off i hoff hi
    rw [Equiv.symm_apply_apply]
    exact inst.getComp_get_eq_array_get ks off i hoff hi
  set ks off y h := HasFlatRepr.set (X := X) ks off (equiv.symm y) h
  size_set := by
    intro ks off y hoff
    exact inst.size_set ks off (equiv.symm y) hoff
  array_get_set_eq := by
    intro ks off i y hoff hi
    exact inst.array_get_set_eq ks off i (equiv.symm y) hoff hi
  array_get_set_ne := by
    intro ks off i y hoff hi hi'
    exact inst.array_get_set_ne ks off i (equiv.symm y) hoff hi hi'
  push ks y := HasFlatRepr.push (X := X) ks (equiv.symm y)
  size_push := by
    intro ks y
    exact inst.size_push ks (equiv.symm y)
  array_get_push_lt := by
    intro ks y i hi
    exact inst.array_get_push_lt ks (equiv.symm y) i hi
  array_get_push_eq := by
    intro ks y i hi
    exact inst.array_get_push_eq ks (equiv.symm y) i hi
  replicate n y := HasFlatRepr.replicate (Ks := Ks) n (equiv.symm y)
  size_replicate := by
    intro n y
    exact inst.size_replicate n (equiv.symm y)
  array_get_replicate := by
    intro n y i j hi hj
    exact inst.array_get_replicate n (equiv.symm y) i j hi hj
  ofFn n f := HasFlatRepr.ofFn (X := X) (Ks := Ks) n (equiv.symm ∘ f)
  size_ofFn := by
    intro n f
    exact inst.size_ofFn n (equiv.symm ∘ f)
  array_get_ofFn := by
    intro n f i j hi hj
    exact inst.array_get_ofFn n (equiv.symm ∘ f) i j hi hj

end NumLean
