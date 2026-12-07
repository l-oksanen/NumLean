/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Internal.HasFlatReprDeriving

@[expose] public section

namespace NumLean.Tests.HasFlatReprDeriving

structure Float3 where
  x : Float
  y : Float
  z : Float
#derive_has_flat_repr Float3

def float3ToVector (x : Float3) := HasFlatRepr.toVector (Ks := Array Float) x

def float3Get (x : Float3) := fun i : Fin 3 => HasFlatRepr.getComp (Ks := Array Float) x i (by grind)

def float3Get' (x : Float3) (i : Fin 3) :=
  match i with
  | 0 => x.x
  | 1 => x.y
  | 2 => x.z

structure Vec3 (X : Type u) where
  x : X
  y : X
  z : X
#derive_has_flat_repr Vec3

example {A : Type} : HasFlatRepr (Vec3 A) (Array A) 3 := inferInstance
example {A : Type} : HasFlatRepr (Vec3 (Vec3 A)) (Array A) 9 := inferInstance

structure SizedVec3 (m : Nat) (X : Type) where
  x : X
  y : X
  z : X
#derive_has_flat_repr SizedVec3

end NumLean.Tests.HasFlatReprDeriving
