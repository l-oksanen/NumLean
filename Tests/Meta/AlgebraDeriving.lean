/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Meta.Deriving.Algebra
public import NumLean.Scalar.Float64

@[expose] public section

namespace NumLean

structure Float2 where
  x : Float
  y : Float
deriving AddGroupOps, GroupOps

def add (a b : Float2) := (a + b)

def add' (a b : Float2) : Float2 := { x := a.x + b.x, y := a.y + b.y }

structure Vec2 (X : Type) where
  x : X
  y : X
deriving AddGroupOps, GroupOps

structure SizedVec2 (m : Nat) (X : Type) where
  x : X
  y : X
deriving AddGroupOps, GroupOps

end NumLean
