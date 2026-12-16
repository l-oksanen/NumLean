/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# Maps in a row elaborate in linear time

The kernel of a map is an argument that `compile_map` fills. Its type and its term mention the function only, not the tensor: if they
did, a tensor that is itself a map would be copied with the maps inside it, and elaboration would double, or worse, with every map.
Eight maps in a row, nested, in `let`s and in `have`s, under the default limit of heartbeats.
-/

namespace NumLean.Tests.MapChain

open NumLean NumLean.Tensor

/-- Eight maps, nested. -/
def nested {n : Nat} (x : Float^[n]) : Float^[n] :=
  ((((((((x.map fun v => v * 2 + 1).map fun v => v * 3 + 1).map fun v => v * 4 + 1).map fun v => v * 5 + 1).map
    fun v => v * 6 + 1).map fun v => v * 7 + 1).map fun v => v * 8 + 1).map fun v => v * 9 + 1)

/-- Eight maps in `let`s. -/
def inLets {n : Nat} (x : Float^[n]) : Float^[n] :=
  let x := x.map fun v => v * 2 + 1
  let x := x.map fun v => v * 3 + 1
  let x := x.map fun v => v * 4 + 1
  let x := x.map fun v => v * 5 + 1
  let x := x.map fun v => v * 6 + 1
  let x := x.map fun v => v * 7 + 1
  let x := x.map fun v => v * 8 + 1
  let x := x.map fun v => v * 9 + 1
  x

/-- Eight maps in `have`s. -/
def inHaves {n : Nat} (x : Float^[n]) : Float^[n] :=
  have x := x.map fun v => v * 2 + 1
  have x := x.map fun v => v * 3 + 1
  have x := x.map fun v => v * 4 + 1
  have x := x.map fun v => v * 5 + 1
  have x := x.map fun v => v * 6 + 1
  have x := x.map fun v => v * 7 + 1
  have x := x.map fun v => v * 8 + 1
  have x := x.map fun v => v * 9 + 1
  x

/-- Eight zips, nested in the first argument, and a sum. -/
def zips {n : Nat} (x y : Float^[n]) : Float :=
  ((((((((x.zipWith (fun u v => u * 2 + v) y).zipWith (fun u v => u * 3 + v) y).zipWith (fun u v => u * 4 + v) y).zipWith
    (fun u v => u * 5 + v) y).zipWith (fun u v => u * 6 + v) y).zipWith (fun u v => u * 7 + v) y).zipWith
    (fun u v => u * 8 + v) y).zipWith (fun u v => u * 9 + v) y).mapSum fun v => v * v

/-- The law of eight maps, by `simp`. -/
example {n : Nat} (x : Float^[n]) (i : Fin n) : (nested x)[i] =
    (((((((x[i] * 2 + 1) * 3 + 1) * 4 + 1) * 5 + 1) * 6 + 1) * 7 + 1) * 8 + 1) * 9 + 1 := by
  simp [nested]

end NumLean.Tests.MapChain
