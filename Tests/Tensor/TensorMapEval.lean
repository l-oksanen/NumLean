/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public meta import NumLean.Interface.MapExpr.Basic
public meta import NumLean.Interface.MapExpr.BasicLemmas
public meta import NumLean.Tensor.Operations
public meta import NumLean.Tensor.OperationsLemmas
public meta import NumLean.Scalar.Model
public meta import NumLean.Scalar.Float64
public meta import NumLean.Scalar.Float32

/-! Run-time tests of `Tensor.map`, `zipWith`, `mapMax`, `mapSum` (`NumLean/Tensor/Operations.lean`)
at `Float64` and `Float32`: every entry or result is bit-equal (`toBits`) to the `Tensor.ofFn` /
`Fin.foldl` expression it replaces, on varied finite inputs (n = 100) and on inputs with `0`, `-0`,
`±∞` and `NaN`; a shared input is unchanged; a 2-D tensor `^[3, 4]` goes through a general index
type. -/

@[expose] public section

namespace NumLean.Tests.TensorMapEval

open NumLean

/-! ### `Float64` -/

def finite64 (seed : Float) : Float64^[100] :=
  Tensor.ofFn fun i => Float.sin (seed * i.val.toFloat) * 3.0 + 0.25 * i.val.toFloat - 10.0

def special64 : Float64^[100] :=
  Tensor.ofFn fun i =>
    match i.val % 8 with
    | 0 => 0.0 | 1 => -0.0 | 2 => 1.0 / 0.0 | 3 => -1.0 / 0.0
    | 4 => 0.0 / 0.0 | 5 => 1.5 | 6 => -2.25 | _ => 3.0

def bits64 {I : Type} {n : Nat} [IndexType I n] (x : Tensor Float64 I) : Array UInt64 := x.toVector.toArray.map Float.toBits

def mapA64 (x : Float64^[100]) : Float64^[100] := x.map fun v => 2 * ROps.sin v + ROps.exp v
def mapB64 (m s : Float64) (x : Float64^[100]) : Float64^[100] :=
  x.map fun v => ROps.exp (v - m) / s
def zip64 (c : Float64) (x y : Float64^[100]) : Float64^[100] :=
  x.zipWith (fun a b => ROps.max a (b * c)) y
def max64 (x : Float64^[100]) : Float64 := x.mapMax fun v => ROps.sin v + v
def sum64 (x : Float64^[100]) : Float64 := x.mapSum fun v => ROps.exp (v * 0.01)

def checks64 (x y : Float64^[100]) : Bool :=
  bits64 (mapA64 x) == bits64 (Tensor.ofFn (I := Fin 100) fun i => 2 * ROps.sin x[i] + ROps.exp x[i]) &&
  bits64 (mapB64 1.5 2.0 x) == bits64 (Tensor.ofFn (I := Fin 100) fun i => ROps.exp (x[i] - 1.5) / 2.0) &&
  bits64 (zip64 0.75 x y) == bits64 (Tensor.ofFn (I := Fin 100) fun i => ROps.max x[i] (y[i] * 0.75)) &&
  (max64 x).toBits ==
    (let y : Float64^[100] := Tensor.ofFn fun i => ROps.sin x[i] + x[i]
     (Fin.foldl 99 (fun m i => ROps.max m y[i.succ]) y[0]).toBits) &&
  (sum64 x).toBits ==
    (Fin.foldl 100 (fun s i =>
      s + (Tensor.ofFn fun i => ROps.exp (x[i] * 0.01) : Float64^[100])[i]) (0 : Float64)).toBits

#guard checks64 (finite64 0.37) (finite64 1.1)
#guard checks64 special64 (finite64 1.1)
#guard checks64 (finite64 0.37) special64
#guard checks64 special64 special64
#guard (max64 special64).isNaN

-- A shared input is unchanged by `map` and `zipWith`.
#guard
  let x := finite64 0.37
  let y := mapA64 x
  let z := zip64 2.0 x x
  bits64 x == bits64 (finite64 0.37) && bits64 y != bits64 x && bits64 z != bits64 x

-- A 2-D tensor.
def mat64 : Float64^[3, 4] := Tensor.ofFn fun (i : Fin 3 × Fin 4) =>
  Float.sin (i.1.val.toFloat * 4 + i.2.val.toFloat) * 2.0

#guard bits64 (mat64.map fun v => 2 * ROps.sin v + ROps.exp v) ==
  bits64 (Tensor.ofFn (I := Fin 3 × Fin 4) fun i => 2 * ROps.sin mat64[i] + ROps.exp mat64[i])
#guard (mat64.mapSum fun v => ROps.exp (v - 0.5)).toBits ==
  (Fin.foldl 12 (fun s j =>
    s + ROps.exp (mat64[(IndexType.fromFin j : Fin 3 × Fin 4)] - 0.5)) (0 : Float64)).toBits

/-! ### `Float32` -/

def finite32 (seed : Float32) : Float32^[100] :=
  Tensor.ofFn fun i =>
    Float32.sin (seed * i.val.toFloat32) * 3.0 + 0.25 * i.val.toFloat32 - 10.0

def special32 : Float32^[100] :=
  Tensor.ofFn fun i =>
    match i.val % 8 with
    | 0 => 0.0 | 1 => -0.0 | 2 => 1.0 / 0.0 | 3 => -1.0 / 0.0
    | 4 => 0.0 / 0.0 | 5 => 1.5 | 6 => -2.25 | _ => 3.0

def bits32 {I : Type} {n : Nat} [IndexType I n] (x : Tensor Float32 I) : Array UInt32 := x.toVector.toArray.map Float32.toBits

def mapA32 (x : Float32^[100]) : Float32^[100] := x.map fun v => 2 * ROps.sin v + ROps.exp v
def mapB32 (m s : Float32) (x : Float32^[100]) : Float32^[100] :=
  x.map fun v => ROps.exp (v - m) / s
def zip32 (c : Float32) (x y : Float32^[100]) : Float32^[100] :=
  x.zipWith (fun a b => ROps.max a (b * c)) y
def max32 (x : Float32^[100]) : Float32 := x.mapMax fun v => ROps.sin v + v
def sum32 (x : Float32^[100]) : Float32 := x.mapSum fun v => ROps.exp (v * 0.01)

def checks32 (x y : Float32^[100]) : Bool :=
  bits32 (mapA32 x) == bits32 (Tensor.ofFn (I := Fin 100) fun i => 2 * ROps.sin x[i] + ROps.exp x[i]) &&
  bits32 (mapB32 1.5 2.0 x) == bits32 (Tensor.ofFn (I := Fin 100) fun i => ROps.exp (x[i] - 1.5) / 2.0) &&
  bits32 (zip32 0.75 x y) == bits32 (Tensor.ofFn (I := Fin 100) fun i => ROps.max x[i] (y[i] * 0.75)) &&
  (max32 x).toBits ==
    (let y : Float32^[100] := Tensor.ofFn fun i => ROps.sin x[i] + x[i]
     (Fin.foldl 99 (fun m i => ROps.max m y[i.succ]) y[0]).toBits) &&
  (sum32 x).toBits ==
    (Fin.foldl 100 (fun s i =>
      s + (Tensor.ofFn fun i => ROps.exp (x[i] * 0.01) : Float32^[100])[i]) (0 : Float32)).toBits

#guard checks32 (finite32 0.37) (finite32 1.1)
#guard checks32 special32 (finite32 1.1)
#guard checks32 (finite32 0.37) special32
#guard checks32 special32 special32
#guard (max32 special32).isNaN

#guard
  let x := finite32 0.37
  let y := mapA32 x
  let z := zip32 2.0 x x
  bits32 x == bits32 (finite32 0.37) && bits32 y != bits32 x && bits32 z != bits32 x

def mat32 : Float32^[3, 4] := Tensor.ofFn fun (i : Fin 3 × Fin 4) =>
  Float32.sin (i.1.val.toFloat32 * 4 + i.2.val.toFloat32) * 2.0

#guard bits32 (mat32.map fun v => 2 * ROps.sin v + ROps.exp v) ==
  bits32 (Tensor.ofFn (I := Fin 3 × Fin 4) fun i => 2 * ROps.sin mat32[i] + ROps.exp mat32[i])
#guard (mat32.mapSum fun v => ROps.exp (v - 0.5)).toBits ==
  (Fin.foldl 12 (fun s j =>
    s + ROps.exp (mat32[(IndexType.fromFin j : Fin 3 × Fin 4)] - 0.5)) (0 : Float32)).toBits

end NumLean.Tests.TensorMapEval
