/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public meta import NumLean.Interface.MapExpr.Complex
public meta import NumLean.Interface.MapExpr.ComplexLemmas
public meta import NumLean.Tensor.Operations
public meta import NumLean.Tensor.OperationsLemmas
public meta import NumLean.Scalar.Model
public meta import NumLean.Scalar.Float64
public meta import NumLean.Scalar.Complex64
public meta import NumLean.Scalar.Float32
public meta import NumLean.Scalar.Complex32

/-! Run-time tests of `Tensor.cmap`, `czipWith`, `cmapMax`, `cmapSum`
(`NumLean/Tensor/Operations.lean`) at `Complex64` (and max and sum at `Complex32`): every entry
or result is bit-equal (`toBits` of `re` and `im`, or of the real result) to the `Tensor.ofFn` /
`Fin.foldl` expression it replaces, on varied finite inputs (n = 100) and on inputs whose parts are
`0`, `-0`, `±∞` and `NaN`; a shared input is unchanged; a 2-D tensor `^[3, 4]` goes through a
general index type. -/

@[expose] public section

namespace NumLean.Tests.ComplexTensorMapEval

open NumLean

/-! ### `Complex64` -/

def finite64 (seed : Float) : Complex64^[100] :=
  Tensor.ofFn fun i =>
    ⟨Float.sin (seed * i.val.toFloat) * 3.0 + 0.25 * i.val.toFloat - 10.0,
     Float.cos (seed * i.val.toFloat) * 2.0 - 0.1 * i.val.toFloat⟩

def special64Part (k : Nat) : Float64 :=
  match k % 8 with
  | 0 => 0.0 | 1 => -0.0 | 2 => 1.0 / 0.0 | 3 => -1.0 / 0.0
  | 4 => 0.0 / 0.0 | 5 => 1.5 | 6 => -2.25 | _ => 3.0

/-- Real and imaginary parts run through the special values with different periods, so that every
pairing occurs. -/
def special64 : Complex64^[100] :=
  Tensor.ofFn fun i => ⟨special64Part i.val, special64Part (i.val / 8 + 3 * i.val)⟩

def bits64 {I : Type} {n : Nat} [IndexType I n] (x : Tensor Complex64 I) :
    Array (UInt64 × UInt64) :=
  x.toVector.toArray.map fun z => (z.re.toBits, z.im.toBits)

def cmapA64 (c : Complex64) (x : Complex64^[100]) : Complex64^[100] :=
  x.cmap fun z => z * c + star z
def czip64 (x y : Complex64^[100]) : Complex64^[100] := x.czipWith (fun z w => z * star w) y
def max64 (x : Complex64^[100]) : Float64 := x.cmapMax fun z => RCOps.cabs z
def frob64 (x : Complex64^[100]) : Float64 :=
  x.cmapSum fun z => RCOps.re z * RCOps.re z + RCOps.im z * RCOps.im z

def checks64 (c : Complex64) (x y : Complex64^[100]) : Bool :=
  bits64 (cmapA64 c x) == bits64 (Tensor.ofFn (I := Fin 100) fun i => x[i] * c + star x[i]) &&
  bits64 (czip64 x y) == bits64 (Tensor.ofFn (I := Fin 100) fun i => x[i] * star y[i]) &&
  (max64 x).toBits ==
    (Fin.foldl 99 (fun m i => ROps.max m (RCOps.cabs x[i.succ])) (RCOps.cabs x[0])).toBits &&
  (max64 x).toBits ==
    (let y : Float64^[100] := Tensor.ofFn fun i => RCOps.cabs x[i]
     (Fin.foldl 99 (fun m i => ROps.max m y[i.succ]) y[0]).toBits) &&
  (frob64 x).toBits ==
    (Fin.foldl 100 (fun s i => s + (RCOps.re x[i] * RCOps.re x[i] +
      RCOps.im x[i] * RCOps.im x[i])) (0 : Float64)).toBits

def c₀ : Complex64 := ⟨0.75, -1.5⟩

#guard checks64 c₀ (finite64 0.37) (finite64 1.1)
#guard checks64 c₀ special64 (finite64 1.1)
#guard checks64 c₀ (finite64 0.37) special64
#guard checks64 c₀ special64 special64
#guard checks64 ⟨1.0 / 0.0, 0.0 / 0.0⟩ special64 special64

-- NaN propagates through the maximum; an infinite part with a NaN partner.
#guard (max64 special64).isNaN
#guard (max64 (Tensor.ofFn fun i : Fin 100 =>
  if i.val == 40 then ⟨0.0 / 0.0, 1.0⟩ else ⟨1.0, 2.0⟩)).isNaN
#guard (RCOps.cabs (⟨1.0 / 0.0, 0.0 / 0.0⟩ : Complex64)).toBits ==
  (RCOps.cabs (⟨1.0 / 0.0, 0.0 / 0.0⟩ : Complex64)).toBits
#guard (max64 (Tensor.ofFn fun i : Fin 100 =>
  if i.val == 7 then ⟨1.0 / 0.0, 0.0 / 0.0⟩ else ⟨1.0, 2.0⟩)).toBits ==
  (Fin.foldl 99 (fun m i => ROps.max m (RCOps.cabs (if i.val + 1 == 7 then
    (⟨1.0 / 0.0, 0.0 / 0.0⟩ : Complex64) else ⟨1.0, 2.0⟩)))
    (RCOps.cabs (⟨1.0, 2.0⟩ : Complex64))).toBits

-- A shared input is unchanged by `cmap` and `czipWith`.
#guard
  let x := finite64 0.37
  let y := cmapA64 c₀ x
  let z := czip64 x x
  bits64 x == bits64 (finite64 0.37) && bits64 y != bits64 x && bits64 z != bits64 x

-- A 2-D tensor (`cmapMax` is for `Fin (n + 1)` indices only, as `mapMax`).
def mat64 : Complex64^[3, 4] := Tensor.ofFn fun (i : Fin 3 × Fin 4) =>
  ⟨Float.sin (i.1.val.toFloat * 4 + i.2.val.toFloat) * 2.0, i.1.val.toFloat - i.2.val.toFloat⟩

#guard bits64 (mat64.cmap fun z => z * c₀ + star z) ==
  bits64 (Tensor.ofFn (I := Fin 3 × Fin 4) fun i => mat64[i] * c₀ + star mat64[i])
#guard (mat64.cmapSum fun z => RCOps.re z * RCOps.re z + RCOps.im z * RCOps.im z).toBits ==
  (Fin.foldl 12 (fun s j =>
    s + (RCOps.re mat64[(IndexType.fromFin j : Fin 3 × Fin 4)] *
      RCOps.re mat64[(IndexType.fromFin j : Fin 3 × Fin 4)] +
    RCOps.im mat64[(IndexType.fromFin j : Fin 3 × Fin 4)] *
      RCOps.im mat64[(IndexType.fromFin j : Fin 3 × Fin 4)])) (0 : Float64)).toBits

/-! ### `Complex32`: max and sum -/

def special32Part (k : Nat) : Float32 :=
  match k % 8 with
  | 0 => 0.0 | 1 => -0.0 | 2 => 1.0 / 0.0 | 3 => -1.0 / 0.0
  | 4 => 0.0 / 0.0 | 5 => 1.5 | 6 => -2.25 | _ => 3.0

def finite32 (seed : Float32) : Complex32^[100] :=
  Tensor.ofFn fun i =>
    ⟨Float32.sin (seed * i.val.toFloat32) * 3.0 + 0.25 * i.val.toFloat32 - 10.0,
     Float32.cos (seed * i.val.toFloat32) * 2.0 - 0.1 * i.val.toFloat32⟩

def special32 : Complex32^[100] :=
  Tensor.ofFn fun i => ⟨special32Part i.val, special32Part (i.val / 8 + 3 * i.val)⟩

def max32 (x : Complex32^[100]) : Float32 := x.cmapMax fun z => RCOps.cabs z
def frob32 (x : Complex32^[100]) : Float32 :=
  x.cmapSum fun z => RCOps.re z * RCOps.re z + RCOps.im z * RCOps.im z

def checks32 (x : Complex32^[100]) : Bool :=
  (max32 x).toBits ==
    (Fin.foldl 99 (fun m i => ROps.max m (RCOps.cabs x[i.succ])) (RCOps.cabs x[0])).toBits &&
  (frob32 x).toBits ==
    (Fin.foldl 100 (fun s i => s + (RCOps.re x[i] * RCOps.re x[i] +
      RCOps.im x[i] * RCOps.im x[i])) (0 : Float32)).toBits

#guard checks32 (finite32 0.37)
#guard checks32 special32
#guard (max32 special32).isNaN

end NumLean.Tests.ComplexTensorMapEval
