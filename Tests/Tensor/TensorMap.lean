/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-! The user API `Tensor.map`, `Tensor.zipWith`, `Tensor.mapMax` and `Tensor.mapSum`
(`NumLean/Kernel/Map.lean`): the kernel is translated by `compile_map`, at
`Float64`, `Float32` and `ℝ`. -/

@[expose] public section

namespace NumLean.Tests.TensorMap

open NumLean

def mapFloat64 (x : Float64^[5]) : Float64^[5] :=
  x.map fun v => 2 * ROps.sin v + ROps.exp v

def mapFloat32 (x : Float32^[5]) : Float32^[5] :=
  x.map fun v => 2 * ROps.sin v + ROps.exp v

noncomputable def mapReal (x : ℝ^[5]) : ℝ^[5] :=
  x.map fun v => 2 * ROps.sin v + ROps.exp v

/-- A captured scalar becomes a parameter. -/
def zipFloat64 (c : Float64) (x y : Float64^[5]) : Float64^[5] :=
  x.zipWith (fun a b => ROps.max a (b * c)) y

noncomputable def zipReal (c : ℝ) (x y : ℝ^[5]) : ℝ^[5] :=
  x.zipWith (fun a b => ROps.max a (b * c)) y

/-- The entry law, through `simp`. -/
example (c : Float64) (x y : Float64^[5]) (i : Fin 5) :
    (zipFloat64 c x y)[i] = ROps.max x[i] (y[i] * c) := by
  simp [zipFloat64]

example (x : Float64^[5]) (i : Fin 5) :
    (mapFloat64 x)[i] = 2 * ROps.sin x[i] + ROps.exp x[i] := by
  simp [mapFloat64]

example (x : ℝ^[5]) :
    mapReal x = (Tensor.ofFn fun i : Fin 5 => 2 * ROps.sin x[i] + ROps.exp x[i] : ℝ^[5]) :=
  Tensor.Lemmas.map_eq_ofFn _ _ _

/-! A lemma about a map of any function quantifies over the kernel, a function of the tensor (the recipes of
`docs/migrations/2026-12-kernel-launch.md`). -/

example {n : Nat} (f : ℝ → ℝ) (x : ℝ^[n]) (c : ∀ x : ℝ^[n], KernelLang.MapKernel ℝ (fun i : Fin n => f x[i]) x)
    (i : Fin n) : (x.map f c)[i] = f x[i] := by simp

example {n : Nat} (f : ℝ → ℝ → ℝ) (x y : ℝ^[n])
    (c : ∀ x y : ℝ^[n], KernelLang.MapKernel ℝ (fun i : Fin n => f x[i] y[i]) x) (i : Fin n) :
    (x.zipWith f y c)[i] = f x[i] y[i] := by simp

example {n : Nat} (f : ℝ → ℝ) (x : ℝ^[n])
    (c : ∀ x : ℝ^[n], KernelLang.ReduceKernel ℝ (Fin.foldl n (fun s i => s + f x[i]) 0)) :
    x.mapSum f c = Fin.foldl n (fun s i => s + f x[i]) 0 := Tensor.Lemmas.mapSum_eq_foldl_fin f x c

/-- Bit-equal to `Tensor.ofFn` at `Float64` and `Float32`. -/
def sample64 : Float64^[5] := ⊞[0.5, -1.25, 3.0, 0.0, 7.5]
def sample32 : Float32^[5] := ⊞[0.5, -1.25, 3.0, 0.0, 7.5]

#guard (mapFloat64 sample64).toVector.toArray.map Float.toBits ==
  (Tensor.ofFn fun i => 2 * ROps.sin sample64[i] + ROps.exp sample64[i] :
    Float64^[5]).toVector.toArray.map Float.toBits
#guard (mapFloat32 sample32).toVector.toArray.map Float32.toBits ==
  (Tensor.ofFn fun i => 2 * ROps.sin sample32[i] + ROps.exp sample32[i] :
    Float32^[5]).toVector.toArray.map Float32.toBits
#guard (zipFloat64 2.0 sample64 sample64).toVector.toArray.map Float.toBits ==
  (Tensor.ofFn fun i => ROps.max sample64[i] (sample64[i] * 2.0) :
    Float64^[5]).toVector.toArray.map Float.toBits

/-! `mapMax` and `mapSum`: the kernel is inferred (one parameter `m` for the shifted
exponential). -/

def maxFloat64 (x : Float64^[5]) : Float64 :=
  x.mapMax fun v => v

def maxFloat32 (x : Float32^[5]) : Float32 :=
  x.mapMax fun v => v

def sumExpFloat64 (m : Float64) (x : Float64^[5]) : Float64 :=
  x.mapSum fun v => ROps.exp (v - m)

def sumExpFloat32 (m : Float32) (x : Float32^[5]) : Float32 :=
  x.mapSum fun v => ROps.exp (v - m)

noncomputable def sumExpReal (m : ℝ) (x : ℝ^[5]) : ℝ :=
  x.mapSum fun v => ROps.exp (v - m)

/-- `mapSum` on an index type that is not `Fin n`. -/
def sumExpFloat64Mat (m : Float64) (A : Float64^[2, 3]) : Float64 :=
  A.mapSum fun v => ROps.exp (v - m)

/-- The laws, in the shapes of `Tensor.maxEntry` and `sumExpSub`. -/
example (x : Float64^[5]) :
    maxFloat64 x = Fin.foldl 4 (fun m i => ROps.max m x[i.succ]) x[0] :=
  Tensor.Lemmas.mapMax_eq_foldl _ _ _

example (x : Float64^[5]) : maxFloat64 x = x.maxEntry := rfl

example (m : Float64) (x : Float64^[5]) :
    sumExpFloat64 m x = Fin.foldl 5 (fun s i => s + ROps.exp (x[i] - m)) 0 :=
  Tensor.Lemmas.mapSum_eq_foldl_fin _ _ _

example (m : ℝ) (x : ℝ^[5]) :
    sumExpReal m x = Fin.foldl 5 (fun s i => s + ROps.exp (x[i] - m)) 0 :=
  Tensor.Lemmas.mapSum_eq_foldl_fin _ _ _

example (m : Float64) (A : Float64^[2, 3]) :
    sumExpFloat64Mat m A =
      Fin.foldl 6 (fun s j => s + ROps.exp (A[(IndexType.fromFin j : Fin 2 × Fin 3)] - m)) 0 :=
  Tensor.Lemmas.mapSum_eq_foldl _ _ _

/-- Bit-equal to the `Fin.foldl` loops at `Float64` and `Float32`, with a `NaN` entry for the
max. -/
def sampleNaN64 : Float64^[5] := ⊞[0.5, -1.25, 0.0 / 0.0, 3.0, 7.5]
def sampleMat64 : Float64^[2, 3] := ⊞[[0.5, -1.25, 3.0], [0.0, 7.5, 2.25]]

#guard (maxFloat64 sample64).toBits ==
  (Fin.foldl 4 (fun m i => ROps.max m sample64[i.succ]) sample64[0]).toBits
#guard (maxFloat64 sampleNaN64).toBits ==
  (Fin.foldl 4 (fun m i => ROps.max m sampleNaN64[i.succ]) sampleNaN64[0]).toBits
#guard (maxFloat64 sampleNaN64).isNaN
#guard (maxFloat32 sample32).toBits ==
  (Fin.foldl 4 (fun m i => ROps.max m sample32[i.succ]) sample32[0]).toBits
#guard (sumExpFloat64 1.5 sample64).toBits ==
  (Fin.foldl 5 (fun s i => s + ROps.exp (sample64[i] - 1.5)) (0 : Float64)).toBits
#guard (sumExpFloat32 1.5 sample32).toBits ==
  (Fin.foldl 5 (fun s i => s + ROps.exp (sample32[i] - 1.5)) (0 : Float32)).toBits
#guard (sumExpFloat64Mat 1.5 sampleMat64).toBits ==
  (Fin.foldl 6 (fun s j =>
    s + ROps.exp (sampleMat64[(IndexType.fromFin j : Fin 2 × Fin 3)] - 1.5)) (0 : Float64)).toBits

/-! ### Under binders, with `let`/`have`-bound captures

`compile_map` runs after the elaborator has closed the binders of the body (`fun`, `do` loops,
`have`, `let`); these forms must elaborate, including a `let`-bound capture. -/

def sample8 : Float64^[8] := ⊞[0.5, -1.25, 3.0, 0.0, 7.5, -0.0, 2.25, -4.0]

/-- Under a `fun` of the body: `c` is one parameter. -/
def mapUnderFun (x : Float64^[8]) : Float64 → Float64^[8] :=
  fun c => x.map fun v => v * c

/-- In the body of a `do` loop. -/
def mapInLoop (c : Float64) (x : Float64^[8]) : Float64^[8] := Id.run do
  let mut y := x
  for _ in [0:3] do
    y := y.map fun v => v * c
  return y

/-- In `have` bodies, capturing the `have`-bound sum. -/
def mapHaves (x : Float64^[8]) : Float64^[8] :=
  have e := x.map fun v => ROps.exp v
  have s := e.mapSum fun v => v
  e.map fun v => v / s

/-- Under an applied `fun`. -/
def mapAppliedFun (t : Float64) (x : Float64^[8]) : Float64^[8] :=
  (fun s => x.map fun v => v / s) (t + t)

/-- A `let`-bound capture. -/
def mapLetCapture (t : Float64) (x : Float64^[8]) : Float64^[8] :=
  let s := t + t
  x.map fun v => v / s

/-- A `let`-bound reduction captured by the map. -/
def mapLetMax (x : Float64^[8]) : Float64^[8] :=
  let m := x.maxEntry
  x.map fun v => ROps.exp (v - m)

/-- The bits of the entries, for bit-equality checks. -/
def bits8 (y : Float64^[8]) : Array UInt64 := y.toVector.toArray.map Float.toBits

#guard bits8 (mapUnderFun sample8 1.5) ==
  bits8 (Tensor.ofFn fun i => sample8[i] * 1.5)
#guard bits8 (mapInLoop 1.5 sample8) ==
  bits8 (Tensor.ofFn fun i => sample8[i] * 1.5 * 1.5 * 1.5)
#guard bits8 (mapHaves sample8) ==
  (let e : Float64^[8] := Tensor.ofFn fun i => ROps.exp sample8[i]
   let s := Fin.foldl 8 (fun s i => s + e[i]) 0
   bits8 (Tensor.ofFn fun i => e[i] / s))
#guard bits8 (mapAppliedFun 0.75 sample8) ==
  bits8 (Tensor.ofFn fun i => sample8[i] / (0.75 + 0.75))
#guard bits8 (mapLetCapture 0.75 sample8) ==
  bits8 (Tensor.ofFn fun i => sample8[i] / (0.75 + 0.75))
#guard bits8 (mapLetMax sample8) ==
  bits8 (Tensor.ofFn fun i => ROps.exp (sample8[i] - sample8.maxEntry))

/-! The `softmax` shape on a generic scalar and storage: `let`-bound `m` and `s` are captured. -/

section Generic

variable {R Rs : Type} [RealModelOps R Rs]

/-- `softmax` written with `mapMax`, `map` and `mapSum`. -/
def softmaxShape {n : Nat} (x : Tensor R (Fin (n + 1))) : Tensor R (Fin (n + 1)) :=
  let m := x.mapMax fun v => v
  let e := x.map fun v => ROps.exp (v - m)
  let s := e.mapSum fun v => v
  e.map fun v => v / s

end Generic

#guard bits8 (softmaxShape sample8) ==
  (let m := sample8.maxEntry
   let e : Float64^[8] := Tensor.ofFn fun i => ROps.exp (sample8[i] - m)
   let s := Fin.foldl 8 (fun s i => s + e[i]) 0
   bits8 (Tensor.ofFn fun i => e[i] / s))

-- The two-pass `Tensor.softmax` (`exp` recomputed in the final map) is bit for bit the form that
-- stores the exponentials first.
#guard bits8 sample8.softmax == bits8 (softmaxShape sample8)

/-- The laws rewrite after `unfold`: the kernel filled by `compile_map` has the type that the map asks for. -/
example (x : Float64^[5]) :
    maxFloat64 x = Fin.foldl 4 (fun m i => ROps.max m x[i.succ]) x[(0 : Fin 5)] := by
  unfold maxFloat64
  rw [Tensor.Lemmas.mapMax_eq_foldl]

example (x : Float64^[5]) :
    maxFloat64 x = Fin.foldl 4 (fun m i => ROps.max m x[i.succ]) x[(0 : Fin 5)] := by
  simp only [maxFloat64, Tensor.Lemmas.mapMax_eq_foldl]

example (x : Float64^[8]) (c : Float64) (i : Fin 8) : (mapUnderFun x c)[i] = x[i] * c := by
  unfold mapUnderFun
  rw [Tensor.Lemmas.getElem_map]

/-- Point-free functions: `x.map ROps.exp` and `x.zipWith ROps.max y`. -/
def mapPointFree (x : Float64^[5]) : Float64^[5] := x.map ROps.exp

def zipPointFree (x y : Float64^[5]) : Float64^[5] := x.zipWith ROps.max y

example (x : Float64^[5]) (i : Fin 5) : (mapPointFree x)[i] = ROps.exp x[i] := by
  unfold mapPointFree
  rw [Tensor.Lemmas.getElem_map]

example (x y : Float64^[5]) (i : Fin 5) : (zipPointFree x y)[i] = ROps.max x[i] y[i] := by
  unfold zipPointFree
  rw [Tensor.Lemmas.getElem_zipWith]

end NumLean.Tests.TensorMap
