module

public import NumLean
public meta import NumLean

/-! The user API `Tensor.map`, `Tensor.zipWith`, `Tensor.mapMax` and `Tensor.mapSum`
(`NumLean/Data/Tensor/Map.lean`): the kernel and its proof are inferred by `compile_kernel`, at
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
  Tensor.map_eq_ofFn _ _ _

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

/-- The kernel of the shifted exponential has exactly one parameter, `m`. -/
example (m : Float64) (x : Float64^[5]) : Float64 :=
  x.mapSum (nparam := 1) fun v => ROps.exp (v - m)

noncomputable def sumExpReal (m : ℝ) (x : ℝ^[5]) : ℝ :=
  x.mapSum fun v => ROps.exp (v - m)

/-- `mapSum` on an index type that is not `Fin n`. -/
def sumExpFloat64Mat (m : Float64) (A : Float64^[2, 3]) : Float64 :=
  A.mapSum fun v => ROps.exp (v - m)

/-- The laws, in the shapes of `Tensor.maxEntry` and `sumExpSub`. -/
example (x : Float64^[5]) :
    maxFloat64 x = Fin.foldl 4 (fun m i => ROps.max m x[i.succ]) x[0] :=
  Tensor.mapMax_eq_foldl _ _ _

example (x : Float64^[5]) : maxFloat64 x = x.maxEntry :=
  Tensor.mapMax_eq_foldl _ _ _

example (m : Float64) (x : Float64^[5]) :
    sumExpFloat64 m x = Fin.foldl 5 (fun s i => s + ROps.exp (x[i] - m)) 0 :=
  Tensor.mapSum_eq_foldl_fin _ _ _

example (m : ℝ) (x : ℝ^[5]) :
    sumExpReal m x = Fin.foldl 5 (fun s i => s + ROps.exp (x[i] - m)) 0 :=
  Tensor.mapSum_eq_foldl_fin _ _ _

example (m : Float64) (A : Float64^[2, 3]) :
    sumExpFloat64Mat m A =
      Fin.foldl 6 (fun s j => s + ROps.exp (A[(IndexType.fromFin j : Fin 2 × Fin 3)] - m)) 0 :=
  Tensor.mapSum_eq_foldl _ _ _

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

end NumLean.Tests.TensorMap
