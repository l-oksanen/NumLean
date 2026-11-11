module

public import NumLean
public meta import NumLean

/-! The user API `Tensor.map` and `Tensor.zipWith` (`NumLean/Data/Tensor/Map.lean`): the kernel and
its proof are inferred by `compile_kernel`, at `Float64`, `Float32` and `ℝ`. -/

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

end NumLean.Tests.TensorMap
