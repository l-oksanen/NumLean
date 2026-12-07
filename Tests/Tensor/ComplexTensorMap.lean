/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-! The user API `Tensor.cmap`, `czipWith`, `cmapMax` and `cmapSum`
(`NumLean/Tensor/Operations.lean`): the kernel and its proof are inferred by `compile_map`,
at `Complex64` and `ℂ`, with a captured scalar of each sort and inside a `fun c =>`. The maximum
modulus and the squared Frobenius norm are stated by their laws and checked bit for bit against
`Fin.foldl`/`Tensor.ofFn` references. -/

@[expose] public section

namespace NumLean.Tests.ComplexTensorMap

open NumLean

/-! ### Inference at `Complex64` -/

def cmapC64 (x : Complex64^[4]) : Complex64^[4] :=
  x.cmap fun z => z * z + star z

/-- A captured complex scalar and a captured real scalar become parameters. -/
def cmapC64Params (c : Complex64) (s : Float64) (x : Complex64^[4]) : Complex64^[4] :=
  x.cmap fun z => z * c + RCOps.make (RCOps.re z * s) (RCOps.im z)

/-- Inside a `fun c =>`. -/
def cmapLam : Complex64 → Complex64^[4] → Complex64^[4] :=
  fun c x => x.cmap fun z => z * c

def czipC64 (c : Complex64) (x y : Complex64^[4]) : Complex64^[4] :=
  x.czipWith (fun a b => a * star b + c * a) y

def maxAbsC64 (x : Complex64^[4]) : Float64 :=
  x.cmapMax fun z => RCOps.cabs z

def frobC64 (x : Complex64^[4]) : Float64 :=
  x.cmapSum fun z => RCOps.re z * RCOps.re z + RCOps.im z * RCOps.im z

/-- A real parameter in a reduction. -/
def sumShiftC64 (s : Float64) (x : Complex64^[4]) : Float64 :=
  x.cmapSum fun z => RCOps.cabs z - s

/-! ### Inference at `ℂ` -/

noncomputable def cmapC (c : ℂ) (s : ℝ) (x : ℂ^[3]) : ℂ^[3] :=
  x.cmap fun z => z * c + RCOps.make (RCOps.re z * s) (RCOps.im z)

noncomputable def czipC (c : ℂ) (x y : ℂ^[3]) : ℂ^[3] :=
  x.czipWith (fun a b => a * star b + c * a) y

noncomputable def maxAbsC (x : ℂ^[3]) : ℝ :=
  x.cmapMax fun z => RCOps.cabs z

noncomputable def frobC (x : ℂ^[3]) : ℝ :=
  x.cmapSum fun z => RCOps.re z * RCOps.re z + RCOps.im z * RCOps.im z

/-! ### The laws -/

/-- The maximum modulus, in `x[i]` form. -/
example (x : Complex64^[4]) :
    x.cmapMax (fun z => RCOps.cabs z) =
      Fin.foldl 3 (fun m i => ROps.max m (RCOps.cabs x[i.succ])) (RCOps.cabs x[0]) :=
  Tensor.Lemmas.cmapMax_eq_foldl _ _ _

example (x : ℂ^[3]) :
    x.cmapMax (fun z => RCOps.cabs z) =
      Fin.foldl 2 (fun m i => ROps.max m (RCOps.cabs x[i.succ])) (RCOps.cabs x[0]) :=
  Tensor.Lemmas.cmapMax_eq_foldl _ _ _

/-- The Frobenius sum, in `x[i]` form. -/
example (x : Complex64^[4]) :
    frobC64 x = Fin.foldl 4 (fun s i => s + (RCOps.re x[i] * RCOps.re x[i] +
      RCOps.im x[i] * RCOps.im x[i])) 0 :=
  Tensor.Lemmas.cmapSum_eq_foldl_fin _ _ _

example (x : ℂ^[3]) :
    frobC x = Fin.foldl 3 (fun s i => s + (RCOps.re x[i] * RCOps.re x[i] +
      RCOps.im x[i] * RCOps.im x[i])) 0 :=
  Tensor.Lemmas.cmapSum_eq_foldl_fin _ _ _

/-- The entry laws, through `simp`, at `ℂ`. -/
example (c : ℂ) (s : ℝ) (x : ℂ^[3]) (i : Fin 3) :
    (cmapC c s x)[i] = x[i] * c + RCOps.make (RCOps.re x[i] * s) (RCOps.im x[i]) := by
  simp [cmapC]

example (c : ℂ) (x y : ℂ^[3]) (i : Fin 3) :
    (czipC c x y)[i] = x[i] * star y[i] + c * x[i] := by
  simp [czipC]

noncomputable def cmapLamC (c : ℂ) (x : ℂ^[3]) : ℂ^[3] := x.cmap fun z => z * c

example (c : ℂ) (x : ℂ^[3]) :
    cmapLamC c x = (Tensor.ofFn fun i => x[i] * c : ℂ^[3]) :=
  Tensor.Lemmas.cmap_eq_ofFn _ _ _ _

/-! ### Bit for bit against `Tensor.ofFn` and `Fin.foldl` at `Complex64` -/

def sample : Complex64^[4] :=
  Tensor.ofFn fun i : Fin 4 => ⟨[0.5, -1.25, 3.0, 0.0][i], [2.0, 0.75, -4.5, -0.0][i]⟩

def sample2 : Complex64^[4] :=
  Tensor.ofFn fun i : Fin 4 => ⟨[1.5, 0.25, -2.0, 8.0][i], [-1.0, 3.5, 0.5, 0.125][i]⟩

def bits (x : Complex64^[4]) : Array (UInt64 × UInt64) :=
  x.toVector.toArray.map fun z => (z.re.toBits, z.im.toBits)

#guard bits (cmapC64 sample) ==
  bits (Tensor.ofFn fun i => sample[i] * sample[i] + star sample[i])

#guard bits (cmapC64Params ⟨2, -1⟩ 3.0 sample) ==
  bits (Tensor.ofFn fun i => sample[i] * (⟨2, -1⟩ : Complex64) +
    RCOps.make (RCOps.re sample[i] * 3.0) (RCOps.im sample[i]))

#guard bits (cmapLam ⟨2, -1⟩ sample) ==
  bits (Tensor.ofFn fun i => sample[i] * (⟨2, -1⟩ : Complex64))

#guard bits (czipC64 ⟨2, -1⟩ sample sample2) ==
  bits (Tensor.ofFn fun i => sample[i] * star sample2[i] + (⟨2, -1⟩ : Complex64) * sample[i])

#guard (maxAbsC64 sample).toBits ==
  (Fin.foldl 3 (fun m i => ROps.max m (RCOps.cabs sample[i.succ])) (RCOps.cabs sample[0])).toBits

#guard (frobC64 sample).toBits ==
  (Fin.foldl 4 (fun s i => s + (RCOps.re sample[i] * RCOps.re sample[i] +
    RCOps.im sample[i] * RCOps.im sample[i])) (0 : Float64)).toBits

#guard (sumShiftC64 0.5 sample).toBits ==
  (Fin.foldl 4 (fun s i => s + (RCOps.cabs sample[i] - 0.5)) (0 : Float64)).toBits

-- The inputs are unchanged by the calls (they are shared).
#guard bits sample == bits (Tensor.ofFn fun i : Fin 4 =>
  ⟨[0.5, -1.25, 3.0, 0.0][i], [2.0, 0.75, -4.5, -0.0][i]⟩)

end NumLean.Tests.ComplexTensorMap
