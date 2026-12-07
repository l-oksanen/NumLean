/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-! `Tensor.outer` (`NumLean/Tensor/LinAlg.lean`): the outer product `x ⊗ y` with entries
`x[i] * y[j]`, one fresh-output `tensorGemmNew` over an inner axis of length `1`.

At `Float64` it is bit-equal to `Tensor.ofFn fun ij => x[ij.1] * y[ij.2]`. The samples have no zero
entries: if the kernel accumulates from `0`, a `-0` product comes out as `+0`, so the bits of a
zero entry are not pinned. At `ℝ` the entry law is `Tensor.Lemmas.getElem_outer`; `Tensor.Lemmas.getElem_reindex`
is the general entry law of `reindex`.

`Tensor.transpose` (`NumLean/Tensor/Operations.lean`): one `View.extract` gather of the swap
view. At `Float64` it is bit-equal to `Tensor.ofFn fun ji => A[ji.2, ji.1]`, for a plain and for a
nested row index type; `Tensor.Lemmas.getElem_transpose` holds at every storage, floats included. -/

@[expose] public section

namespace NumLean.Tests.TensorOuterTranspose

open NumLean

def x3 : Float64^[3] := ⊞[0.1, -2.5, 3.75]
def y4 : Float64^[4] := ⊞[1.5, -0.3, 7.0, -1e10]

def outerRef (x : Float64^[3]) (y : Float64^[4]) : Float64^[3, 4] :=
  Tensor.ofFn fun ij : Fin 3 × Fin 4 => x[ij.1] * y[ij.2]

#guard (x3.outer y4).toVector.toArray.map Float.toBits ==
  (outerRef x3 y4).toVector.toArray.map Float.toBits

/-- A product index type `I := Fin 2 × Fin 3`. -/
def xp : Tensor Float64 (Fin 2 × Fin 3) := Tensor.ofFn fun ij => 0.5 + ij.1.val * 1.25 - ij.2.val * 0.7
def yp : Float64^[4] := ⊞[1.5, -0.3, 7.0, -1e10]

#guard (xp.outer yp).toVector.toArray.map Float.toBits ==
  (Tensor.ofFn fun ij : (Fin 2 × Fin 3) × Fin 4 => xp[ij.1] * yp[ij.2] :
    Tensor Float64 ((Fin 2 × Fin 3) × Fin 4)).toVector.toArray.map Float.toBits

example (x : ℝ^[3]) (y : ℝ^[4]) (i : Fin 3) (j : Fin 4) : (x.outer y)[i, j] = x[i] * y[j] :=
  Tensor.Lemmas.getElem_outer x y i j

example (x : ℝ^[6]) (j : Fin 2 × Fin 3) :
    (x.reindex (J := Fin 2 × Fin 3) rfl)[j] =
      x[(IndexType.fromFin (Fin.cast rfl (IndexType.toFin j)) : Fin 6)] :=
  Tensor.Lemmas.getElem_reindex x rfl j

/-! ### `Tensor.transpose` -/

def a34 : Float64^[3, 4] := Tensor.ofFn fun ij => 0.1 + ij.1.val * 1.25 - ij.2.val * 0.7 + 1e-17

#guard a34.transpose.toVector.toArray.map Float.toBits ==
  (Tensor.ofFn fun ji : Fin 4 × Fin 3 => a34[ji.2, ji.1] : Float64^[4, 3]).toVector.toArray.map
    Float.toBits

/-- A nested row index type `(Fin 2 × Fin 3) × Fin 4`, with a `-0` and a `NaN` entry. -/
def ap : Tensor Float64 ((Fin 2 × Fin 3) × Fin 4) :=
  Tensor.ofFn fun ij =>
    if ij.1 = (1, 2) ∧ ij.2 = 3 then -0.0
    else if ij.1 = (0, 1) ∧ ij.2 = 2 then 0.0 / 0.0
    else 0.5 + ij.1.1.val * 1.25 - ij.1.2.val * 0.7 + ij.2.val * 3.1

#guard ap.transpose.toVector.toArray.map Float.toBits ==
  (Tensor.ofFn fun ji : Fin 4 × (Fin 2 × Fin 3) => ap[ji.2, ji.1] :
    Tensor Float64 (Fin 4 × (Fin 2 × Fin 3))).toVector.toArray.map Float.toBits

example (A : Float64^[3, 4]) (i : Fin 3) (j : Fin 4) : A.transpose[j, i] = A[i, j] := by
  simp

example (A : Tensor Float64 ((Fin 2 × Fin 3) × Fin 4)) : A.transpose.transpose = A := by
  simp

end NumLean.Tests.TensorOuterTranspose
