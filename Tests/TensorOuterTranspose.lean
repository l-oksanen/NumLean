module

public import NumLean
public meta import NumLean

/-! `Tensor.outer` (`NumLean/Data/Tensor/Algebra/VMul.lean`): the outer product `x ⊗ y` with entries
`x[i] * y[j]`, one fresh-output `tensorGemmNew` over an inner axis of length `1`.

At `Float64` it is bit-equal to `Tensor.ofFn fun ij => x[ij.1] * y[ij.2]`. The samples have no zero
entries: if the kernel accumulates from `0`, a `-0` product comes out as `+0`, so the bits of a
zero entry are not pinned. At `ℝ` the entry law is `Tensor.getElem_outer`; `Tensor.getElem_reindex`
is the general entry law of `reindex`. -/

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
  Tensor.getElem_outer x y i j

example (x : ℝ^[6]) (j : Fin 2 × Fin 3) :
    (x.reindex (J := Fin 2 × Fin 3) rfl)[j] =
      x[(IndexType.fromFin (Fin.cast rfl (IndexType.toFin j)) : Fin 6)] :=
  Tensor.getElem_reindex x rfl j

end NumLean.Tests.TensorOuterTranspose
