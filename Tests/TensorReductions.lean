module

public import NumLean
public meta import NumLean

/-! `Tensor.sum` (`NumLean/Data/Tensor/Algebra/VMul.lean`): the sum of all entries through
`tensorSum`. At `Float64` and `Float32` it is bit-equal to the left fold from `0` over the entries
(samples with inexact sums, cancellation of `1e16`), for a vector and for a `2 × 3` matrix in the
order of `IndexType.fromFin`. At `ℝ` it is the `Finset` sum (`Tensor.sum_eq_sum`). -/

@[expose] public section

namespace NumLean.Tests.TensorReductions

open NumLean

def vec64 : Float64^[5] := ⊞[0.1, 0.2, 0.3, 1e16, -1e16]
def vec32 : Float32^[5] := ⊞[0.1, 0.2, 0.3, 1e16, -1e16]
def mat64 : Float64^[2, 3] := ⊞[[0.1, 0.2, 0.3], [1e16, -1e16, 0.7]]
def mat32 : Float32^[2, 3] := ⊞[[0.1, 0.2, 0.3], [1e16, -1e16, 0.7]]

#guard vec64.sum.toBits == (Fin.foldl 5 (fun s i => s + vec64[i]) 0).toBits
#guard vec32.sum.toBits == (Fin.foldl 5 (fun s i => s + vec32[i]) 0).toBits

#guard mat64.sum.toBits ==
  (Fin.foldl 6 (fun s j => s + mat64[(IndexType.fromFin j : Fin 2 × Fin 3)]) 0).toBits
#guard mat32.sum.toBits ==
  (Fin.foldl 6 (fun s j => s + mat32[(IndexType.fromFin j : Fin 2 × Fin 3)]) 0).toBits

example (x : ℝ^[3]) : x.sum = ∑ i : Fin 3, x[i] := Tensor.sum_eq_sum x

end NumLean.Tests.TensorReductions
