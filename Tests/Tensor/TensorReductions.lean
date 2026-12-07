/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-! `Tensor.sum` (`NumLean/Tensor/LinAlg.lean`): the sum of all entries through
`tensorSum`. At `Float64` and `Float32` it is bit-equal to the left fold from `0` over the entries
(samples with inexact sums, cancellation of `1e16`), for a vector and for a `2 × 3` matrix in the
order of `IndexType.fromFin`. At `ℝ` it is the `Finset` sum (`Tensor.Lemmas.sum_eq_sum`). -/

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

/-! `minEntry` (`NumLean/Tensor/Operations.lean`) is the negated max kernel on negated entries. At
floats it is bit for bit the left fold of `ROps.min` from the first entry: samples with negative
entries, a `+0`/`-0` tie in both orders and an infinity. A `NaN` entry propagates. -/

def min64 (x : Float64^[6]) : Bool :=
  x.minEntry.toBits == (Fin.foldl 5 (fun m i => ROps.min m x[i.succ]) x[0]).toBits
def min32 (x : Float32^[6]) : Bool :=
  x.minEntry.toBits == (Fin.foldl 5 (fun m i => ROps.min m x[i.succ]) x[0]).toBits

#guard min64 ⊞[3.5, -1.25, 7.0, -2.5, 0.1, 4.0]
#guard min64 ⊞[0.0, -0.0, 1.0, 0.0, 2.0, -0.0]
#guard min64 ⊞[-0.0, 0.0, 1.0, -0.0, 2.0, 0.0]
#guard min64 ⊞[0.0, -0.0, 0.0, -0.0, 0.0, -0.0]
#guard min64 ⊞[-0.0, 0.0, -0.0, 0.0, -0.0, 0.0]
#guard min64 ⊞[1.0, 1.0 / 0.0, -1.0 / 0.0, 2.0, 1.0 / 0.0, 3.0]
#guard min64 ⊞[1.0, 1.0 / 0.0, 2.0, 1.0 / 0.0, 3.0, 1.0 / 0.0]
#guard (⊞[3.5, 0.0 / 0.0, 7.0, -2.5, 0.1, 4.0] : Float64^[6]).minEntry.isNaN
#guard (⊞[3.5, 1.0, 7.0, -2.5, 0.1, 0.0 / 0.0] : Float64^[6]).minEntry.isNaN
#guard min32 ⊞[3.5, -1.25, 7.0, -2.5, 0.1, 4.0]
#guard min32 ⊞[0.0, -0.0, 1.0, 0.0, 2.0, -0.0]
#guard min32 ⊞[-0.0, 0.0, 1.0, -0.0, 2.0, 0.0]
#guard min32 ⊞[0.0, -0.0, 0.0, -0.0, 0.0, -0.0]
#guard min32 ⊞[-0.0, 0.0, -0.0, 0.0, -0.0, 0.0]
#guard min32 ⊞[1.0, 1.0 / 0.0, -1.0 / 0.0, 2.0, 1.0 / 0.0, 3.0]
#guard min32 ⊞[1.0, 1.0 / 0.0, 2.0, 1.0 / 0.0, 3.0, 1.0 / 0.0]
#guard (⊞[3.5, 0.0 / 0.0, 7.0, -2.5, 0.1, 4.0] : Float32^[6]).minEntry.isNaN
#guard (⊞[3.5, 1.0, 7.0, -2.5, 0.1, 0.0 / 0.0] : Float32^[6]).minEntry.isNaN

example (x : ℝ^[3]) : x.minEntry = Fin.foldl 2 (fun m i => ROps.min m x[i.succ]) x[0] :=
  Tensor.Lemmas.minEntry_eq_foldl x

example (x : ℝ^[3]) : x.sum = ∑ i : Fin 3, x[i] := Tensor.Lemmas.sum_eq_sum x

end NumLean.Tests.TensorReductions
