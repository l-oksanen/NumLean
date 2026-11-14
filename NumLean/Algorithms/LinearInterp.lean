module

public import NumLean.Interfaces.Algebra.RCLike.Basic
public import NumLean.Data.Tensor.Basic
public import NumLean.Data.Tensor.Notation
public import NumLean.Mathlib.Analysis.LinearInterp

@[expose] public section

/-!
# 1-D linear interpolation as an example algorithm

`Tensor.linearInterp f s` (`f.linearInterp s`) interpolates the nodes `f : R^[n+1]`, at unit
spacing `0, …, n`, at the grid coordinate `s`: with `k = cellIndex s n` (the clamped `⌊s⌋`, so
that every `s`, even `NaN` or `±∞`, indexes safely) and the fractional part `t = s - floor s`, it
returns `f[k] + t * (f[k'] - f[k])` with `k'` the next node. The real counterpart and its
Lipschitz bound are the toolkit of `NumLean/Mathlib/Analysis/LinearInterp.lean`.

The rounding error of `linearInterp` is bounded in `NumLean/Rounding/Algorithms.lean`.
-/

namespace NumLean.Tensor

section Def

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]

/-- Linear interpolation of the nodes `f 0, …, f n` (unit spacing) at the grid coordinate `s`:
`f[k] + t * (f[k'] - f[k])` with `k = cellIndex s n` and `t = s - floor s`. The cell index is
clamped to `[0, n]`, so every `s`, finite or not, is memory-safe. -/
@[inline] def linearInterp {n : ℕ} (f : R^[n + 1]) (s : R) : R :=
  let k := ROps.cellIndex s n
  let t := s - ROps.floor s
  f[k] + t * (f[Fin.clamp (k + 1) n] - f[k])

end Def

end NumLean.Tensor
