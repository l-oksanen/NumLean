module

public import NumLean.Data.Scalars.Float64.TensorRounding
public import NumLean.Data.Tensor.MaxEntry
public import NumLean.Data.Tensor.Notation
public meta import NumLean

@[expose] public section

/-!
# Tests of the max reduction `Tensor.maxEntry`

The run-time value on a `Float^[4]` literal and the three exactness lemmas at `Float`.
-/

namespace NumLean.Tests.LogSumExp

open NumLean Tensor

/-- info: 7.500000 -/
#guard_msgs in
#eval (⊞[1.0, -3, 7.5, 2] : Float^[4]).maxEntry

example {n : ℕ} (x : Float^[n + 1]) (hx : ∀ i : Fin (n + 1), ROps.isFinite x[i] = true) :
    ROps.isFinite x.maxEntry = true :=
  isFinite_maxEntry x hx

example {n : ℕ} (x : Float^[n + 1]) (hx : ∀ i : Fin (n + 1), ROps.isFinite x[i] = true)
    (i : Fin (n + 1)) : toReal x[i] ≤ toReal x.maxEntry :=
  toReal_le_toReal_maxEntry x hx i

example {n : ℕ} (x : Float^[n + 1]) (hx : ∀ i : Fin (n + 1), ROps.isFinite x[i] = true) :
    ∃ i : Fin (n + 1), toReal x.maxEntry = toReal x[i] :=
  exists_toReal_maxEntry_eq x hx

end NumLean.Tests.LogSumExp
