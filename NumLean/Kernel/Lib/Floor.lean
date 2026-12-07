/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.KFun

/-!
# The floor of a real whose range the caller proves: `floorIn lo hi`

`Lib.floorIn lo hi x` is the integer `⌊x⌋` (`ROps.floorInt x`) of a real whose floor the caller proves to be in
`[lo, hi)`, with `lo` and `hi` Lean integers known when the kernel is built. In a kernel it is called as
`floorIn[lo, hi](x)` (or by a name bound to `Lib.floorIn lo hi`), and its result has the range `[lo, hi - 1]`
for both bound analyses (`Kernel.bound`, `Kernel.boundsWhen`): `tile[floorIn[0, B](ξ)]` needs no bounds test
beyond `B ≤` the size of `tile`.

**The precondition** (`Prim.pre?`): `x` is finite and `lo ≤ ⌊x⌋ < hi`. The meaning stays total (the floor, `0`
for NaN and `±∞`), so the semantics of a kernel does not change; the precondition is what the range rule and the
compiled text need. A launch of a kernel that calls `floorIn` runs the compiled code only with a proof that every
call satisfies it (`Kernel.CallsPre`), stated over the inputs of the launch.

**The text**: for `0 ≤ lo` and `hi ≤ 2^31` one truncating conversion `(int)x` (`LibOp.truncI32`: under the
precondition truncation is the floor); for `-2^31 ≤ lo < 0` the conversion and a correction by one for a negative
non-integer (`LibOp.floorI32`); outside `-2^31 ≤ lo`, `hi ≤ 2^31` none (`lib := none`: the kernel runs the
semantics). No clamp: a point out of its range is a failed proof, not a snapped index.

The bridges from facts about `toReal` of the argument (or about an exact real) to the precondition are in
`Lib/FloorLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Lib

/-- The library operation of `floorIn lo hi`: the conversion when `0 ≤ lo`, the conversion and a correction when
`lo < 0`, none when the range does not fit `int` (`[-2^31, 2^31)`). -/
def floorInOp (lo hi : Int) : Option (LibOp [.real] .int) :=
  if -2 ^ 31 ≤ lo ∧ hi ≤ 2 ^ 31 then some (if 0 ≤ lo then .truncI32 else .floorI32) else none

/-- **`floorIn lo hi x`: the floor `⌊x⌋` of a real whose floor the caller proves to be in `[lo, hi)`.** The
compiled code is one truncating conversion (`0 ≤ lo`) or a conversion and a correction (`lo < 0`); outside
`-2^31 ≤ lo`, `hi ≤ 2^31` no backend prints it (the kernel runs the semantics). -/
def floorIn (lo hi : Int) : Prim [.real] .int where
  name := "floorIn"
  spec xs := ROps.floorInt xs.1
  pre? := some fun xs => ROps.IsFinite xs.1 ∧ lo ≤ ROps.floorInt xs.1 ∧ ROps.floorInt xs.1 < hi
  range _ := some ⟨lo, hi - 1⟩
  range_sound := by
    intro R _ Rt _ v _ _ hp
    obtain ⟨_, h0, h1⟩ := hp
    exact ⟨h0, Int.le_sub_one_of_lt h1⟩
  lib := floorInOp lo hi
  lib_spec := by
    intro op h
    unfold floorInOp at h
    split at h
    · split at h <;> (cases h; intro _ _ _ _ _; rfl)
    · cases h
  lib_pre := by
    intro op h R _ Rt _ xs hp
    obtain ⟨hf, h0, h1⟩ := hp
    unfold floorInOp at h
    split at h
    · rename_i hr
      split at h
      · cases h; exact ⟨hf, by omega, by omega⟩
      · cases h; exact ⟨hf, by omega, by omega⟩
    · cases h

end Lib

end NumLean.KernelLang
