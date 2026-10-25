module

public import NumLean
public import Mathlib.Basic.Real.Basic
public import Tests.STensorIR
public meta import NumLean
public meta import Tests.STensorIR

@[expose] public section

/-!
Checks of `STensor.set` (`NumLean/Data/STensor/Ops.lean`): values at `Float` at covered and fallback
shapes, the laws in the `get` form (generic, at `ℝ` and at `Float`), and the compiled code at
`Float`: at a literal index and a parameter value `set` is one constructor of field reads (the
index test folds), at a run-time index it is a comparison tree with no closure.

The wrappers take the old tensor borrowed (`@&`). With an owned `x` the compiler reuses its memory
when it is not shared (`isShared`, a `case` and the same single constructor), which is the better
code but not straight-line; `setOwnedV3` checks that variant for one constructor and no closure.
-/

namespace NumLean.Tests.STensorSet

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor NumLean.Tests.STensorIR

/-! ### Laws -/

section Laws

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {r : Rank} {s : Shape r}

example (x : STensor R s) (i : FinHTuple s) (v : R) : (x.set i v).get i = v := by simp

example (x : STensor R s) (i j : FinHTuple s) (v : R) (h : j ≠ i) :
    (x.set i v).get j = x.get j := by simp [h]

example (x : STensor R s) (i j : FinHTuple s) (v : R) (h : j ≠ i) : (x.set i v)[j] = x[j] := by
  simp [h]

open Classical in
example (x : STensor R s) (i j : FinHTuple s) (v : R) :
    (x.set i v).get j = if j = i then v else x.get j := getElem_set x i j v

example (x : STensor ℝ h(3)) (v : ℝ) :
    (x.set (ix1 ⟨1, by decide⟩) v).get (ix1 ⟨1, by decide⟩) = v := by simp

example (x : STensor ℝ h(3)) (v : ℝ) :
    (x.set (ix1 ⟨1, by decide⟩) v).get (ix1 ⟨2, by decide⟩) =
      x.get (ix1 ⟨2, by decide⟩) :=
  getElem_set_of_ne x (by simp [FinHTuple.ext_iff, ix1]) v

example (x : STensor Float h(2, 2)) (v : Float) :
    (x.set (ix2 ⟨1, by decide⟩ ⟨0, by decide⟩) v).get (ix2 ⟨1, by decide⟩ ⟨0, by decide⟩) =
      v := by
  simp

end Laws

/-! ### Compiled code at `Float` -/

@[noinline] def setV2 (x : @& STensor Float h(2)) (v : Float) : STensor Float h(2) :=
  x.set (ix1 ⟨1, by decide⟩) v
@[noinline] def setV3 (x : @& STensor Float h(3)) (v : Float) : STensor Float h(3) :=
  x.set (ix1 ⟨1, by decide⟩) v
@[noinline] def setM22 (x : @& STensor Float h(2, 2)) (v : Float) : STensor Float h(2, 2) :=
  x.set (ix2 ⟨1, by decide⟩ ⟨0, by decide⟩) v
@[noinline] def setM33 (x : @& STensor Float h(3, 3)) (v : Float) : STensor Float h(3, 3) :=
  x.set (ix2 ⟨2, by decide⟩ ⟨1, by decide⟩) v
@[noinline] def setOwnedV3 (x : STensor Float h(3)) (v : Float) : STensor Float h(3) :=
  x.set (ix1 ⟨1, by decide⟩) v
@[noinline] def setRun3 (x : @& STensor Float h(3)) (i : Fin 3) (v : Float) : STensor Float h(3) :=
  x.set (ix1 i) v
@[noinline] def setRunM22 (x : @& STensor Float h(2, 2)) (i j : Fin 2) (v : Float) :
    STensor Float h(2, 2) :=
  x.set (ix2 i j) v

/-- The number of occurrences of `needle` in the IR of the family of `decl`. -/
meta def countIn (decl : Lean.Name) (needle : String) : Lean.CoreM Nat := do
  return ((← irOfFamily decl (boxed := false)).splitOn needle).length - 1

run_meta do
  for d in [``setV2, ``setV3, ``setM22, ``setM33] do
    unless (← countIn d "ctor_") == 1 do
      throwError "{d}: not one `ctor_`:\n{← irOfFamily d (boxed := false)}"
    assertIRLacks d ["_lam_", "case", "Nat.", "HTuple", "app ", "pap "] (family := true)
      (boxed := false)
  -- owned: one constructor (the unshared case reuses `x`), no closure
  unless (← countIn ``setOwnedV3 "ctor_") == 1 do
    throwError "setOwnedV3: not one `ctor_`:\n{← irOfFamily ``setOwnedV3 (boxed := false)}"
  assertIRLacks ``setOwnedV3 ["_lam_", "Nat.", "HTuple", "app ", "pap "] (family := true)
    (boxed := false)
  -- run-time index: compiles, no closure
  for d in [``setRun3, ``setRunM22] do
    assertIRLacks d ["_lam_", "HTuple", "app ", "pap "] (family := true) (boxed := false)

/-! ### Values -/

-- covered shapes
#guard
  let x : STensor Float h(3) := ⊞ i => i.val.toFloat
  let y := setV3 x 9.0
  y[0] == 0.0 && y[1] == 9.0 && y[2] == 2.0 && x[1] == 1.0

#guard
  let x : STensor Float h(2, 2) := ⊞ i j => i.val.toFloat * 10.0 + j.val.toFloat
  let y := setM22 x 9.0
  y[0, 0] == 0.0 && y[0, 1] == 1.0 && y[1, 0] == 9.0 && y[1, 1] == 11.0

#guard
  let x : STensor Float h(3, 3) := ⊞ i j => i.val.toFloat * 10.0 + j.val.toFloat
  let y := setM33 x 9.0
  y[2, 1] == 9.0 && y[2, 0] == 20.0 && y[1, 1] == 11.0 && y[0, 2] == 2.0

-- run-time indices
#guard
  let x : STensor Float h(3) := ⊞ i => i.val.toFloat
  (List.range 3).all fun k =>
    let y := setRun3 x ⟨k % 3, Nat.mod_lt _ (by decide)⟩ 9.0
    (List.range 3).all fun l => y[l]! == if l == k then 9.0 else l.toFloat

-- the fallback shapes: a longer vector and a larger matrix
#guard
  let x : STensor Float h(20) := ⊞ i => i.val.toFloat
  let y := x.set (ix1 ⟨17, by decide⟩) 99.0
  y[17] == 99.0 && y[16] == 16.0 && y[18] == 18.0 && y[0] == 0.0 && x[17] == 17.0

#guard
  let x : STensor Float h(5, 5) := ⊞ i j => i.val.toFloat * 10.0 + j.val.toFloat
  let y := x.set (ix2 ⟨4, by decide⟩ ⟨2, by decide⟩) 99.0
  y[4, 2] == 99.0 && y[4, 1] == 41.0 && y[3, 2] == 32.0 && y[0, 0] == 0.0 && x[4, 2] == 42.0

end NumLean.Tests.STensorSet
