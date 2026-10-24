module

public import NumLean.Data.STensor
public import NumLean.Data.Buffer
public import Tests.STensorIR
public meta import Tests.STensorIR
public meta import NumLean.Data.STensor
public meta import NumLean.Data.Buffer

@[expose] public section

/-!
Checks of the generated `Float` family (`NumLean/Data/STensor/Float64.lean`, generator
`NumLean/Data/STensor/Generate.lean`): `Rep` reduces to the structure at every covered shape and
to the packed fallback elsewhere, the dispatched `get`/`ofFn` compute the right values, and at
literal indices they fold to one field read and one constructor.
-/

namespace NumLean.Tests.STensorFamily

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor NumLean.Tests.STensorIR
open Lean Elab Command

/-! ### The covered shapes -/

/-- `Float64.Rep s = Float64.T…` by `with_reducible rfl` at every shape of
`Generate.coveredShapes`. -/
elab "rep_checks" : command => do
  for s in Generate.coveredShapes do
    let shape ← match s with
      | [n] => `(HTuple.leaf $(Generate.natLit n))
      | [m, n] =>
        `(HTuple.prod (HTuple.leaf $(Generate.natLit m)) (HTuple.leaf $(Generate.natLit n)))
      | _ => throwError "rank ≤ 2 only"
    let t := mkCIdent (`NumLean.STensor.Float64 ++ Generate.structName s)
    elabCommand (← `(example : Float64.Rep $shape = $t := by with_reducible rfl))

rep_checks

run_meta do
  unless Generate.coveredShapes.length == 32 do
    throwError "covered set: {Generate.coveredShapes.length} shapes"

/-! ### Uncovered shapes: the packed fallback -/

abbrev Rep := @Float64.Rep

example : Rep h(17) = Packed (Buffer Float) h(17).numel := by with_reducible rfl
example : Rep h(5,5) = Packed (Buffer Float) h(5,5).numel := by with_reducible rfl
example : Rep h(4,5) = Packed (Buffer Float) h(4,5).numel := by with_reducible rfl
example : Rep h(0) = Packed (Buffer Float) h(0).numel := by with_reducible rfl
example : Rep h() = Packed (Buffer Float) (h() : Shape .unit).numel := by with_reducible rfl
example : Rep h(2,2,2) = Packed (Buffer Float) h(2,2,2).numel := by with_reducible rfl
example (m n : Nat) : Rep h(m + 5, n) = Packed (Buffer Float) h(m + 5, n).numel := by
  with_reducible rfl

/-! ### Values -/

def sample33 : Rep h(3,3) := Float64.ofFn fun i => (i.val.rowMajorIndex h(3,3)).toFloat
def sample5x5 : Rep h(5,5) := Float64.ofFn fun i => (i.val.rowMajorIndex h(5,5)).toFloat
def sample17 : Rep h(17) := Float64.ofFn fun i => (i.val.rowMajorIndex h(17)).toFloat

#guard Float64.get sample33 (ix2 ⟨1, by decide⟩ ⟨2, by decide⟩) == 5.0
#guard sample33.a12 == 5.0
#guard Float64.get sample5x5 (ix2 ⟨3, by decide⟩ ⟨4, by decide⟩) == 19.0
#guard Float64.get sample17 (ix1 ⟨16, by decide⟩) == 16.0
#guard (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
  Float64.get sample33 (ix2 i j) == (i.val * 3 + j.val).toFloat
#guard (List.finRange 5).all fun i => (List.finRange 5).all fun j =>
  Float64.get sample5x5 (ix2 i j) == (i.val * 5 + j.val).toFloat

/-! ### Compiled code -/

@[noinline] def readV2 (x : Rep h(2)) : Float := Float64.get x (ix1 ⟨1, by decide⟩)
@[noinline] def readV3 (x : Rep h(3)) : Float := Float64.get x (ix1 ⟨2, by decide⟩)
@[noinline] def readM22 (x : Rep h(2,2)) : Float :=
  Float64.get x (ix2 ⟨1, by decide⟩ ⟨1, by decide⟩)
@[noinline] def readM33 (x : Rep h(3,3)) : Float :=
  Float64.get x (ix2 ⟨1, by decide⟩ ⟨2, by decide⟩)

@[noinline] def scaleV2 (a : Float) (x : Rep h(2)) : Rep h(2) :=
  Float64.ofFn fun i => a * Float64.get x i
@[noinline] def scaleV3 (a : Float) (x : Rep h(3)) : Rep h(3) :=
  Float64.ofFn fun i => a * Float64.get x i
@[noinline] def scaleM22 (a : Float) (x : Rep h(2,2)) : Rep h(2,2) :=
  Float64.ofFn fun i => a * Float64.get x i
@[noinline] def scaleM33 (a : Float) (x : Rep h(3,3)) : Rep h(3,3) :=
  Float64.ofFn fun i => a * Float64.get x i

run_meta do
  -- `get` at a covered shape and a literal index is one projection: `h(2)` index `1` is `x1`
  -- (offset `8`), `h(3)` index `2` is `x2` (offset `16`), `h(2,2)` index `(1, 1)` is `a11`
  -- (offset `3 * 8`), `h(3,3)` index `(1, 2)` is `a12` (offset `5 * 8`)
  let noWork := ["case", "_closed", "Nat.", "HTuple.", "box", "app ", "pap "]
  for (d, off) in [(``readV2, 8), (``readV3, 16), (``readM22, 24), (``readM33, 40)] do
    assertIRHas d ["(x_1 : @& obj) : float", s!"sproj[0, {off}] x_1"]
    let ir ← irOf d
    unless (ir.splitOn "sproj").length == 2 do throwError "{d}: not one `sproj`:\n{ir}"
    assertIRLacks d noWork (family := true) (boxed := false)
  -- `ofFn` at a covered shape: one constructor, the component function inlined (no lifted lambda)
  for d in [``scaleV2, ``scaleV3, ``scaleM22, ``scaleM33] do
    let ir ← irOfFamily d (boxed := false)
    unless (ir.splitOn "ctor_").length == 2 do throwError "{d}: not one `ctor_`:\n{ir}"
    assertIRLacks d ["_lam_"] (family := true) (boxed := false)

end NumLean.Tests.STensorFamily
