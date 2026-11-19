module

public import NumLean.SmallTensor
public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.BufferOps
public import NumLean.Storage.BufferOpsLemmas
public import NumLean.Storage.Internal.BufferOps
public import NumLean.Storage.BufferBuild
public import NumLean.Storage.BufferBuildLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Interface.Host.Internal.Buffer
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public meta import NumLean.SmallTensor
public meta import NumLean.Storage.Buffer
public meta import NumLean.Storage.BufferLemmas
public meta import NumLean.Storage.BufferOps
public meta import NumLean.Storage.BufferOpsLemmas
public meta import NumLean.Storage.Internal.BufferOps
public meta import NumLean.Storage.BufferBuild
public meta import NumLean.Storage.BufferBuildLemmas
public meta import NumLean.Storage.Internal.BufferBuild
public meta import NumLean.Storage.Internal.BufferBuildMap
public meta import NumLean.Storage.Internal.BufferBuildBlocks
public meta import NumLean.Interface.Host.Internal.Buffer

@[expose] public section

open NumLean.Tensor.Lemmas

/-!
Checks of the generated `Float` and `Float32` families (`NumLean/SmallTensor/Internal/Scalars/Float64.lean`,
`NumLean/SmallTensor/Internal/Scalars/Float32.lean`, generator `NumLean/SmallTensor/Internal/Generate.lean`): `Rep` reduces
to the structure at every covered shape and to the packed fallback elsewhere, the instances are
found, the dispatched `get`/`ofFn` compute the right values and obey their laws, and at literal
indices they fold to one field read and one constructor.
-/

namespace NumLean.Tests.SmallTensorFamily

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.SmallTensor NumLean.CodegenCheck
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
    let t := mkCIdent (`NumLean.SmallTensor.Float64 ++ Generate.structName s)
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

/-! ### The instances -/

#synth SmallTensorOps Float _
#synth SmallTensorOps Float32 _

example : SmallTensor Float h(3,3) = Float64.T3x3 := rfl
example : SmallTensor Float32 h(3,3) = Float32.T3x3 := rfl
example : SmallTensor Float h(5,5) = Packed (Buffer Float) h(5,5).numel := rfl

example : True := by
  fail_if_success
    have : SmallTensor Float h(3,3) = Float64.T3x3 := by with_reducible rfl
  trivial

/-! ### Run-time round trips

`(SmallTensor.ofFn f : SmallTensor R s)[i] = f i` at every index, through the instance, for both scalars:
at every covered shape (generated, count-checked) and at the fallback shapes `h(5,5)` and `h(17)`. -/

/-- The check at a shape of rank 1 or 2: all indices, the component function the row-major offset. -/
meta def roundTrip (R toR : Term) (s : List Nat) : CommandElabM Command := do
  let shape ← Generate.shapeTerm s
  match s with
  | [n] => `(#guard
      let f : FinHTuple $shape → $R := fun i => $toR (i.val.rowMajorIndex $shape)
      let x : SmallTensor $R $shape := SmallTensor.ofFn f
      (List.finRange $(Generate.natLit n)).all fun i => x.get (ix1 i) == f (ix1 i))
  | [m, n] => `(#guard
      let f : FinHTuple $shape → $R := fun i => $toR (i.val.rowMajorIndex $shape)
      let x : SmallTensor $R $shape := SmallTensor.ofFn f
      (List.finRange $(Generate.natLit m)).all fun i =>
        (List.finRange $(Generate.natLit n)).all fun j => x.get (ix2 i j) == f (ix2 i j))
  | _ => throwError "rank ≤ 2 only"

/-- `#guard`s the round trip at every covered shape and at `h(5,5)` and `h(17)`, for `Float` and
`Float32`; throws unless there are `2 * (32 + 2)` of them. -/
elab "round_trip_checks" : command => do
  let mut count : Nat := 0
  for s in Generate.coveredShapes ++ [[17], [5, 5]] do
    elabCommand (← roundTrip (← `(Float)) (← `(Nat.toFloat)) s)
    elabCommand (← roundTrip (← `(Float32)) (← `(Nat.toFloat32)) s)
    count := count + 2
  unless count == 68 do throwError "round trips: {count} checks"

round_trip_checks

/-! ### The laws, by `simp` -/

example (f : FinHTuple h(3,3) → Float) (i : FinHTuple h(3,3)) :
    (SmallTensor.ofFn f : SmallTensor Float h(3,3))[i] = f i := by simp
example (x : SmallTensor Float h(3,3)) : SmallTensor.ofFn (fun i => x[i]) = x := by simp
example (f : FinHTuple h(5,5) → Float) (i : FinHTuple h(5,5)) :
    (SmallTensor.ofFn f : SmallTensor Float h(5,5))[i] = f i := by simp
example (x : SmallTensor Float h(17)) : SmallTensor.ofFn (fun i => x[i]) = x := by simp
example (f : FinHTuple h(2) → Float32) (i : FinHTuple h(2)) :
    (SmallTensor.ofFn f : SmallTensor Float32 h(2))[i] = f i := by simp
example (x : SmallTensor Float32 h(4,4)) : SmallTensor.ofFn (fun i => x[i]) = x := by simp
example (x y : SmallTensor Float h(3,3)) (h : ∀ i : FinHTuple h(3,3), x[i] = y[i]) : x = y := by ext i; exact h i

/-- The generated laws themselves, at a symbolic shape. -/
example {r : Rank} {s : Shape r} (f : FinHTuple s → Float) (i : FinHTuple s) :
    Float64.get (Float64.ofFn f) i = f i := Float64.get_ofFn f i
example {r : Rank} {s : Shape r} (x : Float32.Rep s) : Float32.ofFn (Float32.get x) = x :=
  Float32.ofFn_get x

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

/-! ### Compiled code: `Float32`

The same at `h(3,3)`, whose components are `4` bytes wide: `a12` is at offset `5 * 4`. -/

abbrev Rep32 := @Float32.Rep

@[noinline] def readM33f32 (x : Rep32 h(3,3)) : Float32 :=
  Float32.get x (ix2 ⟨1, by decide⟩ ⟨2, by decide⟩)

@[noinline] def scaleM33f32 (a : Float32) (x : Rep32 h(3,3)) : Rep32 h(3,3) :=
  Float32.ofFn fun i => a * Float32.get x i

run_meta do
  let noWork := ["case", "_closed", "Nat.", "HTuple.", "box", "app ", "pap "]
  assertIRHas ``readM33f32 ["sproj[0, 20] x_1"]
  let ir ← irOf ``readM33f32
  unless (ir.splitOn "sproj").length == 2 do throwError "readM33f32: not one `sproj`:\n{ir}"
  assertIRLacks ``readM33f32 noWork (family := true) (boxed := false)
  let ir ← irOfFamily ``scaleM33f32 (boxed := false)
  unless (ir.splitOn "ctor_").length == 2 do throwError "scaleM33f32: not one `ctor_`:\n{ir}"
  assertIRLacks ``scaleM33f32 ["_lam_"] (family := true) (boxed := false)

end NumLean.Tests.SmallTensorFamily
