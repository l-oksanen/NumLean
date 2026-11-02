module

public import NumLean
public import Tests.STensorIR
public meta import NumLean
public meta import Tests.STensorIR

@[expose] public section

/-!
# The Phase 2 exit test of `ai/notes/stensor_v2_plan.md`

Through the public API only (`import NumLean`) and the IR helpers of `Tests/STensorIR.lean`.

1. `axpyMv`, written once as `A.matVecMul (x + a • y)` with only `[STensorOps R Rs]` and the scalar
   classes it uses, elaborates at a variable `m n`. It carries `@[inline]`: without it the
   specialization to `Float` keeps `m` and `n` as parameters (only the instances are specialized)
   and the dimension-generic sum is compiled instead of the straight-line code.
2. At `Float`, at dimension 2 and 3, every operation of design item 3 (`0`, `+`, `-`, `-x`, `a • x`,
   `set`, `dot`, `norm`, `outer`, `matVecMul`, `matMul`, `transpose`, `trace`, `ddot`, `det`, `inv`,
   `axpyMv`) compiles to straight-line scalar code: one constructor for a tensor result and none for
   a scalar one, the exact counts of the float operations (the table `expected`), no closure, call
   through a closure, branch, `Nat` arithmetic, multi-index or loop. The wrappers take their tensors
   borrowed (`@&`), so that the compiler does not reuse an argument (see `STensorSet.lean`).
-/

namespace NumLean.Tests.STensorLinAlgExit

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor NumLean.Tests.STensorIR

section Generic

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs]
  [Add R] [Mul R] [Zero R]

@[inline] def axpyMv {m n} (a : R) (A : STensor R h(m, n)) (x y : STensor R h(n)) :=
  A.matVecMul (x + a • y)

end Generic

abbrev V2 := STensor Float h(2)
abbrev V3 := STensor Float h(3)
abbrev M2 := STensor Float h(2, 2)
abbrev M3 := STensor Float h(3, 3)

@[noinline] def zeroV2 : V2 := 0
@[noinline] def zeroV3 : V3 := 0
@[noinline] def zeroM2 : M2 := 0
@[noinline] def zeroM3 : M3 := 0
@[noinline] def addV2 (x y : @& V2) : V2 := x + y
@[noinline] def addV3 (x y : @& V3) : V3 := x + y
@[noinline] def addM2 (x y : @& M2) : M2 := x + y
@[noinline] def addM3 (x y : @& M3) : M3 := x + y
@[noinline] def subV2 (x y : @& V2) : V2 := x - y
@[noinline] def subV3 (x y : @& V3) : V3 := x - y
@[noinline] def subM2 (x y : @& M2) : M2 := x - y
@[noinline] def subM3 (x y : @& M3) : M3 := x - y
@[noinline] def negV2 (x : @& V2) : V2 := -x
@[noinline] def negV3 (x : @& V3) : V3 := -x
@[noinline] def negM2 (x : @& M2) : M2 := -x
@[noinline] def negM3 (x : @& M3) : M3 := -x
@[noinline] def smulV2 (a : Float) (x : @& V2) : V2 := a • x
@[noinline] def smulV3 (a : Float) (x : @& V3) : V3 := a • x
@[noinline] def smulM2 (a : Float) (x : @& M2) : M2 := a • x
@[noinline] def smulM3 (a : Float) (x : @& M3) : M3 := a • x
@[noinline] def setV2 (x : @& V2) (v : Float) : V2 := x.set (ix1 ⟨1, by decide⟩) v
@[noinline] def setV3 (x : @& V3) (v : Float) : V3 := x.set (ix1 ⟨1, by decide⟩) v
@[noinline] def setM2 (x : @& M2) (v : Float) : M2 :=
  x.set (ix2 ⟨1, by decide⟩ ⟨0, by decide⟩) v
@[noinline] def setM3 (x : @& M3) (v : Float) : M3 :=
  x.set (ix2 ⟨2, by decide⟩ ⟨1, by decide⟩) v

@[noinline] def dot2 (x y : @& V2) : Float := x.dot y
@[noinline] def dot3 (x y : @& V3) : Float := x.dot y
@[noinline] def norm2 (x : @& V2) : Float := x.norm
@[noinline] def norm3 (x : @& V3) : Float := x.norm
@[noinline] def outer2 (x y : @& V2) : M2 := outer x y
@[noinline] def outer3 (x y : @& V3) : M3 := outer x y
@[noinline] def matVec2 (A : @& M2) (v : @& V2) : V2 := A.matVecMul v
@[noinline] def matVec3 (A : @& M3) (v : @& V3) : V3 := A.matVecMul v
@[noinline] def matMul2 (A B : @& M2) : M2 := A.matMul B
@[noinline] def matMul3 (A B : @& M3) : M3 := A.matMul B
@[noinline] def transpose2 (A : @& M2) : M2 := A.transpose
@[noinline] def transpose3 (A : @& M3) : M3 := A.transpose
@[noinline] def trace2 (A : @& M2) : Float := A.trace
@[noinline] def trace3 (A : @& M3) : Float := A.trace
@[noinline] def ddot2 (A B : @& M2) : Float := A.ddot B
@[noinline] def ddot3 (A B : @& M3) : Float := A.ddot B
@[noinline] def det2 (A : @& M2) : Float := A.det
@[noinline] def det3 (A : @& M3) : Float := A.det
@[noinline] def inv2 (A : @& M2) : M2 := A.inv
@[noinline] def inv3 (A : @& M3) : M3 := A.inv
@[noinline] def axpyMv2 (a : Float) (A : @& M2) (x y : @& V2) : V2 := axpyMv a A x y
@[noinline] def axpyMv3 (a : Float) (A : @& M3) (x y : @& V3) : V3 := axpyMv a A x y

/-- The number of occurrences of `needle` in the IR of the family of `decl`. -/
meta def countIn (decl : Lean.Name) (needle : String) : Lean.CoreM Nat := do
  return ((← irOfFamily decl (boxed := false)).splitOn needle).length - 1

/-- `ctor_`, `Float.mul`, `Float.add`, `Float.sub`, `Float.neg`, `Float.div`, `Float.sqrt`. -/
meta def counts (decl : Lean.Name) : Lean.CoreM (List Nat) :=
  ["ctor_", "Float.mul", "Float.add", "Float.sub", "Float.neg", "Float.div", "Float.sqrt"].mapM
    (countIn decl)

/-- The expected counts of `ctor_`, `Float.mul`, `Float.add`, `Float.sub`, `Float.neg`, `Float.div`
and `Float.sqrt` of each wrapper: one constructor for a tensor result, none for a scalar. The
operation counts at `h(n)`/`h(n, n)` are those of the closed form of the operation (`n` or `n²`
additions, `n` or `n²` multiplications for `dot`, `outer`, `a • x`, …). -/
meta def expected : List (Lean.Name × List Nat) := [
  (``zeroV2, [1, 0, 0, 0, 0, 0, 0]), (``zeroV3, [1, 0, 0, 0, 0, 0, 0]),
  (``zeroM2, [1, 0, 0, 0, 0, 0, 0]), (``zeroM3, [1, 0, 0, 0, 0, 0, 0]),
  (``addV2, [1, 0, 2, 0, 0, 0, 0]), (``addV3, [1, 0, 3, 0, 0, 0, 0]),
  (``addM2, [1, 0, 4, 0, 0, 0, 0]), (``addM3, [1, 0, 9, 0, 0, 0, 0]),
  (``subV2, [1, 0, 0, 2, 0, 0, 0]), (``subV3, [1, 0, 0, 3, 0, 0, 0]),
  (``subM2, [1, 0, 0, 4, 0, 0, 0]), (``subM3, [1, 0, 0, 9, 0, 0, 0]),
  (``negV2, [1, 0, 0, 0, 2, 0, 0]), (``negV3, [1, 0, 0, 0, 3, 0, 0]),
  (``negM2, [1, 0, 0, 0, 4, 0, 0]), (``negM3, [1, 0, 0, 0, 9, 0, 0]),
  (``smulV2, [1, 2, 0, 0, 0, 0, 0]), (``smulV3, [1, 3, 0, 0, 0, 0, 0]),
  (``smulM2, [1, 4, 0, 0, 0, 0, 0]), (``smulM3, [1, 9, 0, 0, 0, 0, 0]),
  (``setV2, [1, 0, 0, 0, 0, 0, 0]), (``setV3, [1, 0, 0, 0, 0, 0, 0]),
  (``setM2, [1, 0, 0, 0, 0, 0, 0]), (``setM3, [1, 0, 0, 0, 0, 0, 0]),
  (``dot2, [0, 2, 1, 0, 0, 0, 0]), (``dot3, [0, 3, 2, 0, 0, 0, 0]),
  (``norm2, [0, 2, 1, 0, 0, 0, 1]), (``norm3, [0, 3, 2, 0, 0, 0, 1]),
  (``outer2, [1, 4, 0, 0, 0, 0, 0]), (``outer3, [1, 9, 0, 0, 0, 0, 0]),
  (``matVec2, [1, 4, 2, 0, 0, 0, 0]), (``matVec3, [1, 9, 6, 0, 0, 0, 0]),
  (``matMul2, [1, 8, 4, 0, 0, 0, 0]), (``matMul3, [1, 27, 18, 0, 0, 0, 0]),
  (``transpose2, [1, 0, 0, 0, 0, 0, 0]), (``transpose3, [1, 0, 0, 0, 0, 0, 0]),
  (``trace2, [0, 0, 1, 0, 0, 0, 0]), (``trace3, [0, 0, 2, 0, 0, 0, 0]),
  (``ddot2, [0, 4, 3, 0, 0, 0, 0]), (``ddot3, [0, 9, 8, 0, 0, 0, 0]),
  (``det2, [0, 2, 0, 1, 0, 0, 0]), (``det3, [0, 9, 1, 4, 0, 0, 0]),
  (``inv2, [1, 6, 0, 1, 1, 1, 0]), (``inv3, [1, 30, 1, 10, 1, 1, 0]),
  (``axpyMv2, [1, 6, 4, 0, 0, 0, 0]), (``axpyMv3, [1, 12, 9, 0, 0, 0, 0])]

run_meta do
  for (d, c) in expected do
    let found ← counts d
    unless found == c do
      throwError "{d}: counts {found} (ctor_, mul, add, sub, neg, div, sqrt), expected {c}:\n\
        {← irOfFamily d (boxed := false)}"
    -- straight-line scalar code: no closure, call through a closure, branch, `Nat` arithmetic,
    -- multi-index or loop; `_closed` (a constant) only for `0` and the `1` of `inv`
    assertIRLacks d ["_lam_", "app ", "pap ", "case", "Nat.", "HTuple", "Fin.foldl"]
      (family := true) (boxed := false)
    -- `inv` has the one constant `1` of `1 / det A`, loaded from `_closed_0`
    if [``inv2, ``inv3].contains d then
      assertIRLacks d ["_closed_1"] (family := true) (boxed := false)
    else unless [``zeroV2, ``zeroV3, ``zeroM2, ``zeroM3].contains d do
      assertIRLacks d ["_closed"] (family := true) (boxed := false)

/-! ### Values -/

#guard
  let x : STensor Float h(3) := ⊞ i => i.val.toFloat + 1.0
  let y : STensor Float h(3) := ⊞ i => 2.0 * (i.val.toFloat + 1.0)
  let z := addV3 x y
  dot3 x y == 28.0 && norm3 x == Float.sqrt 14.0 && z[0] == 3.0 && z[2] == 9.0 &&
    (negV3 x)[1] == -2.0 && (smulV3 2.0 x)[2] == 6.0 && (setV3 x 9.0)[1] == 9.0 &&
    (setV3 x 9.0)[0] == 1.0 && (setV3 x 9.0)[2] == 3.0

#guard
  let A : STensor Float h(3, 3) :=
    ⊞ i j => i.val.toFloat * 3.0 + j.val.toFloat + (if i.val == j.val then 2.0 else 1.0)
  let v : STensor Float h(3) := ⊞ i => i.val.toFloat + 1.0
  let w := matVec3 A v
  w[0] == 15.0 && w[1] == 34.0 && w[2] == 53.0 && trace3 A == 18.0 &&
    (transpose3 A)[0, 2] == A[2, 0] && (outer3 v v)[1, 2] == 6.0 &&
    ddot3 A A == (matMul3 (transpose3 A) A)[0, 0] + (matMul3 (transpose3 A) A)[1, 1] +
      (matMul3 (transpose3 A) A)[2, 2]

#guard
  let A : STensor Float h(3, 3) :=
    ⊞ i j => if i.val == j.val then 2.0 else if i.val < j.val then 1.0 else 0.0
  let B := inv3 A
  let I := matMul3 A B
  det3 A == 8.0 &&
    (List.range 3).all fun i => (List.range 3).all fun j =>
      Float.abs (I[i, j]! - if i == j then 1.0 else 0.0) < 1e-12

#guard
  let A : STensor Float h(2, 2) := ⊞ i j => (i.val * 2 + j.val + 1).toFloat
  let x : STensor Float h(2) := ⊞ i => i.val.toFloat + 1.0
  let y : STensor Float h(2) := ⊞ i => 10.0 * (i.val.toFloat + 1.0)
  let r := axpyMv2 0.5 A x y
  det2 A == -2.0 && r[0] == 30.0 && r[1] == 66.0 &&
    Float.abs ((inv2 A)[0, 0] - (-2.0)) < 1e-12

end NumLean.Tests.STensorLinAlgExit
