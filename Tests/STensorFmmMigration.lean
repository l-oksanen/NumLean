module

public import NumLean
public import Mathlib.Analysis.InnerProductSpace.PiL2
public meta import NumLean

@[expose] public section

/-!
# The NumLean side of the SciLeanFMM A6 migration

`SciLeanFMM`'s local vector types (`SciLeanFMM/Impl/VecOf.lean`, `Impl/Real.lean`, row A6 of
`NUMLEAN_GAPS.md`) and their images in the `STensor` API, row by row; the table is the section
`## For SciLeanFMM A6` of `ai/notes/stensor_v2_plan.md`. Every NumLean-side form of that table is
elaborated here, so that a change of the API that breaks the migration shows up in this file.
SciLeanFMM itself is not imported or edited.

1. `class VecOf R dim V`: `{Rs} [STensorOps R Rs]` with `STensor R h(dim)`.
2. `Float3`, `Float32x3`, `EuclideanSpace ℝ (Fin 3)`: `STensor Float h(3)`, `STensor Float32 h(3)`,
   `STensor ℝ h(3)`.
3. `comp`, `ofComps`: `p[i]`, `⊞ i => …`, `STensor.ofFn1`.
4. `+`, `-`, `smul`, `dot`, `normSq`, `norm`, `0`.
5. The hand-written `HasFlatRepr Float3 Ks 3`: the library instances.
6. `VecOf.ofCoords`/`toCoords`: `STensor.ofTensors`/`toTensors`, sharing `.data`.
7. `nearGo`-style scalar-state kernels: a plain loop with an `STensor` accumulator.
8. The gap: no `Inhabited (STensor R s)`.
-/

namespace NumLean.Tests.STensorFmmMigration

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor

/-! ### 1. `VecOf R dim V` is `[STensorOps R Rs]` and `STensor R h(dim)` -/

section Generic

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {dim : Nat}

/-- `VecOf.comp`. -/
def comp (p : STensor R h(dim)) (i : Fin dim) : R := p[i]

/-- `VecOf.ofComps`, both spellings. -/
def ofComps (f : Fin dim → R) : STensor R h(dim) := ⊞ i => f i

def ofComps' (f : Fin dim → R) : STensor R h(dim) := STensor.ofFn1 f

example (f : Fin dim → R) : ofComps f = ofComps' f := rfl

/-- The distance of two points, generic in the scalar and the dimension; only the norm needs
`ROps R`. -/
def dist [ROps R] (a b : STensor R h(dim)) : R := STensor.norm (a - b)

/-- `VecOf.normSq` and `VecOf.dot`: `STensor.dot` needs only `Add`, `Mul`, `Zero`. -/
def normSq [Add R] [Mul R] [Zero R] (v : STensor R h(dim)) : R := STensor.dot v v

/-- A child-center-like expression: `c + ⊞ k => ±h`. -/
def childCenter [Add R] [Neg R] (c : STensor R h(dim)) (h : R) (right : Fin dim → Bool) :
    STensor R h(dim) :=
  c + ⊞ k => if right k then h else -h

/-- The dot product of the generic scalar, with the sum binder annotated. -/
def dotBy [Add R] [Mul R] [Zero R] (a b : STensor R h(dim)) : R :=
  STensor.unrolledSum fun (i : Fin dim) => a[i] * b[i]

example [Add R] [Mul R] [Zero R] (a b : STensor R h(dim)) : STensor.dot a b = dotBy a b := rfl

/-- `Zero` and `smul`. -/
example [Zero R] : STensor R h(dim) := 0
example [Mul R] (s : R) (a : STensor R h(dim)) : STensor R h(dim) := s • a

end Generic

/-! ### 2. `Float3`, `Float32x3` and `EuclideanSpace ℝ (Fin 3)` -/

/-- `Float3` is `STensor Float h(3)`, which is the generated structure `T3`. -/
example : STensor Float h(3) = NumLean.STensor.Float64.T3 := rfl
example : STensor Float32 h(3) = NumLean.STensor.Float32.T3 := rfl
example : STensor ℝ h(3) = (FinHTuple h(3) → ℝ) := rfl

/-- `p.x`, `p.y`, `p.z` become `p[0]`, `p[1]`, `p[2]` (numerals, which fold to field reads). -/
def sumXYZ (p : STensor Float h(3)) : Float := p[0] + p[1] + p[2]

def sumXYZ32 (p : STensor Float32 h(3)) : Float32 := p[0] + p[1] + p[2]

noncomputable def sumXYZR (p : STensor ℝ h(3)) : ℝ := p[0] + p[1] + p[2]

-- the same generic code at the three scalars
example (a b : STensor Float h(3)) : Float := dist a b
example (a b : STensor Float32 h(3)) : Float32 := dist a b
noncomputable example (a b : STensor ℝ h(3)) : ℝ := dist a b

-- `ℝ`: the Euclidean view, the norm and the inner product by `toEuclidean`; `‖x‖` of the function
-- model itself would be the sup norm, so norms are stated through `toEuclidean`
example (x : STensor ℝ h(3)) : STensor.norm x = ‖x.toEuclidean‖ := norm_real x
example (x : STensor ℝ h(3)) : RNorm.rnorm x = ‖x.toEuclidean‖ := rnorm_real x
example (x y : STensor ℝ h(3)) : inner ℝ x y = inner ℝ x.toEuclidean y.toEuclidean :=
  inner_real x y
example (x y : STensor ℝ h(3)) : STensor.dot x y = inner ℝ x.toEuclidean y.toEuclidean := by
  rw [← STensor.inner_eq_dot, inner_real]
example (a b : STensor ℝ h(3)) : dist a b = ‖(a - b).toEuclidean‖ := norm_real (a - b)

/-! ### 3. `comp` and `ofComps`: indices and `⊞` -/

example (p : STensor Float h(3)) (i : Fin 3) : Float := p[i]
example (p : STensor Float32 h(3)) (i : Fin 3) : Float32 := p[i]
noncomputable example (p : STensor ℝ h(3)) (i : Fin 3) : ℝ := p[i]
example (p : STensor Float h(3)) (i : Nat) (h : i < 3) : Float := p[i]
example (p : STensor Float h(3)) (i : Fin 3) : p[i] = p.get (ix1 i) := rfl

def ofCompsF (f : Fin 3 → Float) : STensor Float h(3) := STensor.ofFn1 f

def ofCompsF' (a b : Float) : STensor Float h(3) := ⊞ i => a + b * i.val.toFloat

/-! ### 4. The operations, at the values -/

/-- The point `(1, 2, 3)`. -/
def p123 : STensor Float h(3) := ⊞ i => (i.val + 1).toFloat

/-- The point `(4, 5, 6)`. -/
def p456 : STensor Float h(3) := ⊞ i => (i.val + 4).toFloat

#guard p123[0] == 1 && p123[1] == 2 && p123[2] == 3
#guard (ofCompsF fun i => i.val.toFloat)[2] == 2
#guard (ofCompsF' 1 2)[0] == 1 && (ofCompsF' 1 2)[2] == 5
-- `+`, `-`, `smul`, `0`
#guard (p123 + p456)[0] == 5 && (p123 + p456)[2] == 9
#guard (p456 - p123)[1] == 3
#guard ((2 : Float) • p123)[2] == 6
#guard (0 : STensor Float h(3))[1] == 0
-- `dot`, `normSq`, `norm`: `1 * 4 + 2 * 5 + 3 * 6`, `1 + 4 + 9`, `√(9 + 9 + 9)`
#guard STensor.dot p123 p456 == 32
#guard normSq p123 == 14
#guard STensor.norm p123 == Float.sqrt 14
#guard dist p123 p456 == Float.sqrt 27
-- the summation order is that of FMM's `a.x * b.x + a.y * b.y + a.z * b.z`
#guard (STensor.dot p123 p456).toBits == (p123[0] * p456[0] + p123[1] * p456[1] + p123[2] * p456[2]).toBits
#guard (childCenter p123 (0.5 : Float) fun k => k.val == 1)[0] == 0.5 &&
  (childCenter p123 (0.5 : Float) fun k => k.val == 1)[1] == 2.5

/-! ### 5. The flat representation: found, not written by hand -/

example : HasDefaultFlatRepr (STensor Float h(3)) (Buffer Float) := inferInstance
example {Ks : Type} [ArrayType Ks Float] : HasFlatRepr (STensor Float h(3)) Ks 3 := inferInstance
example : HasDefaultFlatRepr (STensor Float32 h(3)) (Buffer Float32) := inferInstance
example {Ks : Type} [ArrayType Ks Float32] : HasFlatRepr (STensor Float32 h(3)) Ks 3 :=
  inferInstance
-- `ℝ`: the default storage of `ℝ` is `Array ℝ`
noncomputable example : HasDefaultFlatRepr (STensor ℝ h(3)) (Array ℝ) := inferInstance
noncomputable example {Ks : Type} [ArrayType Ks ℝ] : HasFlatRepr (STensor ℝ h(3)) Ks 3 := inferInstance

/-! ### 6. `ofCoords`/`toCoords`: `ofTensors`/`toTensors`, the same `.data` -/

section Coords

/-- `VecOf.ofCoords`. -/
def ofCoords {n : Nat} (x : (Float^[3])^[n]) : Tensor (STensor Float h(3)) (Fin n) :=
  STensor.ofTensors x

/-- `VecOf.toCoords`; the target type is annotated, since `J` of `toTensors` is implicit. -/
def toCoords {n : Nat} (v : Tensor (STensor Float h(3)) (Fin n)) : (Float^[3])^[n] :=
  STensor.toTensors v

example {n : Nat} (x : (Float^[3])^[n]) : (ofCoords x).data = x.data := rfl
example {n : Nat} (v : Tensor (STensor Float h(3)) (Fin n)) : (toCoords v).data = v.data := rfl
example {n : Nat} (x : (Float^[3])^[n]) : toCoords (ofCoords x) = x := rfl
example {n : Nat} (v : Tensor (STensor Float h(3)) (Fin n)) : ofCoords (toCoords v) = v := rfl

example {n : Nat} (x : (Float32^[3])^[n]) :
    (STensor.ofTensors x : Tensor (STensor Float32 h(3)) (Fin n)).data = x.data := rfl
example {n : Nat} (v : Tensor (STensor Float32 h(3)) (Fin n)) :
    (STensor.toTensors v : (Float32^[3])^[n]).data = v.data := rfl

example {n : Nat} (x : (ℝ^[3])^[n]) :
    (STensor.ofTensors x : Tensor (STensor ℝ h(3)) (Fin n)).data = x.data := rfl
example {n : Nat} (v : Tensor (STensor ℝ h(3)) (Fin n)) :
    (STensor.toTensors v : (ℝ^[3])^[n]).data = v.data := rfl

-- the elements agree, for every scalar (`getElem_ofTensors`)
example (x : (Float^[3])^[4]) (i : Fin 4) : (ofCoords x)[i] = STensor.ofTensor x[i] :=
  getElem_ofTensors x i

unsafe def checkSame {α : Type} (msg : String) (expected : Bool) (a b : α) : IO Unit :=
  unless (ptrAddrUnsafe a == ptrAddrUnsafe b) == expected do throw (IO.userError msg)

/-- Three points, as `(Float^[3])^[3]`. -/
def pts : (Float^[3])^[3] := ⊞ i => ⊞ k => (3 * i.val + k.val).toFloat

-- the conversion does not copy the buffer, and a rebuilt tensor does
#eval checkSame "ofCoords copies" true pts.data (ofCoords pts).data
#eval checkSame "toCoords copies" true pts.data (toCoords (ofCoords pts)).data
#eval checkSame "a rebuilt tensor shares the buffer" false pts.data
  (Tensor.ofFn fun (i : Fin 3) => pts[i] : (Float^[3])^[3]).data
-- the elements are the coordinates of the points
#guard (ofCoords pts)[(2 : Fin 3)][1] == 7 && (ofCoords pts)[(1 : Fin 3)][0] == 3

end Coords

/-! ### 7. A scalar-state kernel is a plain loop with an `STensor` accumulator -/

section Kernels

/-- `nearGo`: the potential and the gradient at `z` of the sources `[k, e)`; the state is the scalar
`pot` and the accumulator `g`, which starts at `0`. `Benchmarks/STensor/P2P.lean`, version 4, is the
full kernel, measured at 0.90–0.92 times the time of the hand-written scalar version. -/
partial def nearGo {n : Nat} (P : Tensor (STensor Float h(3)) (Fin n)) (q : Float^[n])
    (z : STensor Float h(3)) (k e : Nat) (pot : Float) (g : STensor Float h(3)) :
    Float × STensor Float h(3) :=
  if h : k < e ∧ k < n then
    let d := z - P[(⟨k, h.2⟩ : Fin n)]
    let r2 := d.dot d
    if !(r2 == 0) then
      let r := Float.sqrt r2
      let tt := q[(⟨k, h.2⟩ : Fin n)] * (1 / r)
      let t3 := tt / r2
      nearGo P q z (k + 1) e (pot + tt) (g - t3 • d)
    else nearGo P q z (k + 1) e pot g
  else (pot, g)

/-- The same with `Fin.foldl`: the accumulator is an `STensor`. -/
def centroid {n : Nat} (P : Tensor (STensor Float h(3)) (Fin n)) : STensor Float h(3) :=
  (1 / n.toFloat) • Fin.foldl n (fun acc k => acc + P[k]) 0

def P3 : Tensor (STensor Float h(3)) (Fin 3) := ofCoords pts

#guard (centroid P3)[0] == 3 && (centroid P3)[1] == 4 && (centroid P3)[2] == 5
-- `P3[0] = (0, 1, 2)`, `d = (1, 2, 3) - (0, 1, 2) = (1, 1, 1)`: `r2 = 3`, `tt = 1 / √3`,
-- `t3 = tt / 3`, `g = -t3 • d`
#guard
  let q : Float^[3] := ⊞ _ => 1
  let z : STensor Float h(3) := p123
  let (pot, g) := nearGo P3 q z 0 1 0 0
  pot == 1 * (1 / Float.sqrt 3) && g[0] == 0 - (1 * (1 / Float.sqrt 3) / 3) * 1

end Kernels

/-! ### 8. The gap: `Inhabited (STensor Float h(3))` is not found -/

-- NumLean has no `Inhabited (STensor R s)`. If this fails, someone added the instance: update the
-- section `## For SciLeanFMM A6` of the plan note, FMM no longer needs its local one.
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let ty ← Term.elabType (← `(Inhabited (STensor Float h(3))))
  let found ← synthInstance? ty
  unless found.isNone do throwError "Inhabited (STensor Float h(3)) is now found: {found}"
  -- also at `ℝ`: `STensor` is not reducible, so Mathlib's `Pi` instance does not apply
  let tyR ← Term.elabType (← `(Inhabited (STensor ℝ h(3))))
  let foundR ← synthInstance? tyR
  unless foundR.isNone do throwError "Inhabited (STensor ℝ h(3)) is now found: {foundR}"

-- the local instance that FMM declares until then
local instance : Inhabited (STensor Float h(3)) := ⟨0⟩

example : (default : STensor Float h(3))[0] = 0 := rfl

end NumLean.Tests.STensorFmmMigration
