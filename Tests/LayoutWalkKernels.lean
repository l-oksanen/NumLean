module

public import NumLean
public meta import NumLean

/-! The BLAS-1 kernels on the profile-specialized traversal (`Tensor.walk1`/`walk2`,
`NumLean/Data/Tensor/LayoutWalk.lean`): `ArrayType.tensorSum`, `tensorDot`, `tensorAxpy`,
`tensorAxpySelf`, `tensorScal` and `tensorMul` at `Buffer Float` and at `Buffer Complex64` (the
generic loops, not the native `Complex64` kernels), compared exactly with the `Vector` reference
model on finite data.

Profiles: `hp()`, `hp(•)`, `hp(•,•)`, `hp(•,•,•)`, `hp((•,•),•)` and products with a unit factor
on either side. The layouts have nonzero offsets and non-contiguous strides; the source `x` is
transposed (column-major) from rank 2 on; a second source has a stride-0 (broadcast) axis; the
`tensorAxpySelf` source and destination are disjoint strided slices of one storage. -/

@[expose] public section

namespace NumLean.Tests.LayoutWalkKernels

set_option backward.do.legacy false

open NumLean Tensor

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do
    throw <| IO.userError s!"layout walk kernel test failed: {name}"

def rand (seed i : Nat) : Float :=
  let h := (seed * 2654435761 + i * 40503 + 12345) * 2246822519 % 1000003
  h.toFloat / 500001.5 - 1.0

def mkFloat (n seed : Nat) : Tensor Float (Fin n) :=
  Tensor.ofFn fun i => rand seed i.val

def mkComplex (n seed : Nat) : Tensor Complex64 (Fin n) :=
  Tensor.ofFn fun i => ⟨rand seed (2 * i.val), rand seed (2 * i.val + 1)⟩

/-! ### Layouts -/

/-- `i ↦ off + i * inc` on `h(len)` inside `h(n)`. -/
abbrev s1 (len n off inc : Nat) (h : off + len * inc ≤ n ∧ inc ≠ 0 := by decide) :
    Layout h(len) h(n) :=
  FinHTupleMap.strided1D off inc h

theorem injective_s1 {len n off inc : Nat} (h : off + len * inc ≤ n ∧ inc ≠ 0) :
    (s1 len n off inc h).Injective :=
  FinHTupleMap.injective_strided1D off inc h

/-- Even and odd positions of a stride-2 walk do not meet. -/
theorem disjoint_s1 {len n : Nat} (h₀ : 0 + len * 2 ≤ n ∧ 2 ≠ 0) (h₁ : 1 + len * 2 ≤ n ∧ 2 ≠ 0) :
    Disjoint (s1 len n 0 2 h₀).range (s1 len n 1 2 h₁).range := by
  apply FinHTupleMap.disjoint_range_of_eval_ne
  intro ⟨.leaf i, _⟩ ⟨.leaf j, _⟩ hij
  simp [s1] at hij
  omega

/-- `() ↦ off` on the rank-0 shape. -/
def at0 (n off : Nat) (h : off < n := by omega) : Layout h() h(n) :=
  FinHTupleMap.const h() h(n) h(off) (by simpa using h)

theorem injective_rank0 {n : Nat} (f : Layout h() h(n)) : f.Injective := by
  intro ⟨.unit, _⟩ ⟨.unit, _⟩ _
  rfl

theorem disjoint_at0 {n a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    Disjoint (at0 n a ha).range (at0 n b hb).range := by
  apply FinHTupleMap.disjoint_range_of_eval_ne
  intro i j hij
  simp [at0] at hij
  exact hab hij

/-! ### Checks -/

section Generic

variable {Ks K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [BEq K]

def vecEq {n : Nat} (x : Tensor K (Fin n)) (y : _root_.Vector K n) : Bool :=
  x.toVector.toArray == y.toArray

/-- The six kernels on one shape, against the `Vector` reference: `xmap` is the source, `bmap` a
source with a broadcast axis, `ymap` the (injective) destination, `src`/`dst` disjoint slices of
one storage for `tensorAxpySelf`. -/
def runCase {r : Rank} {shape : Shape r} {nx nb ny nd : Nat} (label : String)
    (mk : (n seed : Nat) → Tensor K (Fin n)) (xmap : Layout shape h(nx)) (bmap : Layout shape h(nb))
    (ymap : Layout shape h(ny)) (hy : ymap.Injective)
    (src dst : Layout shape h(nd)) (hdst : dst.Injective) (hd : Disjoint src.range dst.range) :
    IO Unit := do
  let x : Tensor K (Fin nx) := mk nx 1
  let y : Tensor K (Fin ny) := mk ny 2
  let d : Tensor K (Fin nd) := mk nd 3
  let b : Tensor K (Fin nb) := mk nb 5
  let a : K := (mk 1 4).toVector[0]
  check s!"{label} sum" <|
    ArrayType.tensorSum (Ks := Ks) x xmap == Vector.tensorSum x.toVector xmap
  check s!"{label} sum dst" <|
    ArrayType.tensorSum (Ks := Ks) y ymap == Vector.tensorSum y.toVector ymap
  check s!"{label} sum broadcast" <|
    ArrayType.tensorSum (Ks := Ks) b bmap == Vector.tensorSum b.toVector bmap
  check s!"{label} dot" <|
    ArrayType.tensorDot (Ks := Ks) x xmap y ymap
      == Vector.tensorDot x.toVector xmap y.toVector ymap
  check s!"{label} dot broadcast" <|
    ArrayType.tensorDot (Ks := Ks) b bmap y ymap
      == Vector.tensorDot b.toVector bmap y.toVector ymap
  check s!"{label} axpy" <| vecEq
    (ArrayType.tensorAxpy (Ks := Ks) a x xmap y ymap hy)
    (Vector.tensorAxpy a x.toVector xmap y.toVector ymap hy)
  check s!"{label} axpy broadcast" <| vecEq
    (ArrayType.tensorAxpy (Ks := Ks) a b bmap y ymap hy)
    (Vector.tensorAxpy a b.toVector bmap y.toVector ymap hy)
  check s!"{label} axpySelf" <| vecEq
    (ArrayType.tensorAxpySelf (Ks := Ks) a d src dst hdst hd)
    (Vector.tensorAxpySelf a d.toVector src dst hdst hd)
  check s!"{label} scal" <| vecEq
    (ArrayType.tensorScal (Ks := Ks) a y ymap hy)
    (Vector.tensorScal a y.toVector ymap hy)
  check s!"{label} mul" <| vecEq
    (ArrayType.tensorMul (Ks := Ks) x xmap y ymap hy)
    (Vector.tensorMul x.toVector xmap y.toVector ymap hy)
  check s!"{label} mul broadcast" <| vecEq
    (ArrayType.tensorMul (Ks := Ks) b bmap y ymap hy)
    (Vector.tensorMul b.toVector bmap y.toVector ymap hy)

/-- All profiles at one storage. -/
def runAll (label : String) (mk : (n seed : Nat) → Tensor K (Fin n)) : IO Unit := do
  -- `hp()`: one index
  runCase (Ks := Ks) s!"{label} hp()" mk (at0 7 3) (at0 7 5) (at0 9 4) (injective_rank0 _)
    (at0 6 1) (at0 6 4) (injective_rank0 _) (disjoint_at0 (by omega) (by omega) (by omega))
  -- `hp(•)`: offset 3 stride 3; broadcast `i ↦ 2`; destination offset 2 stride 2
  runCase (Ks := Ks) s!"{label} hp(•)" mk (s1 4 15 3 3) (FinHTupleMap.const h(4) h(15) h(2))
    (s1 4 11 2 2) (injective_s1 _) (s1 4 9 0 2) (s1 4 9 1 2) (injective_s1 _)
    (disjoint_s1 _ _)
  -- `hp(•,•)`: transposed source (strides `(1, 5)`, offset 11), row-broadcast source (strides
  -- `(0, 1)`), destination with strides `(20, 2)` and offset 12
  runCase (Ks := Ks) s!"{label} hp(•,•)" mk
    ((FinHTupleMap.colMajorMap h(5, 6)).comp ((s1 3 5 1 1).pair (s1 4 6 2 1)))
    ((FinHTupleMap.rowMajorMap h(1, 6)).comp
      ((FinHTupleMap.const h(3) h(1) h(0)).pair (s1 4 6 1 1)))
    ((FinHTupleMap.rowMajorMap h(7, 10)).comp ((s1 3 7 1 2).pair (s1 4 10 2 2)))
    (FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_rowMajorMap _)
      (FinHTupleMap.injective_of_pair (injective_s1 _) (injective_s1 _)))
    ((FinHTupleMap.rowMajorMap h(7, 5)).comp ((s1 3 7 0 2).pair (s1 4 5 1 1)))
    ((FinHTupleMap.rowMajorMap h(7, 5)).comp ((s1 3 7 1 2).pair (s1 4 5 1 1)))
    (FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_rowMajorMap _)
      (FinHTupleMap.injective_of_pair (injective_s1 _) (injective_s1 _)))
    (FinHTupleMap.disjoint_range_comp_of_injective
      (FinHTupleMap.disjoint_range_pair_left (disjoint_s1 _ _))
      (FinHTupleMap.injective_rowMajorMap _))
  -- `hp(•,•,•)`
  runCase (Ks := Ks) s!"{label} hp(•,•,•)" mk
    ((FinHTupleMap.colMajorMap h(3, 4, 5)).comp
      ((s1 2 3 1 1).pair ((s1 3 4 0 1).pair (s1 2 5 1 2))))
    ((FinHTupleMap.rowMajorMap h(3, 1, 5)).comp
      ((s1 2 3 1 1).pair ((FinHTupleMap.const h(3) h(1) h(0)).pair (s1 2 5 1 2))))
    ((FinHTupleMap.rowMajorMap h(5, 4, 3)).comp
      ((s1 2 5 1 2).pair ((s1 3 4 1 1).pair (s1 2 3 0 1))))
    (FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_rowMajorMap _)
      (FinHTupleMap.injective_of_pair (injective_s1 _)
        (FinHTupleMap.injective_of_pair (injective_s1 _) (injective_s1 _))))
    ((FinHTupleMap.rowMajorMap h(5, 3, 3)).comp
      ((s1 2 5 0 2).pair ((s1 3 3 0 1).pair (s1 2 3 1 1))))
    ((FinHTupleMap.rowMajorMap h(5, 3, 3)).comp
      ((s1 2 5 1 2).pair ((s1 3 3 0 1).pair (s1 2 3 1 1))))
    (FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_rowMajorMap _)
      (FinHTupleMap.injective_of_pair (injective_s1 _)
        (FinHTupleMap.injective_of_pair (injective_s1 _) (injective_s1 _))))
    (FinHTupleMap.disjoint_range_comp_of_injective
      (FinHTupleMap.disjoint_range_pair_left (disjoint_s1 _ _))
      (FinHTupleMap.injective_rowMajorMap _))
  -- `hp((•,•),•)`: left-nested
  runCase (Ks := Ks) s!"{label} hp((•,•),•)" mk
    ((FinHTupleMap.colMajorMap h((3, 4), 5)).comp
      (((s1 2 3 1 1).pair (s1 3 4 0 1)).pair (s1 2 5 1 2)))
    ((FinHTupleMap.rowMajorMap h((3, 4), 1)).comp
      (((s1 2 3 1 1).pair (s1 3 4 0 1)).pair (FinHTupleMap.const h(2) h(1) h(0))))
    ((FinHTupleMap.rowMajorMap h((5, 4), 3)).comp
      (((s1 2 5 1 2).pair (s1 3 4 1 1)).pair (s1 2 3 0 1)))
    (FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_rowMajorMap _)
      (FinHTupleMap.injective_of_pair
        (FinHTupleMap.injective_of_pair (injective_s1 _) (injective_s1 _)) (injective_s1 _)))
    ((FinHTupleMap.rowMajorMap h((5, 3), 3)).comp
      (((s1 2 5 0 2).pair (s1 3 3 0 1)).pair (s1 2 3 1 1)))
    ((FinHTupleMap.rowMajorMap h((5, 3), 3)).comp
      (((s1 2 5 1 2).pair (s1 3 3 0 1)).pair (s1 2 3 1 1)))
    (FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_rowMajorMap _)
      (FinHTupleMap.injective_of_pair
        (FinHTupleMap.injective_of_pair (injective_s1 _) (injective_s1 _)) (injective_s1 _)))
    (FinHTupleMap.disjoint_range_comp_of_injective
      (FinHTupleMap.disjoint_range_pair_left
        (FinHTupleMap.disjoint_range_pair_left (disjoint_s1 _ _)))
      (FinHTupleMap.injective_rowMajorMap _))
  -- `hp((),•)`: a unit factor first
  runCase (Ks := Ks) s!"{label} hp((),•)" mk
    ((FinHTupleMap.rowMajorMap (h().prod h(15))).comp
      ((FinHTupleMap.id h()).pair (s1 4 15 3 3)))
    ((FinHTupleMap.rowMajorMap (h().prod h(15))).comp
      ((FinHTupleMap.id h()).pair (FinHTupleMap.const h(4) h(15) h(2))))
    ((FinHTupleMap.rowMajorMap (h().prod h(11))).comp ((FinHTupleMap.id h()).pair (s1 4 11 2 2)))
    (FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_rowMajorMap _)
      (FinHTupleMap.injective_of_pair (FinHTupleMap.injective_id _) (injective_s1 _)))
    ((FinHTupleMap.rowMajorMap (h().prod h(9))).comp ((FinHTupleMap.id h()).pair (s1 4 9 0 2)))
    ((FinHTupleMap.rowMajorMap (h().prod h(9))).comp ((FinHTupleMap.id h()).pair (s1 4 9 1 2)))
    (FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_rowMajorMap _)
      (FinHTupleMap.injective_of_pair (FinHTupleMap.injective_id _) (injective_s1 _)))
    (FinHTupleMap.disjoint_range_comp_of_injective
      (FinHTupleMap.disjoint_range_pair_right (disjoint_s1 _ _))
      (FinHTupleMap.injective_rowMajorMap _))
  -- `hp(•,())`: a unit factor last (the last leaf is not the last group)
  runCase (Ks := Ks) s!"{label} hp(•,())" mk
    ((FinHTupleMap.rowMajorMap (h(15).prod h())).comp
      ((s1 4 15 3 3).pair (FinHTupleMap.id h())))
    ((FinHTupleMap.rowMajorMap (h(15).prod h())).comp
      ((FinHTupleMap.const h(4) h(15) h(2)).pair (FinHTupleMap.id h())))
    ((FinHTupleMap.rowMajorMap (h(11).prod h())).comp ((s1 4 11 2 2).pair (FinHTupleMap.id h())))
    (FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_rowMajorMap _)
      (FinHTupleMap.injective_of_pair (injective_s1 _) (FinHTupleMap.injective_id _)))
    ((FinHTupleMap.rowMajorMap (h(9).prod h())).comp ((s1 4 9 0 2).pair (FinHTupleMap.id h())))
    ((FinHTupleMap.rowMajorMap (h(9).prod h())).comp ((s1 4 9 1 2).pair (FinHTupleMap.id h())))
    (FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_rowMajorMap _)
      (FinHTupleMap.injective_of_pair (injective_s1 _) (FinHTupleMap.injective_id _)))
    (FinHTupleMap.disjoint_range_comp_of_injective
      (FinHTupleMap.disjoint_range_pair_left (disjoint_s1 _ _))
      (FinHTupleMap.injective_rowMajorMap _))

end Generic

def run : IO Unit := do
  runAll (Ks := Buffer Float) "Float64" mkFloat
  runAll (Ks := Buffer Complex64) "Complex64" mkComplex

end NumLean.Tests.LayoutWalkKernels
