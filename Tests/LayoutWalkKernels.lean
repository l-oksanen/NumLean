module

public import NumLean
public meta import NumLean

/-! The BLAS-1 kernels on the profile-specialized traversal (`Tensor.walk1`/`walk2`,
`NumLean/Data/Tensor/LayoutWalk.lean`): `ArrayType.tensorSum`, `tensorDot`, `tensorAxpy`,
`tensorAxpySelf`, `tensorScal` and `tensorMul`, and the data-moving kernels `copySlice`,
`copySliceSelf`, `swapSliceSelf` and `tensorScatterAdd` (a broadcast destination: repeated
destinations accumulate in order), together with `layoutCount` and `layoutContiguous` against a
`List Nat` reference, and the gather of `View.extract` (`ArrayType.layoutGatherImpl`) against the
elements at a `List` of reference offsets, at `Buffer Float` and at `Buffer Complex64` (the
generic loops, not the native `Complex64` kernels), compared exactly with the `Vector` reference
model on finite data.

Profiles: `hp()`, `hp(•)`, `hp(•,•)`, `hp(•,•,•)`, `hp((•,•),•)` and products with a unit factor
on either side. The layouts have nonzero offsets and non-contiguous strides; the source `x` is
transposed (column-major) from rank 2 on; a second source has a stride-0 (broadcast) axis; the
`tensorAxpySelf` source and destination are disjoint strided slices of one storage.

The matrix kernels `tensorGemv`, `tensorGer` and `tensorGemm` (nested walks) at both storages:
row, column and `k` groups of rank 0, 1 and 2, embedded with nonzero offsets and strides ≠ 1,
with row-major and column-major (transposed) matrices. -/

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

/-- Reference for `Tensor.layoutContiguous`: walking the axes from the last one, every axis of
extent `≠ 1` has the product of the later extents as its stride. -/
def refContiguous (shape strides : List Nat) : Bool :=
  ((shape.zip strides).foldr
    (fun (ns : Nat × Nat) (acc : Bool × Nat) =>
      (acc.1 && (ns.1 == 1 || ns.2 == acc.2), acc.2 * ns.1)) (true, 1)).1

/-- `layoutCount` and `layoutContiguous` of `map` against the references on lists. -/
def checkWalkTests {r : Rank} {shape : Shape r} {n : Nat} (label : String)
    (map : Layout shape h(n)) : IO Unit := do
  check s!"{label} layoutCount" <|
    (layoutCount r shape).toNat == shape.toList.foldl (· * ·) 1
  check s!"{label} layoutContiguous" <|
    layoutContiguous r shape map.stride
      == refContiguous shape.toList (map.stride.toList.map (·.toScalar))

/-- `ArrayType.layoutGatherImpl` into the number of elements of the shape. -/
unsafe def gatherImpl {r : Rank} {shape : Shape r} {n : Nat} (src : Tensor K (Fin n))
    (map : Layout shape h(n)) : Tensor K (Fin shape.numel) :=
  ArrayType.layoutGatherImpl src map

/-- The run-time gather of `View.extract`, `ArrayType.layoutGatherImpl`, as a safe function
(through `implemented_by`): the logical body reads `src` through `map` at the multi-index of each
flat position, as `View.extract` does. -/
@[implemented_by gatherImpl]
def gather {r : Rank} {shape : Shape r} {n : Nat} (src : Tensor K (Fin n))
    (map : Layout shape h(n)) : Tensor K (Fin shape.numel) :=
  Tensor.ofFn fun k =>
    let idx : FinHTuple shape := fromFin (I := FinHTuple shape) k
    src.get ⟨(map idx.val : HTuple Nat .leaf).toScalar, map.eval_toScalar_lt_fin idx⟩

/-- Reference for the gather: the flat offsets of a layout with offset `off` and the axes
`(extent, stride)` in row-major order (leaves left to right, outer axes first). -/
def refOffsets (off : Nat) : List (Nat × Nat) → List Nat
  | [] => [off]
  | (e, s) :: axes => (List.range e).flatMap fun i => refOffsets (off + i * s) axes

/-- `gather x map` (the run-time `layoutGatherImpl`) against `refOffsets` read off `x`. -/
def checkGather {r : Rank} {shape : Shape r} {n : Nat} (label : String) (x : Tensor K (Fin n))
    (map : Layout shape h(n)) : IO Unit := do
  let offsets := refOffsets map.offset.toScalar
    (shape.toList.zip (map.stride.toList.map (·.toScalar)))
  check s!"{label} gather" <|
    (gather x map).toVector.toList.map some == offsets.map fun o => x.toVector.toArray[o]?

/-- The six kernels on one shape, against the `Vector` reference: `xmap` is the source, `bmap` a
source with a broadcast axis, `ymap` the (injective) destination, `src`/`dst` disjoint slices of
one storage for `tensorAxpySelf`. -/
def runCase {r : Rank} {shape : Shape r} {nx nb ny nd : Nat} (label : String)
    (mk : (n seed : Nat) → Tensor K (Fin n)) (xmap : Layout shape h(nx)) (bmap : Layout shape h(nb))
    (ymap : Layout shape h(ny)) (hy : ymap.Injective)
    (src dst : Layout shape h(nd)) (hsrc : src.Injective) (hdst : dst.Injective)
    (hd : Disjoint src.range dst.range) :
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
  check s!"{label} copySlice" <| vecEq
    (ArrayType.copySlice (Ks := Ks) x xmap y ymap hy)
    (Vector.copySlice x.toVector xmap y.toVector ymap hy)
  check s!"{label} copySlice broadcast" <| vecEq
    (ArrayType.copySlice (Ks := Ks) b bmap y ymap hy)
    (Vector.copySlice b.toVector bmap y.toVector ymap hy)
  check s!"{label} copySliceSelf" <| vecEq
    (ArrayType.copySliceSelf (Ks := Ks) d src dst hdst hd)
    (Vector.copySliceSelf d.toVector src dst hdst hd)
  check s!"{label} swapSliceSelf" <| vecEq
    (ArrayType.swapSliceSelf (Ks := Ks) d src dst hsrc hdst hd)
    (Vector.swapSliceSelf d.toVector src dst hsrc hdst hd)
  check s!"{label} scatterAdd" <| vecEq
    (ArrayType.tensorScatterAdd (Ks := Ks) x xmap y ymap)
    (Vector.tensorScatterAdd x.toVector xmap y.toVector ymap)
  check s!"{label} scatterAdd broadcast dst" <| vecEq
    (ArrayType.tensorScatterAdd (Ks := Ks) x xmap b bmap)
    (Vector.tensorScatterAdd x.toVector xmap b.toVector bmap)
  checkGather s!"{label} x" x xmap
  checkGather s!"{label} b broadcast" b bmap
  checkGather s!"{label} y" y ymap
  checkGather s!"{label} src" d src
  checkGather s!"{label} dst" d dst
  checkWalkTests s!"{label} x" xmap
  checkWalkTests s!"{label} b" bmap
  checkWalkTests s!"{label} y" ymap
  checkWalkTests s!"{label} src" src
  checkWalkTests s!"{label} dst" dst

/-- All profiles at one storage. -/
def runAll (label : String) (mk : (n seed : Nat) → Tensor K (Fin n)) : IO Unit := do
  -- `hp()`: one index
  runCase (Ks := Ks) s!"{label} hp()" mk (at0 7 3) (at0 7 5) (at0 9 4) (injective_rank0 _)
    (at0 6 1) (at0 6 4) (injective_rank0 _) (injective_rank0 _)
    (disjoint_at0 (by omega) (by omega) (by omega))
  -- `hp(•)`: offset 3 stride 3; broadcast `i ↦ 2`; destination offset 2 stride 2
  runCase (Ks := Ks) s!"{label} hp(•)" mk (s1 4 15 3 3) (FinHTupleMap.const h(4) h(15) h(2))
    (s1 4 11 2 2) (injective_s1 _) (s1 4 9 0 2) (s1 4 9 1 2) (injective_s1 _) (injective_s1 _)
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
    (FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_rowMajorMap _)
      (FinHTupleMap.injective_of_pair (injective_s1 _) (FinHTupleMap.injective_id _)))
    (FinHTupleMap.disjoint_range_comp_of_injective
      (FinHTupleMap.disjoint_range_pair_left (disjoint_s1 _ _))
      (FinHTupleMap.injective_rowMajorMap _))

/-! ### Contiguous layouts (`copySlice` is one `copyRange`) -/

/-- A row-major block of `shape` at offset `off` of `M` elements. -/
def blockMap {p : Rank} (shape : Shape p) (off M : Nat) (h : off + shape.numel ≤ M) :
    Layout shape h(M) :=
  (FinHTupleMap.contiguous1D off h).comp (FinHTupleMap.rowMajorMap shape)

theorem injective_blockMap {p : Rank} (shape : Shape p) (off M : Nat) (h : off + shape.numel ≤ M) :
    (blockMap shape off M h).Injective :=
  FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_contiguous1D off h)
    (FinHTupleMap.injective_rowMajorMap shape)

/-- `copySlice` between a contiguous source and a contiguous destination (and the transposed
source, which is not contiguous), against `Vector.copySlice`; `layoutContiguous` must say yes
for the blocks. -/
def runContiguous {p : Rank} (label : String) (mk : (n seed : Nat) → Tensor K (Fin n))
    (shape : Shape p) (offS offD : Nat) (M : Nat) (hs : offS + shape.numel ≤ M)
    (hd : offD + shape.numel ≤ M) : IO Unit := do
  let x : Tensor K (Fin M) := mk M 1
  let y : Tensor K (Fin M) := mk M 2
  let smap := blockMap shape offS M hs
  let dmap := blockMap shape offD M hd
  let tmap := (FinHTupleMap.contiguous1D offS hs).comp (FinHTupleMap.colMajorMap shape)
  check s!"{label} blocks are contiguous" <|
    layoutContiguous p shape smap.stride && layoutContiguous p shape dmap.stride
  check s!"{label} copySlice contiguous" <| vecEq
    (ArrayType.copySlice (Ks := Ks) x smap y dmap (injective_blockMap shape offD M hd))
    (Vector.copySlice x.toVector smap y.toVector dmap (injective_blockMap shape offD M hd))
  check s!"{label} copySlice transposed source" <| vecEq
    (ArrayType.copySlice (Ks := Ks) x tmap y dmap (injective_blockMap shape offD M hd))
    (Vector.copySlice x.toVector tmap y.toVector dmap (injective_blockMap shape offD M hd))
  checkGather s!"{label} contiguous" x smap
  checkGather s!"{label} transposed" x tmap
  checkWalkTests s!"{label} src" smap
  checkWalkTests s!"{label} transposed" tmap

def runContiguousAll (label : String) (mk : (n seed : Nat) → Tensor K (Fin n)) : IO Unit := do
  runContiguous (Ks := Ks) s!"{label} hp(•)" mk h(7) 3 11 20 (by decide) (by decide)
  runContiguous (Ks := Ks) s!"{label} hp(•,•)" mk h(3, 4) 5 2 30 (by decide) (by decide)
  runContiguous (Ks := Ks) s!"{label} hp(•,•,•)" mk h(2, 3, 4) 1 24 50 (by decide) (by decide)
  runContiguous (Ks := Ks) s!"{label} hp((•,•),•)" mk h((2, 3), 4) 0 6 40 (by decide) (by decide)
  runContiguous (Ks := Ks) s!"{label} hp(•,1,•)" mk h(3, 1, 4) 2 9 30 (by decide) (by decide)
  runContiguous (Ks := Ks) s!"{label} hp((),•)" mk (h().prod h(5)) 1 6 12 (by decide) (by decide)
  runContiguous (Ks := Ks) s!"{label} hp(•,())" mk (h(5).prod h()) 1 6 12 (by decide) (by decide)
  runContiguous (Ks := Ks) s!"{label} hp()" mk h() 3 5 8 (by decide) (by decide)

/-! ### Gathers of the shape of `View.extract`

At a scalar element, `View.extract` gathers the shape `jshape.prod h(1)`: the last leaf has extent
`1`, and `layoutGatherImpl` walks `jshape` alone. These cases have such a last leaf (strided,
transposed, with a broadcast axis, after a unit factor), the same shape nested to the right (where
the last leaf is not dropped), and empty shapes. -/

def runGatherAll (label : String) (mk : (n seed : Nat) → Tensor K (Fin n)) : IO Unit := do
  -- `hp(•,1)`: rows 3, 5, 7, 9 of a `12 × 5` grid at column 2
  checkGather s!"{label} hp(•,1)" (mk _ 7)
    ((FinHTupleMap.rowMajorMap h(12, 5)).comp ((s1 4 12 3 2).pair (s1 1 5 2 1)))
  -- `hp((•,•),1)`, column-major (transposed) source
  checkGather s!"{label} hp((•,•),1) transposed" (mk _ 8)
    ((FinHTupleMap.colMajorMap h((4, 5), 3)).comp
      (((s1 3 4 1 1).pair (s1 2 5 1 2)).pair (s1 1 3 2 1)))
  -- `hp((•,•),1)` with a stride-0 (broadcast) axis
  checkGather s!"{label} hp((•,•),1) broadcast" (mk _ 9)
    ((FinHTupleMap.rowMajorMap h((3, 1), 20)).comp
      (((s1 2 3 1 1).pair (FinHTupleMap.const h(4) h(1) h(0))).pair (s1 1 20 7 1)))
  -- `hp(•,(•,1))`: nested to the right, the last leaf of extent 1 is walked
  checkGather s!"{label} hp(•,(•,1)) broadcast" (mk _ 10)
    ((FinHTupleMap.rowMajorMap h(3, 1, 20)).comp
      ((s1 2 3 1 1).pair ((FinHTupleMap.const h(4) h(1) h(0)).pair (s1 1 20 7 1))))
  -- `hp((),1)` and `hp(1)`: one element
  checkGather s!"{label} hp((),1)" (mk _ 11)
    ((FinHTupleMap.rowMajorMap (h().prod h(60))).comp ((FinHTupleMap.id h()).pair (s1 1 60 17 1)))
  checkGather s!"{label} hp(1)" (mk _ 12) (s1 1 60 9 1)
  -- empty shapes
  checkGather s!"{label} hp(0,1)" (mk _ 13)
    ((FinHTupleMap.rowMajorMap h(12, 5)).comp ((s1 0 12 3 2).pair (s1 1 5 2 1)))
  checkGather s!"{label} hp(3,0)" (mk _ 14)
    ((FinHTupleMap.rowMajorMap h(12, 5)).comp ((s1 3 12 3 2).pair (s1 0 5 2 1)))

/-! ### `layoutContiguous` on raw shapes and strides

Extents of `1` with any stride, strides that are and are not the row-major ones, empty extents,
nested products and unit factors; the expected answer is given and compared with the list
reference too. -/

def checkRaw {p : Rank} (name : String) (shape : Shape p) (strides : HTuple (HTuple Nat .leaf) p)
    (expected : Bool) : IO Unit := do
  check s!"layoutContiguous {name}" <| layoutContiguous p shape strides == expected
  check s!"layoutContiguous {name} reference" <|
    refContiguous shape.toList (strides.toList.map (·.toScalar)) == expected
  check s!"layoutCount {name}" <| (layoutCount p shape).toNat == shape.toList.foldl (· * ·) 1

def runRaw : IO Unit := do
  checkRaw "()" h() h() true
  checkRaw "(5) stride 1" h(5) h(h(1)) true
  checkRaw "(5) stride 2" h(5) h(h(2)) false
  checkRaw "(1) stride 7" h(1) h(h(7)) true
  checkRaw "(3,4) row-major" h(3, 4) h(h(4), h(1)) true
  checkRaw "(3,4) column-major" h(3, 4) h(h(1), h(3)) false
  checkRaw "(3,4) wide rows" h(3, 4) h(h(5), h(1)) false
  checkRaw "(3,1,4) stride of the 1 is arbitrary" h(3, 1, 4) h(h(4), h(99), h(1)) true
  checkRaw "(3,1,4) stride of the 1 is the row-major one" h(3, 1, 4) h(h(4), h(4), h(1)) true
  checkRaw "(1,4) outer stride arbitrary" h(1, 4) h(h(0), h(1)) true
  checkRaw "(4,1) inner stride arbitrary" h(4, 1) h(h(1), h(13)) true
  checkRaw "(4,1) outer wrong" h(4, 1) h(h(2), h(1)) false
  checkRaw "(1,1) any strides" h(1, 1) h(h(5), h(9)) true
  checkRaw "(2,3,4) row-major" h(2, 3, 4) h(h(12), h(4), h(1)) true
  checkRaw "(2,3,4) middle wrong" h(2, 3, 4) h(h(12), h(3), h(1)) false
  checkRaw "(2,3,4) outer wrong" h(2, 3, 4) h(h(11), h(4), h(1)) false
  checkRaw "((2,3),4) row-major" h((2, 3), 4) h(h(h(12), h(4)), h(1)) true
  checkRaw "((2,3),4) wrong" h((2, 3), 4) h(h(h(12), h(5)), h(1)) false
  checkRaw "(2,(3,4)) row-major" h(2, (3, 4)) h(h(12), h(h(4), h(1))) true
  checkRaw "((),5)" (h().prod h(5)) (h().prod h(h(1))) true
  checkRaw "((),5) stride 2" (h().prod h(5)) (h().prod h(h(2))) false
  checkRaw "(5,())" (h(5).prod h()) (h(h(1)).prod h()) true
  checkRaw "(0) empty" h(0) h(h(1)) true
  checkRaw "(3,0,4)" h(3, 0, 4) h(h(0), h(4), h(1)) true
  checkRaw "(3,0,4) wrong" h(3, 0, 4) h(h(1), h(4), h(1)) false

/-! ### Matrix kernels

An index group `s` (rows, columns or `k`) is embedded into a larger grid `g` by an injective
`e : Layout s g` with nonzero offsets and strides ≠ 1; a matrix layout is the row-major or the
column-major (transposed) linearization of the product grid composed with the pair of
embeddings, a vector layout the linearization of the grid composed with the embedding. -/

/-- `gemv` (row-major and transposed `A`, row-major and column-major `x`) and `ger` on the row
group `er` and the column group `ec`. -/
def runMatVec {pr pc qr qc : Rank} {rows : Shape pr} {cols : Shape pc} {gr : Shape qr}
    {gc : Shape qc} (label : String) (mk : (n seed : Nat) → Tensor K (Fin n))
    (er : Layout rows gr) (her : er.Injective) (ec : Layout cols gc) (hec : ec.Injective) :
    IO Unit := do
  let amap := (FinHTupleMap.rowMajorMap (gr.prod gc)).comp (er.pair ec)
  let hamap : amap.Injective := FinHTupleMap.injective_comp _ _
    (FinHTupleMap.injective_rowMajorMap _) (FinHTupleMap.injective_of_pair her hec)
  let atmap := (FinHTupleMap.colMajorMap (gr.prod gc)).comp (er.pair ec)
  let xmap := (FinHTupleMap.rowMajorMap gc).comp ec
  let xtmap := (FinHTupleMap.colMajorMap gc).comp ec
  let ymap := (FinHTupleMap.rowMajorMap gr).comp er
  let hymap : ymap.Injective :=
    FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_rowMajorMap _) her
  let A := mk (gr.prod gc).numel 11
  let x := mk gc.numel 12
  let y := mk gr.numel 13
  let a : K := (mk 1 14).toVector[0]
  let b : K := (mk 1 15).toVector[0]
  check s!"{label} gemv" <| vecEq
    (ArrayType.tensorGemv (Ks := Ks) false a (some b) A amap x xmap y ymap hymap)
    (Vector.tensorGemv false a (some b) A.toVector amap x.toVector xmap y.toVector ymap hymap)
  check s!"{label} gemv transposed" <| vecEq
    (ArrayType.tensorGemv (Ks := Ks) false a (some b) A atmap x xtmap y ymap hymap)
    (Vector.tensorGemv false a (some b) A.toVector atmap x.toVector xtmap y.toVector ymap hymap)
  -- `ger`: `x` along the rows, `y` along the columns
  check s!"{label} ger" <| vecEq
    (ArrayType.tensorGer (Ks := Ks) a y ymap x xmap A amap hamap)
    (Vector.tensorGer a y.toVector ymap x.toVector xmap A.toVector amap hamap)
  check s!"{label} ger transposed sources" <| vecEq
    (ArrayType.tensorGer (Ks := Ks) a y ymap x xtmap A amap hamap)
    (Vector.tensorGer a y.toVector ymap x.toVector xtmap A.toVector amap hamap)

/-- `gemm` on the groups `ei` (rows), `ej` (columns) and `ek` (the sum), with a transposed `A`
and a row-major `B`, then a row-major `A` and a transposed `B`. -/
def runMatMul {pi pj pk qi qj qk : Rank} {is : Shape pi} {js : Shape pj} {ks : Shape pk}
    {gi : Shape qi} {gj : Shape qj} {gk : Shape qk} (label : String)
    (mk : (n seed : Nat) → Tensor K (Fin n))
    (ei : Layout is gi) (hei : ei.Injective) (ej : Layout js gj) (hej : ej.Injective)
    (ek : Layout ks gk) : IO Unit := do
  let amap := ((FinHTupleMap.rowMajorMap (gi.prod gk)).comp (ei.pair ek)).unitBatch
  let atmap := ((FinHTupleMap.colMajorMap (gi.prod gk)).comp (ei.pair ek)).unitBatch
  let bmap := ((FinHTupleMap.rowMajorMap (gk.prod gj)).comp (ek.pair ej)).unitBatch
  let btmap := ((FinHTupleMap.colMajorMap (gk.prod gj)).comp (ek.pair ej)).unitBatch
  let cmap := ((FinHTupleMap.rowMajorMap (gi.prod gj)).comp (ei.pair ej)).unitBatch
  let hcmap : cmap.Injective := FinHTupleMap.injective_unitBatch (FinHTupleMap.injective_comp _ _
    (FinHTupleMap.injective_rowMajorMap _) (FinHTupleMap.injective_of_pair hei hej))
  let A := mk (gi.prod gk).numel 21
  let B := mk (gk.prod gj).numel 22
  let C := mk (gi.prod gj).numel 23
  let a : K := (mk 1 24).toVector[0]
  let b : K := (mk 1 25).toVector[0]
  check s!"{label} gemm transposed A" <| vecEq
    (ArrayType.tensorGemm (Ks := Ks) false false a (some b) A atmap B bmap C cmap hcmap)
    (Vector.tensorGemm false false a (some b) A.toVector atmap B.toVector bmap C.toVector cmap
      hcmap)
  check s!"{label} gemm transposed B" <| vecEq
    (ArrayType.tensorGemm (Ks := Ks) false false a (some b) A amap B btmap C cmap hcmap)
    (Vector.tensorGemm false false a (some b) A.toVector amap B.toVector btmap C.toVector cmap
      hcmap)

/-- Batched `gemm`: the batch group `eb` is embedded with its own offset and stride in all three
layouts (row-major linearization of the batch grid in front of the matrix). -/
def runBatchMatMul {pb pi pj pk qb qi qj qk : Rank} {bs : Shape pb} {is : Shape pi}
    {js : Shape pj} {ks : Shape pk} {gb : Shape qb} {gi : Shape qi} {gj : Shape qj}
    {gk : Shape qk} (label : String) (mk : (n seed : Nat) → Tensor K (Fin n))
    (eb : Layout bs gb) (heb : eb.Injective) (ei : Layout is gi) (hei : ei.Injective)
    (ej : Layout js gj) (hej : ej.Injective) (ek : Layout ks gk) : IO Unit := do
  let amap := (FinHTupleMap.rowMajorMap (gb.prod (gi.prod gk))).comp (eb.pair (ei.pair ek))
  let bmap := (FinHTupleMap.rowMajorMap (gb.prod (gk.prod gj))).comp (eb.pair (ek.pair ej))
  let cmap := (FinHTupleMap.rowMajorMap (gb.prod (gi.prod gj))).comp (eb.pair (ei.pair ej))
  let hcmap : cmap.Injective := FinHTupleMap.injective_comp _ _
    (FinHTupleMap.injective_rowMajorMap _)
    (FinHTupleMap.injective_of_pair heb (FinHTupleMap.injective_of_pair hei hej))
  let A := mk (gb.prod (gi.prod gk)).numel 31
  let B := mk (gb.prod (gk.prod gj)).numel 32
  let C := mk (gb.prod (gi.prod gj)).numel 33
  let a : K := (mk 1 34).toVector[0]
  let b : K := (mk 1 35).toVector[0]
  check s!"{label} batched gemm" <| vecEq
    (ArrayType.tensorGemm (Ks := Ks) false false a (some b) A amap B bmap C cmap hcmap)
    (Vector.tensorGemm false false a (some b) A.toVector amap B.toVector bmap C.toVector cmap
      hcmap)

/-- Rank 0: the one index of `h()`. -/
abbrev g0 : Layout h() h() := FinHTupleMap.id h()
/-- Rank 1: `h(3)` at offset 1, stride 2 in `h(7)`. -/
abbrev g1 : Layout h(3) h(7) := s1 3 7 1 2
/-- Rank 1: `h(4)` at offset 2, stride 2 in `h(10)`. -/
abbrev g1' : Layout h(4) h(10) := s1 4 10 2 2
/-- Rank 2: `h(2, 3)` at `(1, 0)`, strides `(2, 1)` in `h(5, 4)`. -/
abbrev g2 : Layout h(2, 3) h(5, 4) := (s1 2 5 1 2).pair (s1 3 4 0 1)
/-- Rank 2: `h(2, 2)` at `(1, 1)`, strides `(1, 2)` in `h(4, 6)`. -/
abbrev g2' : Layout h(2, 2) h(4, 6) := (s1 2 4 1 1).pair (s1 2 6 1 2)

theorem injective_g0 : g0.Injective := FinHTupleMap.injective_id _
theorem injective_g1 : g1.Injective := injective_s1 _
theorem injective_g1' : g1'.Injective := injective_s1 _
theorem injective_g2 : g2.Injective :=
  FinHTupleMap.injective_of_pair (injective_s1 _) (injective_s1 _)
theorem injective_g2' : g2'.Injective :=
  FinHTupleMap.injective_of_pair (injective_s1 _) (injective_s1 _)

/-- `gemv`, `ger` and `gemm` with groups of rank 0, 1 and 2 in every position. -/
def runMatrix (label : String) (mk : (n seed : Nat) → Tensor K (Fin n)) : IO Unit := do
  runMatVec (Ks := Ks) s!"{label} rows h(2,3) cols h(4)" mk g2 injective_g2 g1' injective_g1'
  runMatVec (Ks := Ks) s!"{label} rows h(3) cols h(2,2)" mk g1 injective_g1 g2' injective_g2'
  runMatVec (Ks := Ks) s!"{label} rows h(2,3) cols h(2,2)" mk g2 injective_g2 g2' injective_g2'
  runMatVec (Ks := Ks) s!"{label} rows h() cols h(4)" mk g0 injective_g0 g1' injective_g1'
  runMatVec (Ks := Ks) s!"{label} rows h(3) cols h()" mk g1 injective_g1 g0 injective_g0
  runMatVec (Ks := Ks) s!"{label} rows h() cols h()" mk g0 injective_g0 g0 injective_g0
  runMatMul (Ks := Ks) s!"{label} i h(2,3) j h(4) k h(2,2)" mk g2 injective_g2 g1' injective_g1' g2'
  runMatMul (Ks := Ks) s!"{label} i h(3) j h(2,2) k h(4)" mk g1 injective_g1 g2' injective_g2' g1'
  runMatMul (Ks := Ks) s!"{label} i h(3) j h(4) k h()" mk g1 injective_g1 g1' injective_g1' g0
  runMatMul (Ks := Ks) s!"{label} i h() j h(3) k h(2,3)" mk g0 injective_g0 g1 injective_g1 g2
  runMatMul (Ks := Ks) s!"{label} i h(4) j h() k h(3)" mk g1' injective_g1' g0 injective_g0 g1
  runBatchMatMul (Ks := Ks) s!"{label} batch h(3) i h(2,3) j h(4) k h(2,2)" mk g1 injective_g1
    g2 injective_g2 g1' injective_g1' g2'
  runBatchMatMul (Ks := Ks) s!"{label} batch h(2,2) i h(3) j h() k h(4)" mk g2' injective_g2'
    g1 injective_g1 g0 injective_g0 g1'
  runBatchMatMul (Ks := Ks) s!"{label} batch h(4) i h() j h(3) k h()" mk g1' injective_g1'
    g0 injective_g0 g1 injective_g1 g0

end Generic

def run : IO Unit := do
  runAll (Ks := Buffer Float) "Float64" mkFloat
  runAll (Ks := Buffer Complex64) "Complex64" mkComplex
  runRaw
  runContiguousAll (Ks := Buffer Float) "Float64" mkFloat
  runContiguousAll (Ks := Buffer Complex64) "Complex64" mkComplex
  runGatherAll (Ks := Buffer Float) "Float64" mkFloat
  runGatherAll (Ks := Buffer Complex64) "Complex64" mkComplex
  runMatrix (Ks := Buffer Float) "Float64" mkFloat
  runMatrix (Ks := Buffer Complex64) "Complex64" mkComplex

end NumLean.Tests.LayoutWalkKernels
