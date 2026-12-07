/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Ring.TensorRingOpsLemmas
public meta import NumLean.Kernel.Ring.TensorRingOpsLemmas
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util

/-!
# `TensorRingOps` from the kernels: on host tensors, and the axioms

The definition is in `NumLean/Kernel/Ring/TensorRingOps.lean`, the laws in `Ring/TensorRingOpsLemmas.lean`. Here:
the axioms of the laws, and every method of `tensorRingOpsByLanes` on host tensors (the interpreter) against
the generic `TensorRingOps` instance, for `Float64` and `Float32`, with small integers (every operation is exact,
so the fused and reordered kernels give the same bits), through contiguous layouts (row-major, a contiguous slice)
and strided ones (column-major, a slice with a stride).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Ring

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/--
info: 'NumLean.KernelLang.Lemmas.tensorRingOpsByLanes_real_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Lemmas.tensorRingOpsByLanes_real_eq

/--
info: 'NumLean.KernelLang.Lemmas.lawfulRoundingTensorRingOps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Lemmas.lawfulRoundingTensorRingOps

/--
info: 'NumLean.KernelLang.Lemmas.lawfulTensorRingOps_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Lemmas.lawfulTensorRingOps_real

/-- The rounding laws on `Float64` (the tiles for a scalar of 8 bytes), for every `KernelOps Float64`. -/
example [KernelOps Float64] :
    @LawfulRoundingTensorRingOps (Buffer Float64) Float64 _ _ _ _ (tensorRingOpsByLanes DeviceTune.f64) :=
  Lemmas.lawfulRoundingTensorRingOps DeviceTune.f64 AddZeroExact.of_ieeeBinary

/-- The rounding laws on `Float32` (the tiles for a scalar of 4 bytes), for every `KernelOps Float32`. -/
example [KernelOps Float32] :
    @LawfulRoundingTensorRingOps (Buffer Float32) Float32 _ _ _ _ tensorRingOpsByLanes :=
  Lemmas.lawfulRoundingTensorRingOps (h0 := AddZeroExact.of_ieeeBinary)

/-- A contiguous slice and a slice with stride `2` behind it do not meet. -/
theorem slices_disjoint (len : Nat) :
    Disjoint (Layout.contiguous1D (len := len) (n := 3 * len) 0 (by omega)).range
      (FinHTupleMap.strided1D (len := len) (n := 3 * len) len 2 ⟨by omega, by decide⟩).range := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have h := congrArg HTuple.toScalar hj
  have hi : i.val.toScalar < len := by simpa using i.isLt
  simp only [FinHTupleMap.Lemmas.eval_contiguous1D, FinHTupleMap.Lemmas.eval_strided1D] at h
  simp at h
  omega

section

variable (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] [TensorRingOps Rs R] (ofInt : Int → R) (bits : R → UInt64)

/-- The bits of the entries of a tensor. -/
def bitsOf {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (bits : R → UInt64) {n : Nat} (t : R^[n]) :
    Array UInt64 :=
  Array.ofFn fun i : Fin n => bits t[i]

/-- Deterministic small integers. -/
def dat (ofInt : Int → R) (n a b m : Nat) : R^[n] :=
  Tensor.ofFn fun i => ofInt (((i.val * a + b) % m : Nat) - (m / 2 : Nat))

/-- The methods over one shape (`tensorSum`, `tensorDot`, `tensorAxpy`, `tensorScal`, `tensorMul`), through two
layouts of the operand and an injective layout of the destination: the kernels against the generic instance, bit
for bit. -/
def testVec {q : Rank} (shape : Shape q) {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m))
    (hy : ymap.Injective) (name : String) : IO Unit := do
  let K : TensorRingOps Rs R := tensorRingOpsByLanes
  let xs : R^[n] := dat R ofInt n 7 3 13
  let ys : R^[m] := dat R ofInt m 5 1 11
  let a : R := ofInt 3
  check (bits (K.tensorSum xs xmap) == bits (TensorRingOps.tensorSum xs xmap)) s!"Ring: {name}: tensorSum"
  check (bits (K.tensorSum ys ymap) == bits (TensorRingOps.tensorSum ys ymap)) s!"Ring: {name}: tensorSum (y)"
  check (bits (K.tensorDot xs xmap ys ymap) == bits (TensorRingOps.tensorDot xs xmap ys ymap))
    s!"Ring: {name}: tensorDot"
  check (bitsOf bits (K.tensorAxpy a xs xmap ys ymap hy) == bitsOf bits (TensorRingOps.tensorAxpy a xs xmap ys ymap hy))
    s!"Ring: {name}: tensorAxpy"
  check (bitsOf bits (K.tensorScal a ys ymap hy) == bitsOf bits (TensorRingOps.tensorScal a ys ymap hy))
    s!"Ring: {name}: tensorScal"
  check (bitsOf bits (K.tensorMul xs xmap ys ymap hy) == bitsOf bits (TensorRingOps.tensorMul xs xmap ys ymap hy))
    s!"Ring: {name}: tensorMul"

/-- `tensorAxpySelf`: a slice with stride `2` gets `a` times a contiguous slice of the same tensor. -/
def testSelf (len : Nat) : IO Unit := do
  let K : TensorRingOps Rs R := tensorRingOpsByLanes
  let src : Layout h(len) h(3 * len) := Layout.contiguous1D 0 (by omega)
  let dst : Layout h(len) h(3 * len) := FinHTupleMap.strided1D len 2 ⟨by omega, by decide⟩
  have hd : dst.Injective := FinHTupleMap.Lemmas.injective_strided1D len 2 ⟨by omega, by decide⟩
  let data : R^[3 * len] := dat R ofInt (3 * len) 7 3 13
  let a : R := ofInt (-2)
  check (bitsOf bits (K.tensorAxpySelf a data src dst hd (slices_disjoint len))
      == bitsOf bits (TensorRingOps.tensorAxpySelf a data src dst hd (slices_disjoint len)))
    s!"Ring: tensorAxpySelf ({len})"

/-- `tensorGemv`, `tensorGemvNew` and `tensorGer` over two shapes, through the given layouts. -/
def testMat {rr rc : Rank} (rows : Shape rr) (cols : Shape rc) {an xn yn : Nat}
    (amap : Layout (rows.prod cols) h(an)) (ha : amap.Injective) (xmap : Layout cols h(xn))
    (ymap : Layout rows h(yn)) (hy : ymap.Injective) (name : String) : IO Unit := do
  let K : TensorRingOps Rs R := tensorRingOpsByLanes
  let A : R^[an] := dat R ofInt an 3 2 7
  let x : R^[xn] := dat R ofInt xn 7 3 13
  let y : R^[yn] := dat R ofInt yn 5 1 11
  let alpha : R := ofInt 2
  for beta in [none, some (ofInt 3)] do
    for conjA in [false, true] do
      check (bitsOf bits (K.tensorGemv conjA alpha beta A amap x xmap y ymap hy)
          == bitsOf bits (TensorRingOps.tensorGemv conjA alpha beta A amap x xmap y ymap hy))
        s!"Ring: {name}: tensorGemv, beta {beta.isSome}, conjA {conjA}"
  check (bitsOf bits (K.tensorGemvNew false alpha A amap x xmap)
      == bitsOf bits (TensorRingOps.tensorGemvNew false alpha A amap x xmap)) s!"Ring: {name}: tensorGemvNew"
  -- the rank-one update `A := A + alpha y xᵀ` (`y` over the rows, `x` over the columns)
  check (bitsOf bits (K.tensorGer alpha y ymap x xmap A amap ha)
      == bitsOf bits (TensorRingOps.tensorGer alpha y ymap x xmap A amap ha)) s!"Ring: {name}: tensorGer"

/-- `tensorGemm` and `tensorGemmNew` over a batch and three shapes, through the given layouts. -/
def testGemm {rb ri rj rk : Rank} (bs : Shape rb) (is : Shape ri) (js : Shape rj) (ks : Shape rk)
    (amap : Layout (bs.prod (is.prod ks)) h((bs.prod (is.prod ks)).numel))
    (bmap : Layout (bs.prod (ks.prod js)) h((bs.prod (ks.prod js)).numel))
    (cmap : Layout (bs.prod (is.prod js)) h((bs.prod (is.prod js)).numel)) (hc : cmap.Injective)
    (name : String) : IO Unit := do
  let K : TensorRingOps Rs R := tensorRingOpsByLanes
  let A : R^[(bs.prod (is.prod ks)).numel] := dat R ofInt _ 3 2 7
  let B : R^[(bs.prod (ks.prod js)).numel] := dat R ofInt _ 11 4 9
  let C : R^[(bs.prod (is.prod js)).numel] := dat R ofInt _ 5 1 11
  let alpha : R := ofInt 2
  for beta in [none, some (ofInt (-3))] do
    check (bitsOf bits (K.tensorGemm false true alpha beta A amap B bmap C cmap hc)
        == bitsOf bits (TensorRingOps.tensorGemm false true alpha beta A amap B bmap C cmap hc))
      s!"Ring: {name}: tensorGemm, beta {beta.isSome}"
  check (bitsOf bits (K.tensorGemmNew false false alpha A amap B bmap)
      == bitsOf bits (TensorRingOps.tensorGemmNew false false alpha A amap B bmap)) s!"Ring: {name}: tensorGemmNew"

/-- Every method, through contiguous and strided layouts. -/
def runAll (name : String) : IO Unit := do
  -- one axis: a contiguous slice and a slice with a stride
  for len in [1, 7, 300] do
    let xc : Layout h(len) h(len + 2) := Layout.contiguous1D 1 (by omega)
    let xst : Layout h(len) h(3 * len) := FinHTupleMap.strided1D 0 3 ⟨by omega, by decide⟩
    let yc : Layout h(len) h(len + 3) := Layout.contiguous1D 2 (by omega)
    let yst : Layout h(len) h(2 * len + 1) := FinHTupleMap.strided1D 1 2 ⟨by omega, by decide⟩
    testVec R ofInt bits h(len) xc yc (FinHTupleMap.Lemmas.injective_contiguous1D 2 (by omega))
      s!"{name}, {len}, contiguous/contiguous"
    testVec R ofInt bits h(len) xst yc (FinHTupleMap.Lemmas.injective_contiguous1D 2 (by omega))
      s!"{name}, {len}, strided/contiguous"
    testVec R ofInt bits h(len) xc yst (FinHTupleMap.Lemmas.injective_strided1D 1 2 ⟨by omega, by decide⟩)
      s!"{name}, {len}, contiguous/strided"
    testVec R ofInt bits h(len) xst yst (FinHTupleMap.Lemmas.injective_strided1D 1 2 ⟨by omega, by decide⟩)
      s!"{name}, {len}, strided/strided"
  -- several axes: row-major (contiguous) and column-major (strided)
  testVec R ofInt bits h(3, 5) (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    s!"{name}, h(3, 5), row/row"
  testVec R ofInt bits h(3, 5) (Layout.colMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    s!"{name}, h(3, 5), col/row"
  testVec R ofInt bits h(2, 3, 4) (Layout.rowMajor _) (Layout.colMajor _)
    (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 s!"{name}, h(2, 3, 4), row/col"
  testSelf R ofInt bits 1
  testSelf R ofInt bits 9
  -- matrices
  testMat R ofInt bits h(4) h(5) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    (Layout.contiguous1D (n := 7) 1 (by omega)) (Layout.contiguous1D (n := 4) 0 (by omega))
    (FinHTupleMap.Lemmas.injective_contiguous1D 0 (by omega)) s!"{name}, 4 x 5, contiguous"
  testMat R ofInt bits h(4) h(5) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    (FinHTupleMap.strided1D (n := 11) 1 2 ⟨by omega, by decide⟩) (FinHTupleMap.strided1D (n := 12) 0 3 ⟨by omega, by decide⟩)
    (FinHTupleMap.Lemmas.injective_strided1D 0 3 ⟨by omega, by decide⟩) s!"{name}, 4 x 5, strided"
  testMat R ofInt bits h(2, 3) h(3, 2) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    (Layout.colMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    s!"{name}, (2, 3) x (3, 2), col/col/row"
  -- matrix products: no batch, and a batch
  testGemm R ofInt bits (HTuple.unit : Shape .unit) h(3) h(4) h(5) (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _)
    (FinHTupleMap.Lemmas.injective_rowMajorMap _) s!"{name}, gemm 3 x 5 x 4, contiguous"
  testGemm R ofInt bits (HTuple.unit : Shape .unit) h(3) h(4) h(5) (Layout.colMajor _) (Layout.rowMajor _) (Layout.colMajor _)
    (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 s!"{name}, gemm 3 x 5 x 4, strided"
  testGemm R ofInt bits h(2) h(3) h(2, 2) h(3) (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _)
    (FinHTupleMap.Lemmas.injective_rowMajorMap _) s!"{name}, gemm batch 2, contiguous"
  testGemm R ofInt bits h(2) h(3) h(2, 2) h(3) (Layout.rowMajor _) (Layout.colMajor _) (Layout.colMajor _)
    (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 s!"{name}, gemm batch 2, strided"

end

/-! The reference of this file is NumLean's generic loops. They are named here, at a priority above the instances
of the float scalars (`KernelLang.Host.tensorRingOpsAuto32`, `tensorRingOpsAuto64`: the dispatch between these
loops and the compiled kernels), so that `TensorRingOps.…` below is the generic loop at every size. -/

local instance (priority := high) genericLoops32 : NumLean.TensorRingOps (NumLean.Buffer Float32) Float32 :=
  NumLean.instTensorRingOpsOfArrayType

local instance (priority := high) genericLoops64 : NumLean.TensorRingOps (NumLean.Buffer Float) Float :=
  NumLean.instTensorRingOpsOfArrayType

/-- Every method, at `Float64` and at `Float32`. -/
def run : IO Unit := do
  runAll Float64 (fun z => Float.ofInt z) (fun x => x.toBits) "Float64"
  runAll Float32 (fun z => Float32.ofInt z) (fun x => x.toBits.toUInt64) "Float32"

#eval run

end NumLean.Tests.KernelLang.Ring
