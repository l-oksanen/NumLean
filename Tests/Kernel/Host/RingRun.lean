/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Kernel.Host.Auto
public import NumLean.Kernel.Host.Ring
public import Tests.Kernel.Host.Util

/-!
# `TensorRingOps` from the compiled kernels against the generic instance

`runRing`: **every method** of `Host.tensorRingOps32` and `Host.tensorRingOps64` (the eleven methods of
`TensorRingOps`, each a compiled operation of `Host/Ops.lean`) against NumLean's generic `TensorRingOps`
instance, with small integers (every operation is exact, so the fused and reordered kernels give the same bits),
through contiguous layouts (row-major, a contiguous slice) and strided ones (column-major, a slice with a
stride): what `Tests/Kernel/Ring/TensorRingOps.lean` does with the interpreter.

`lake test` runs it (`runRing`).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean NumLean.Tensor

/-- A contiguous slice and a slice with stride `2` behind it do not meet. -/
theorem ring_slices_disjoint (len : Nat) :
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

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [TensorRingOps Rs R]

/-- Deterministic small integers. -/
def ringDat (X : PrecOps R) (n a b m : Nat) : R^[n] :=
  Tensor.ofFn fun i => X.ofFloat (Float.ofInt ((((i.val * a + b) % m : Nat) : Int) - ((m / 2 : Nat) : Int)))

/-- Fail unless two scalars have the same bits. -/
def sameBits (X : PrecOps R) (what : String) (got want : R) : IO Unit := do
  unless X.bits got == X.bits want do
    throw <| IO.userError
      s!"host backend test failed: {what} ({X.name}): got bits {X.bits got}, want {X.bits want}"

/-- The methods over one shape (`tensorSum`, `tensorDot`, `tensorAxpy`, `tensorScal`, `tensorMul`), through two
layouts of the operand and an injective layout of the destination: the compiled kernels `K` against the generic
instance, bit for bit. -/
def ringVec (T : Tally) (X : PrecOps R) (K : TensorRingOps Rs R) {q : Rank} (shape : Shape q) {n m : Nat}
    (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (hy : ymap.Injective) (name : String) : IO Unit := do
  let xs : R^[n] := ringDat X n 7 3 13
  let ys : R^[m] := ringDat X m 5 1 11
  let a : R := X.ofFloat 3
  sameBits X s!"Ring: {name}: tensorSum" (K.tensorSum xs xmap) (TensorRingOps.tensorSum xs xmap)
  sameBits X s!"Ring: {name}: tensorSum (y)" (K.tensorSum ys ymap) (TensorRingOps.tensorSum ys ymap)
  sameBits X s!"Ring: {name}: tensorDot" (K.tensorDot xs xmap ys ymap) (TensorRingOps.tensorDot xs xmap ys ymap)
  same X s!"Ring: {name}: tensorAxpy" (K.tensorAxpy a xs xmap ys ymap hy) (TensorRingOps.tensorAxpy a xs xmap ys ymap hy)
  same X s!"Ring: {name}: tensorScal" (K.tensorScal a ys ymap hy) (TensorRingOps.tensorScal a ys ymap hy)
  same X s!"Ring: {name}: tensorMul" (K.tensorMul xs xmap ys ymap hy) (TensorRingOps.tensorMul xs xmap ys ymap hy)
  T.calls.modify (· + 6)

/-- `tensorAxpySelf`: a slice with stride `2` gets `a` times a contiguous slice of the same tensor. -/
def ringSelf (T : Tally) (X : PrecOps R) (K : TensorRingOps Rs R) (len : Nat) : IO Unit := do
  let src : Layout h(len) h(3 * len) := Layout.contiguous1D 0 (by omega)
  let dst : Layout h(len) h(3 * len) := FinHTupleMap.strided1D len 2 ⟨by omega, by decide⟩
  have hd : dst.Injective := FinHTupleMap.Lemmas.injective_strided1D len 2 ⟨by omega, by decide⟩
  let data : R^[3 * len] := ringDat X (3 * len) 7 3 13
  let a : R := X.ofFloat (-2)
  same X s!"Ring: tensorAxpySelf ({len})" (K.tensorAxpySelf a data src dst hd (ring_slices_disjoint len))
    (TensorRingOps.tensorAxpySelf a data src dst hd (ring_slices_disjoint len))
  T.calls.modify (· + 1)

/-- `tensorGemv`, `tensorGemvNew` and `tensorGer` over two shapes, through the given layouts. -/
def ringMat (T : Tally) (X : PrecOps R) (K : TensorRingOps Rs R) {rr rc : Rank} (rows : Shape rr) (cols : Shape rc)
    {an xn yn : Nat} (amap : Layout (rows.prod cols) h(an)) (ha : amap.Injective) (xmap : Layout cols h(xn))
    (ymap : Layout rows h(yn)) (hy : ymap.Injective) (name : String) : IO Unit := do
  let A : R^[an] := ringDat X an 3 2 7
  let x : R^[xn] := ringDat X xn 7 3 13
  let y : R^[yn] := ringDat X yn 5 1 11
  let alpha : R := X.ofFloat 2
  for beta in [none, some (X.ofFloat 3)] do
    for conjA in [false, true] do
      same X s!"Ring: {name}: tensorGemv, beta {beta.isSome}, conjA {conjA}"
        (K.tensorGemv conjA alpha beta A amap x xmap y ymap hy)
        (TensorRingOps.tensorGemv conjA alpha beta A amap x xmap y ymap hy)
      T.calls.modify (· + 1)
  same X s!"Ring: {name}: tensorGemvNew" (K.tensorGemvNew false alpha A amap x xmap)
    (TensorRingOps.tensorGemvNew false alpha A amap x xmap)
  -- the rank-one update `A := A + alpha y xᵀ` (`y` over the rows, `x` over the columns)
  same X s!"Ring: {name}: tensorGer" (K.tensorGer alpha y ymap x xmap A amap ha)
    (TensorRingOps.tensorGer alpha y ymap x xmap A amap ha)
  T.calls.modify (· + 2)

/-- `tensorGemm` and `tensorGemmNew` over a batch and three shapes, through the given layouts. -/
def ringGemm (T : Tally) (X : PrecOps R) (K : TensorRingOps Rs R) {rb ri rj rk : Rank} (bs : Shape rb)
    (is : Shape ri) (js : Shape rj) (ks : Shape rk)
    (amap : Layout (bs.prod (is.prod ks)) h((bs.prod (is.prod ks)).numel))
    (bmap : Layout (bs.prod (ks.prod js)) h((bs.prod (ks.prod js)).numel))
    (cmap : Layout (bs.prod (is.prod js)) h((bs.prod (is.prod js)).numel)) (hc : cmap.Injective)
    (name : String) : IO Unit := do
  let A : R^[(bs.prod (is.prod ks)).numel] := ringDat X _ 3 2 7
  let B : R^[(bs.prod (ks.prod js)).numel] := ringDat X _ 11 4 9
  let C : R^[(bs.prod (is.prod js)).numel] := ringDat X _ 5 1 11
  let alpha : R := X.ofFloat 2
  for beta in [none, some (X.ofFloat (-3))] do
    same X s!"Ring: {name}: tensorGemm, beta {beta.isSome}" (K.tensorGemm false true alpha beta A amap B bmap C cmap hc)
      (TensorRingOps.tensorGemm false true alpha beta A amap B bmap C cmap hc)
    T.calls.modify (· + 1)
  same X s!"Ring: {name}: tensorGemmNew" (K.tensorGemmNew false false alpha A amap B bmap)
    (TensorRingOps.tensorGemmNew false false alpha A amap B bmap)
  T.calls.modify (· + 1)

/-- Every method, through contiguous and strided layouts. -/
def ringAll (T : Tally) (X : PrecOps R) (K : TensorRingOps Rs R) : IO Unit := do
  let name := X.name
  -- one axis: a contiguous slice and a slice with a stride
  for len in [1, 7, 300] do
    let xc : Layout h(len) h(len + 2) := Layout.contiguous1D 1 (by omega)
    let xst : Layout h(len) h(3 * len) := FinHTupleMap.strided1D 0 3 ⟨by omega, by decide⟩
    let yc : Layout h(len) h(len + 3) := Layout.contiguous1D 2 (by omega)
    let yst : Layout h(len) h(2 * len + 1) := FinHTupleMap.strided1D 1 2 ⟨by omega, by decide⟩
    ringVec T X K h(len) xc yc (FinHTupleMap.Lemmas.injective_contiguous1D 2 (by omega))
      s!"{name}, {len}, contiguous/contiguous"
    ringVec T X K h(len) xst yc (FinHTupleMap.Lemmas.injective_contiguous1D 2 (by omega))
      s!"{name}, {len}, strided/contiguous"
    ringVec T X K h(len) xc yst (FinHTupleMap.Lemmas.injective_strided1D 1 2 ⟨by omega, by decide⟩)
      s!"{name}, {len}, contiguous/strided"
    ringVec T X K h(len) xst yst (FinHTupleMap.Lemmas.injective_strided1D 1 2 ⟨by omega, by decide⟩)
      s!"{name}, {len}, strided/strided"
  -- several axes: row-major (contiguous) and column-major (strided)
  ringVec T X K h(3, 5) (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    s!"{name}, h(3, 5), row/row"
  ringVec T X K h(3, 5) (Layout.colMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    s!"{name}, h(3, 5), col/row"
  ringVec T X K h(2, 3, 4) (Layout.rowMajor _) (Layout.colMajor _)
    (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 s!"{name}, h(2, 3, 4), row/col"
  ringSelf T X K 1
  ringSelf T X K 9
  -- matrices
  ringMat T X K h(4) h(5) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    (Layout.contiguous1D (n := 7) 1 (by omega)) (Layout.contiguous1D (n := 4) 0 (by omega))
    (FinHTupleMap.Lemmas.injective_contiguous1D 0 (by omega)) s!"{name}, 4 x 5, contiguous"
  ringMat T X K h(4) h(5) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    (FinHTupleMap.strided1D (n := 11) 1 2 ⟨by omega, by decide⟩) (FinHTupleMap.strided1D (n := 12) 0 3 ⟨by omega, by decide⟩)
    (FinHTupleMap.Lemmas.injective_strided1D 0 3 ⟨by omega, by decide⟩) s!"{name}, 4 x 5, strided"
  ringMat T X K h(2, 3) h(3, 2) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    (Layout.colMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    s!"{name}, (2, 3) x (3, 2), col/col/row"
  -- matrix products: no batch, and a batch
  ringGemm T X K (HTuple.unit : Shape .unit) h(3) h(4) h(5) (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _)
    (FinHTupleMap.Lemmas.injective_rowMajorMap _) s!"{name}, gemm 3 x 5 x 4, contiguous"
  ringGemm T X K (HTuple.unit : Shape .unit) h(3) h(4) h(5) (Layout.colMajor _) (Layout.rowMajor _) (Layout.colMajor _)
    (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 s!"{name}, gemm 3 x 5 x 4, strided"
  ringGemm T X K h(2) h(3) h(2, 2) h(3) (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _)
    (FinHTupleMap.Lemmas.injective_rowMajorMap _) s!"{name}, gemm batch 2, contiguous"
  ringGemm T X K h(2) h(3) h(2, 2) h(3) (Layout.rowMajor _) (Layout.colMajor _) (Layout.colMajor _)
    (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 s!"{name}, gemm batch 2, strided"

end

/-! The reference of this file is NumLean's generic loops. They are named here, at a priority above the instances
of the float scalars (`KernelLang.Host.tensorRingOpsAuto32`, `tensorRingOpsAuto64`: the dispatch between these
loops and the compiled kernels), so that `TensorRingOps.…` below is the generic loop at every size. -/

local instance (priority := high) genericLoops32 : NumLean.TensorRingOps (NumLean.Buffer Float32) Float32 :=
  NumLean.instTensorRingOpsOfArrayType

local instance (priority := high) genericLoops64 : NumLean.TensorRingOps (NumLean.Buffer Float) Float :=
  NumLean.instTensorRingOpsOfArrayType

/-- Every method of the two structures of the host against the generic instance. -/
def runRing : IO Unit := do
  let T ← Tally.new
  ringAll T p32 Host.tensorRingOps32
  ringAll T p64 Host.tensorRingOps64
  IO.println s!"host backend: {← T.calls.get} calls of the eleven methods of Host.tensorRingOps32 and Host.tensorRingOps64 agree with the generic TensorRingOps instance bit for bit (exactly representable data)"
  let T ← Tally.new
  ringAll T p32 Host.tensorRingOpsAuto32
  ringAll T p64 Host.tensorRingOpsAuto64
  IO.println s!"host backend: {← T.calls.get} calls of the eleven methods of Host.tensorRingOpsAuto32 and Host.tensorRingOpsAuto64 (the generic loop below the thresholds, the compiled kernels from them on) agree with the generic TensorRingOps instance bit for bit (exactly representable data)"

end NumLean.Tests.KernelLang.Host
