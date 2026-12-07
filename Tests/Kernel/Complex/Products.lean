/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Complex.Ops.ProductsLemmas
public meta import NumLean.Kernel.Complex.Ops.ProductsLemmas
public import Tests.Kernel.Complex.Util
public meta import Tests.Kernel.Complex.Util

/-!
# Complex products and reductions on host tensors

`cger`, `cgemvNew`, `cgemv`, `cgemmNew`, `cgemm`, `cdot`, `csum` (`Complex/Ops/Products.lean`) run by the
interpreter on host tensors of `Complex64` and `Complex32`, against NumLean's `TensorRingOps` methods (the generic
host instance, and at `Complex64` the native `dot`, `gemv`, `gemm`), **bit for bit** on data that rounds: the
kernels fold in the order of NumLean's specification and fuse nothing. Every conjugation flag, `beta` given or
not, row-major and column-major layouts, a batch. `caxpySelf` is compared with the entries computed with the
arithmetic of the scalar. Then the axioms of the theorems, and the equalities over `ℂ` as instances.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Cx.Products

open NumLean.KernelLang NumLean.KernelLang.Ops NumLean NumLean.Tensor NumLean.Tests.KernelLang
  NumLean.Tests.KernelLang.Cx

/-- `caxpySelf`, `cdot`, `csum` on `Complex64` for a shape. -/
def testVec64 {q : Rank} (shape : Shape q) (name : String) : IO Unit := do
  let n := shape.numel
  let xs := t64 n (c64 1)
  let ys := t64 n (c64 77)
  let one (xmap ymap : Layout shape h(n)) (lname : String) : IO Unit := do
    check (sameZ64 (cdot xs xmap ys ymap) (TensorRingOps.tensorDot xs xmap ys ymap))
      s!"Complex64 {name}, {lname}: cdot differs from tensorDot"
    check (sameZ64 (csum xs xmap) (TensorRingOps.tensorSum xs xmap))
      s!"Complex64 {name}, {lname}: csum differs from tensorSum"
  one (Layout.rowMajor _) (Layout.rowMajor _) "row/row"
  one (Layout.colMajor _) (Layout.rowMajor _) "col/row"
  one (Layout.rowMajor _) (Layout.colMajor _) "row/col"

/-- `caxpySelf` on `Complex64`: the low half of a tensor into its high half, and the high half into the low half,
against the entries computed with the arithmetic of `Complex64`. -/
def testSelf64 (h : Nat) : IO Unit := do
  let data := t64 (h + h) (c64 41)
  let a : Complex64 := ⟨0.37, -1.73⟩
  let lo : Layout h(h) h(h + h) := FinHTupleMap.contiguous1D 0 (by omega)
  let hi : Layout h(h) h(h + h) := FinHTupleMap.contiguous1D h (by omega)
  let up : Complex64^[h + h] := Tensor.ofFn fun i =>
    if i.val < h then data[i] else data[i] + a * (data.data.toArray[i.val - h]?).getD 0
  let down : Complex64^[h + h] := Tensor.ofFn fun i =>
    if i.val < h then data[i] + a * (data.data.toArray[i.val + h]?).getD 0 else data[i]
  check (same64 (caxpySelf a data lo hi (FinHTupleMap.Lemmas.injective_contiguous1D _ _)) up)
    s!"Complex64 {h}: caxpySelf (low into high) is not data[dst] + a * data[src]"
  check (same64 (caxpySelf a data hi lo (FinHTupleMap.Lemmas.injective_contiguous1D _ _)) down)
    s!"Complex64 {h}: caxpySelf (high into low) is not data[dst] + a * data[src]"

/-- `cger`, `cgemvNew`, `cgemv` on `Complex64`. -/
def testMat64 {rr rc : Rank} (rows : Shape rr) (cols : Shape rc) (name : String) : IO Unit := do
  let an := (rows.prod cols).numel
  let A := t64 an (c64 5)
  let x := t64 cols.numel (c64 11)
  let u := t64 rows.numel (c64 19)
  let y := t64 rows.numel (c64 23)
  let alpha : Complex64 := ⟨1.1, 0.7⟩
  let one (amap : Layout (rows.prod cols) h(an)) (ha : amap.Injective) (lname : String) : IO Unit := do
    check (same64 (cger alpha u (Layout.rowMajor _) x (Layout.colMajor _) A amap ha)
        (TensorRingOps.tensorGer alpha u (Layout.rowMajor _) x (Layout.colMajor _) A amap ha))
      s!"Complex64 {name}, {lname}: cger differs from tensorGer"
    for conjA in [false, true] do
      check (same64 (cgemvNew conjA alpha A amap x (Layout.colMajor _))
          (TensorRingOps.tensorGemvNew conjA alpha A amap x (Layout.colMajor _)))
        s!"Complex64 {name}, {lname}, conjA = {conjA}: cgemvNew differs from tensorGemvNew"
      for beta in [none, some (⟨-0.3, 2.1⟩ : Complex64)] do
        check (same64
            (cgemv conjA alpha beta A amap x (Layout.rowMajor _) y (Layout.colMajor _)
              (FinHTupleMap.Lemmas.bijective_colMajorMap _).1)
            (TensorRingOps.tensorGemv conjA alpha beta A amap x (Layout.rowMajor _) y (Layout.colMajor _)
              (FinHTupleMap.Lemmas.bijective_colMajorMap _).1))
          s!"Complex64 {name}, {lname}, conjA = {conjA}, beta = {beta.isSome}: cgemv differs from tensorGemv"
  one (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) "A row-major"
  one (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 "A column-major"

/-- `cgemmNew` and `cgemm` on `Complex64` for the four groups of axes: every pair of conjugation flags, the
row-major and the column-major layouts of the operands and of the destination, `beta` given or not. -/
def testGemm64 {rb ri rj rk : Rank} (bs : Shape rb) (is : Shape ri) (js : Shape rj) (ks : Shape rk)
    (name : String) : IO Unit := do
  let an := (bs.prod (is.prod ks)).numel
  let bn := (bs.prod (ks.prod js)).numel
  let cn := (bs.prod (is.prod js)).numel
  let A := t64 an (c64 5)
  let B := t64 bn (c64 61)
  let C := t64 cn (c64 97)
  let alpha : Complex64 := ⟨1.1, 0.7⟩
  let one (amap : Layout (bs.prod (is.prod ks)) h(an)) (bmap : Layout (bs.prod (ks.prod js)) h(bn))
      (cmap : Layout (bs.prod (is.prod js)) h(cn)) (hc : cmap.Injective) (lname : String) : IO Unit := do
    for conjA in [false, true] do
      for conjB in [false, true] do
        check (same64 (cgemmNew conjA conjB alpha A amap B bmap)
            (TensorRingOps.tensorGemmNew conjA conjB alpha A amap B bmap))
          s!"Complex64 {name}, {lname}, conj = {conjA} {conjB}: cgemmNew differs from tensorGemmNew"
        for beta in [none, some (⟨-0.3, 2.1⟩ : Complex64)] do
          check (same64 (cgemm conjA conjB alpha beta A amap B bmap C cmap hc)
              (TensorRingOps.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hc))
            s!"Complex64 {name}, {lname}, conj = {conjA} {conjB}, beta = {beta.isSome}: cgemm differs from tensorGemm"
  one (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    "row/row/row"
  one (Layout.colMajor _) (Layout.rowMajor _) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    "col/row/col"
  one (Layout.rowMajor _) (Layout.colMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    "row/col/row"

/-- `caxpySelf`, `cdot`, `csum` on `Complex32` for a shape. -/
def testVec32 {q : Rank} (shape : Shape q) (name : String) : IO Unit := do
  let n := shape.numel
  let xs := t32 n (c32 1)
  let ys := t32 n (c32 77)
  let one (xmap ymap : Layout shape h(n)) (lname : String) : IO Unit := do
    check (sameZ32 (cdot xs xmap ys ymap) (TensorRingOps.tensorDot xs xmap ys ymap))
      s!"Complex32 {name}, {lname}: cdot differs from tensorDot"
    check (sameZ32 (csum xs xmap) (TensorRingOps.tensorSum xs xmap))
      s!"Complex32 {name}, {lname}: csum differs from tensorSum"
  one (Layout.rowMajor _) (Layout.rowMajor _) "row/row"
  one (Layout.colMajor _) (Layout.rowMajor _) "col/row"
  one (Layout.rowMajor _) (Layout.colMajor _) "row/col"

/-- `caxpySelf` on `Complex32`: the low half of a tensor into its high half, and the high half into the low half,
against the entries computed with the arithmetic of `Complex32`. -/
def testSelf32 (h : Nat) : IO Unit := do
  let data := t32 (h + h) (c32 41)
  let a : Complex32 := ⟨0.37, -1.73⟩
  let lo : Layout h(h) h(h + h) := FinHTupleMap.contiguous1D 0 (by omega)
  let hi : Layout h(h) h(h + h) := FinHTupleMap.contiguous1D h (by omega)
  let up : Complex32^[h + h] := Tensor.ofFn fun i =>
    if i.val < h then data[i] else data[i] + a * (data.data.toArray[i.val - h]?).getD 0
  let down : Complex32^[h + h] := Tensor.ofFn fun i =>
    if i.val < h then data[i] + a * (data.data.toArray[i.val + h]?).getD 0 else data[i]
  check (same32 (caxpySelf a data lo hi (FinHTupleMap.Lemmas.injective_contiguous1D _ _)) up)
    s!"Complex32 {h}: caxpySelf (low into high) is not data[dst] + a * data[src]"
  check (same32 (caxpySelf a data hi lo (FinHTupleMap.Lemmas.injective_contiguous1D _ _)) down)
    s!"Complex32 {h}: caxpySelf (high into low) is not data[dst] + a * data[src]"

/-- `cger`, `cgemvNew`, `cgemv` on `Complex32`. -/
def testMat32 {rr rc : Rank} (rows : Shape rr) (cols : Shape rc) (name : String) : IO Unit := do
  let an := (rows.prod cols).numel
  let A := t32 an (c32 5)
  let x := t32 cols.numel (c32 11)
  let u := t32 rows.numel (c32 19)
  let y := t32 rows.numel (c32 23)
  let alpha : Complex32 := ⟨1.1, 0.7⟩
  let one (amap : Layout (rows.prod cols) h(an)) (ha : amap.Injective) (lname : String) : IO Unit := do
    check (same32 (cger alpha u (Layout.rowMajor _) x (Layout.colMajor _) A amap ha)
        (TensorRingOps.tensorGer alpha u (Layout.rowMajor _) x (Layout.colMajor _) A amap ha))
      s!"Complex32 {name}, {lname}: cger differs from tensorGer"
    for conjA in [false, true] do
      check (same32 (cgemvNew conjA alpha A amap x (Layout.colMajor _))
          (TensorRingOps.tensorGemvNew conjA alpha A amap x (Layout.colMajor _)))
        s!"Complex32 {name}, {lname}, conjA = {conjA}: cgemvNew differs from tensorGemvNew"
      for beta in [none, some (⟨-0.3, 2.1⟩ : Complex32)] do
        check (same32
            (cgemv conjA alpha beta A amap x (Layout.rowMajor _) y (Layout.colMajor _)
              (FinHTupleMap.Lemmas.bijective_colMajorMap _).1)
            (TensorRingOps.tensorGemv conjA alpha beta A amap x (Layout.rowMajor _) y (Layout.colMajor _)
              (FinHTupleMap.Lemmas.bijective_colMajorMap _).1))
          s!"Complex32 {name}, {lname}, conjA = {conjA}, beta = {beta.isSome}: cgemv differs from tensorGemv"
  one (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) "A row-major"
  one (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 "A column-major"

/-- `cgemmNew` and `cgemm` on `Complex32` for the four groups of axes: every pair of conjugation flags, the
row-major and the column-major layouts of the operands and of the destination, `beta` given or not. -/
def testGemm32 {rb ri rj rk : Rank} (bs : Shape rb) (is : Shape ri) (js : Shape rj) (ks : Shape rk)
    (name : String) : IO Unit := do
  let an := (bs.prod (is.prod ks)).numel
  let bn := (bs.prod (ks.prod js)).numel
  let cn := (bs.prod (is.prod js)).numel
  let A := t32 an (c32 5)
  let B := t32 bn (c32 61)
  let C := t32 cn (c32 97)
  let alpha : Complex32 := ⟨1.1, 0.7⟩
  let one (amap : Layout (bs.prod (is.prod ks)) h(an)) (bmap : Layout (bs.prod (ks.prod js)) h(bn))
      (cmap : Layout (bs.prod (is.prod js)) h(cn)) (hc : cmap.Injective) (lname : String) : IO Unit := do
    for conjA in [false, true] do
      for conjB in [false, true] do
        check (same32 (cgemmNew conjA conjB alpha A amap B bmap)
            (TensorRingOps.tensorGemmNew conjA conjB alpha A amap B bmap))
          s!"Complex32 {name}, {lname}, conj = {conjA} {conjB}: cgemmNew differs from tensorGemmNew"
        for beta in [none, some (⟨-0.3, 2.1⟩ : Complex32)] do
          check (same32 (cgemm conjA conjB alpha beta A amap B bmap C cmap hc)
              (TensorRingOps.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hc))
            s!"Complex32 {name}, {lname}, conj = {conjA} {conjB}, beta = {beta.isSome}: cgemm differs from tensorGemm"
  one (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    "row/row/row"
  one (Layout.colMajor _) (Layout.rowMajor _) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    "col/row/col"
  one (Layout.rowMajor _) (Layout.colMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    "row/col/row"

#eval testVec64 h(7) "7"
#eval testVec64 h(2, 3) "2 x 3"
#eval testVec32 h(5) "5"
#eval testVec32 h(3, 2) "3 x 2"
#eval testSelf64 5
#eval testSelf32 4
#eval testMat64 h(3) h(4) "3 x 4"
#eval testMat64 h(2, 2) h(3) "(2 x 2) x 3"
#eval testMat32 h(4) h(3) "4 x 3"
#eval testMat32 h(2) h(2, 2) "2 x (2 x 2)"
#eval testGemm64 h(2) h(3) h(4) h(2) "2 x (3 x 2) (2 x 4)"
#eval testGemm64 h(1) h(2, 2) h(3) h(2) "1 x ((2 x 2) x 2) (2 x 3)"
#eval testGemm32 h(2) h(2) h(3) h(3) "2 x (2 x 3) (3 x 3)"
#eval testGemm32 h(1, 2) h(2) h(2) h(1, 3) "(1 x 2) x (2 x (1 x 3)) ((1 x 3) x 2)"

/-! ### The axioms of the theorems, and the exact model -/

/--
info: 'NumLean.KernelLang.Ops.Lemmas.toVector_caxpySelf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.toVector_caxpySelf

/--
info: 'NumLean.KernelLang.Ops.Lemmas.toVector_cger' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.toVector_cger

/--
info: 'NumLean.KernelLang.Ops.Lemmas.getElem_cgemv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.getElem_cgemv

/--
info: 'NumLean.KernelLang.Ops.Lemmas.getElem_cgemm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.getElem_cgemm

/--
info: 'NumLean.KernelLang.Ops.Lemmas.cgemv_eq_tensorGemv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.cgemv_eq_tensorGemv

/--
info: 'NumLean.KernelLang.Ops.Lemmas.cgemm_eq_tensorGemm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.cgemm_eq_tensorGemm

/--
info: 'NumLean.KernelLang.Ops.Lemmas.cdot_eq_tensorDot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.cdot_eq_tensorDot

/--
info: 'NumLean.KernelLang.Ops.Lemmas.csum_eq_tensorSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.csum_eq_tensorSum

/-- Over `ℂ` on its storage `Array ℂ` (pairs in `Array ℝ`), the batched product is NumLean's `tensorGemm`. -/
example {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk} {an bn cn : Nat}
    (conjA conjB : Bool) (alpha : ℂ) (beta : Option ℂ) (A : ℂ^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : ℂ^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : ℂ^[cn])
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) :
    cgemm conjA conjB alpha beta A amap B bmap C cmap hc
      = TensorRingOps.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hc :=
  Ops.Lemmas.cgemm_eq_tensorGemm conjA conjB alpha beta A amap B bmap C cmap hc

/-- Over `ℂ`, the dot product is NumLean's `tensorDot`. -/
example {q : Rank} {shape : Shape q} {n m : Nat} (xs : ℂ^[n]) (xmap : Layout shape h(n)) (ys : ℂ^[m])
    (ymap : Layout shape h(m)) : cdot xs xmap ys ymap = TensorRingOps.tensorDot xs xmap ys ymap :=
  Ops.Lemmas.cdot_eq_tensorDot xs xmap ys ymap

/-- On `Complex64` the entries of the batched product are the left folds of the specification, in the float
model. -/
example {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk} {an bn : Nat}
    (conjA conjB : Bool) (alpha : Complex64) (A : Complex64^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Complex64^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (b : FinHTuple bs) (i : FinHTuple is)
    (j : FinHTuple js) :
    (cgemmNew conjA conjB alpha A amap B bmap)[IndexType.toFin (b.prod (i.prod j))]
      = cgemmEntry conjA conjB alpha A amap B bmap b i j :=
  Ops.Lemmas.getElem_cgemmNew conjA conjB alpha A amap B bmap b i j

end NumLean.Tests.KernelLang.Cx.Products
