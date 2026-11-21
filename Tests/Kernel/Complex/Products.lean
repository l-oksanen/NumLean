module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Complex.Ops.Products
public meta import NumLean.Kernel.Complex.Ops.Products
public import Tests.Kernel.Complex.Util
public meta import Tests.Kernel.Complex.Util

/-!
# Complex products and reductions on host tensors

`caxpySelfR`, `cgerR`, `cgemvNewR`, `cgemvR`, `cgemmNewR`, `cgemmR`, `cdotR`, `csumR`
(`Complex/Ops/Products.lean`) run by the interpreter on host tensors of `Complex64` and `Complex32`, against
NumLean's `TensorRingOps` methods (the generic host instance, and at `Complex64` the native `dot`, `gemv`, `gemm`),
**bit for bit** on data that rounds: the kernels fold in the order of NumLean's specification and fuse nothing.
Every conjugation flag, `beta` given or not, row-major and column-major layouts, a batch.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Cx.Products

open NumLean.KernelLang NumLean.KernelLang.Ops NumLean NumLean.Tensor NumLean.Tests.KernelLang
  NumLean.Tests.KernelLang.Cx

/-- `caxpySelfR`, `cdotR`, `csumR` on `Complex64` for a shape. -/
def testVec64 {q : Rank} (shape : Shape q) (name : String) : IO Unit := do
  let n := shape.numel
  let xs := t64 n (c64 1)
  let ys := t64 n (c64 77)
  let a : Complex64 := ⟨0.37, -1.73⟩
  let one (xmap ymap : Layout shape h(n)) (lname : String) : IO Unit := do
    check (sameZ64 (cdotR xs xmap ys ymap) (TensorRingOps.tensorDot xs xmap ys ymap))
      s!"Complex64 {name}, {lname}: cdotR differs from tensorDot"
    check (sameZ64 (csumR xs xmap) (TensorRingOps.tensorSum xs xmap))
      s!"Complex64 {name}, {lname}: csumR differs from tensorSum"
  one (Layout.rowMajor _) (Layout.rowMajor _) "row/row"
  one (Layout.colMajor _) (Layout.rowMajor _) "col/row"
  one (Layout.rowMajor _) (Layout.colMajor _) "row/col"

/-- `cgerR`, `cgemvNewR`, `cgemvR` on `Complex64`. -/
def testMat64 {rr rc : Rank} (rows : Shape rr) (cols : Shape rc) (name : String) : IO Unit := do
  let an := (rows.prod cols).numel
  let A := t64 an (c64 5)
  let x := t64 cols.numel (c64 11)
  let u := t64 rows.numel (c64 19)
  let y := t64 rows.numel (c64 23)
  let alpha : Complex64 := ⟨1.1, 0.7⟩
  let one (amap : Layout (rows.prod cols) h(an)) (ha : amap.Injective) (lname : String) : IO Unit := do
    check (same64 (cgerR alpha u (Layout.rowMajor _) x (Layout.colMajor _) A amap ha)
        (TensorRingOps.tensorGer alpha u (Layout.rowMajor _) x (Layout.colMajor _) A amap ha))
      s!"Complex64 {name}, {lname}: cgerR differs from tensorGer"
    for conjA in [false, true] do
      check (same64 (cgemvNewR conjA alpha A amap x (Layout.colMajor _))
          (TensorRingOps.tensorGemvNew conjA alpha A amap x (Layout.colMajor _)))
        s!"Complex64 {name}, {lname}, conjA = {conjA}: cgemvNewR differs from tensorGemvNew"
      for beta in [none, some (⟨-0.3, 2.1⟩ : Complex64)] do
        check (same64
            (cgemvR conjA alpha beta A amap x (Layout.rowMajor _) y (Layout.colMajor _)
              (FinHTupleMap.Lemmas.bijective_colMajorMap _).1)
            (TensorRingOps.tensorGemv conjA alpha beta A amap x (Layout.rowMajor _) y (Layout.colMajor _)
              (FinHTupleMap.Lemmas.bijective_colMajorMap _).1))
          s!"Complex64 {name}, {lname}, conjA = {conjA}, beta = {beta.isSome}: cgemvR differs from tensorGemv"
  one (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) "A row-major"
  one (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 "A column-major"

#eval testVec64 h(7) "7"
#eval testVec64 h(2, 3) "2 x 3"
#eval testMat64 h(3) h(4) "3 x 4"
#eval testMat64 h(2, 2) h(3) "(2 x 2) x 3"

end NumLean.Tests.KernelLang.Cx.Products
