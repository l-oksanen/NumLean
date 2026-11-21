module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util

/-!
# The matrix-vector product and the dot product through NumLean's layouts of any rank: on host tensors, and the axioms

The definitions and the theorems are in `NumLean/Kernel/Ops/Gemv.lean` and `GemvLemmas.lean`. What is left here:
the axioms of the equalities with NumLean's `tensorGemv` and `tensorDot`, and `gemvR` and `dotR` on host tensors
(the interpreter) against them on data where the arithmetic is exact, bit for bit. The device half of the source
test is in NumLeanOpenCL's tests.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.GemvRank

open NumLean.KernelLang NumLean.KernelLang.Ops NumLean.KernelLang.Ops.Lemmas NumLean NumLean.Tensor
  NumLean.Tests.KernelLang

/--
info: 'NumLean.KernelLang.Ops.Lemmas.gemvR_eq_tensorGemv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.gemvR_eq_tensorGemv

/--
info: 'NumLean.KernelLang.Ops.Lemmas.dotR_eq_tensorDot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.dotR_eq_tensorDot

/-! ### On host tensors -/

/-- `gemvR` and `dotR` for two shapes with row- and column-major layouts, on data where the arithmetic is exact:
the semantics on the host against NumLean's `tensorGemv` and `tensorDot`, bit for bit. -/
def testShapes {rr rc : Rank} (rows : Shape rr) (cols : Shape rc) (name : String) : IO Unit := do
  let xn := cols.numel
  let yn := rows.numel
  let an := (rows.prod cols).numel
  let xe : Float32^[xn] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 7 + 3) % 13) - 6
  let ye : Float32^[yn] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 5 + 1) % 11) - 5
  let Ae : Float32^[an] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 3 + 2) % 7) - 3
  let Be : Float32^[an] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 11 + 4) % 9) - 4
  let one (amap : Layout (rows.prod cols) h(an)) (xmap : Layout cols h(xn)) (ymap : Layout rows h(yn))
      (hy : ymap.Injective) (beta : Option Float32) (lname : String) : IO Unit := do
    let alpha : Float32 := 2
    let zr : Float32^[rows.numel] := Tensor.ofFn fun _ => 0
    let host := gemvR alpha beta Ae amap xe xmap ye ymap hy zr
    let nl : Float32^[yn] := TensorRingOps.tensorGemv false alpha beta Ae amap xe xmap ye ymap hy
    check (mism32 host.data.toArray nl.data.toArray == 0)
      s!"GemvRank: {name}, {lname}: gemvR differs from NumLean's tensorGemv"
  one (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) none
    "row-major, no beta"
  one (Layout.colMajor _) (Layout.colMajor _) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    (some 3) "column-major, beta"
  -- the dot product of two tensors over `rows x cols`
  for G in [1, 3] do
    let z : Float32^[G] := Tensor.ofFn fun _ => 0
    let z1 : Float32^[1] := Tensor.ofFn fun _ => 0
    let amap : Layout (rows.prod cols) h(an) := Layout.colMajor _
    let bmap : Layout (rows.prod cols) h(an) := Layout.rowMajor _
    let host : Float32 := (dotR G Ae amap Be bmap z z1).data.toArray[0]!
    let nl : Float32 := TensorRingOps.tensorDot Ae amap Be bmap
    check (host.toBits == nl.toBits)
      s!"GemvRank: {name}, dot, G = {G}: {host} (semantics), {nl} (NumLean's tensorDot)"

def run : IO Unit := do
  testShapes h(5) h(7) "5 x 7"
  testShapes h(1) h(1) "1 x 1"
  testShapes h(3, 4) h(5, 2) "(3, 4) x (5, 2)"

#eval run

end NumLean.Tests.KernelLang.GemvRank
