module

public import NumLean.Kernel.Host.AxpySelf
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.Lib.AxpySelf
public import NumLean.Kernel.Ops.AxpySelf
public import Tests.Kernel.Host.AxpySelfGerUtil
public import Tests.Kernel.Host.Util

/-!
# `axpySelfD` and `gerD` with compiled launches against the interpreter

`runSelfGer`, at `Float32` and at `Float64`, every scalar bit for bit:

* `Host.Ops.axpySelfD` (one launch in place of the family `axpySelfN`) against `Ops.axpySelfR` (a gather and a
  launch) and `Ops.axpySelfD` through the interpreter, on: the two contiguous halves of a tensor; the entries at
  even and at odd positions (stride 2); two blocks of a row-major matrix (a layout of two axes that stay two
  axes); a shape of one entry and the empty shape; sizes that are not multiples of a vector width;

and `runSelfInPlace` (unsafe: it reads addresses): `Host.Ops.axpySelfD` of a tensor that nothing else holds stores
into its buffer, and of a tensor that is still held does not change it.

It is a compiled test with a `main` of its own: `Tests/Kernel/Host/run.sh Tests.Kernel.Host.AxpySelfGerRun`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean NumLean.Tensor

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- `axpySelfD` through one pair of layouts: the compiled launch against `Ops.axpySelfR` and `Ops.axpySelfD`
through the interpreter. -/
def selfOne (T : Tally) (X : PrecOps R) (F : Host.Family (fun r => (axpySelfN r).toKernel) R) {q : Rank}
    {shape : Shape q} {n : Nat} (name : String) (src dst : Layout shape h(n)) (hd : dst.Injective)
    (h : Disjoint src.range dst.range) : IO Unit := do
  let data : R^[n] := vec n (g X 91)
  let a : R := X.ofFloat (-0.6)
  let want := Ops.axpySelfR a data src dst hd
  same X s!"axpySelfD {name}, compiled against axpySelfR" (Host.Ops.axpySelfD F a data src dst hd h) want
  same X s!"axpySelfD {name}, interpreted against axpySelfR" (Ops.axpySelfD a data src dst hd h) want
  T.launches.modify (· + 1)

/-- `axpySelfD` at one precision. -/
def selfAll (T : Tally) (X : PrecOps R) (F : Host.Family (fun r => (axpySelfN r).toKernel) R) : IO Unit := do
  -- the two contiguous halves
  for n in [0, 1, 2, 3, 7, 8, 13, 16, 37, 64, 67, 300] do
    selfOne T X F s!"halves n = {n}" (Layout.contiguous1D (len := n) (n := 2 * n) 0 (by omega))
      (Layout.contiguous1D (len := n) (n := 2 * n) n (by omega))
      (FinHTupleMap.Lemmas.injective_contiguous1D n (by omega)) (SelfGer.halves_disjoint n)
    -- the second half into the first
    selfOne T X F s!"halves, backwards n = {n}" (Layout.contiguous1D (len := n) (n := 2 * n) n (by omega))
      (Layout.contiguous1D (len := n) (n := 2 * n) 0 (by omega))
      (FinHTupleMap.Lemmas.injective_contiguous1D 0 (by omega)) (SelfGer.halves_disjoint n).symm
  -- the entries at even positions into the entries at odd positions, and back
  for n in [0, 1, 2, 5, 8, 13, 33, 64, 131] do
    selfOne T X F s!"even into odd n = {n}" (FinHTupleMap.strided1D (len := n) (n := 2 * n + 1) 0 2 (by omega))
      (FinHTupleMap.strided1D (len := n) (n := 2 * n + 1) 1 2 (by omega))
      (FinHTupleMap.Lemmas.injective_strided1D 1 2 (by omega)) (SelfGer.evenOdd_disjoint n)
    selfOne T X F s!"odd into even n = {n}" (FinHTupleMap.strided1D (len := n) (n := 2 * n + 1) 1 2 (by omega))
      (FinHTupleMap.strided1D (len := n) (n := 2 * n + 1) 0 2 (by omega))
      (FinHTupleMap.Lemmas.injective_strided1D 0 2 (by omega)) (SelfGer.evenOdd_disjoint n).symm
  -- two blocks of a row-major matrix
  for (r, c) in [(1, 1), (2, 3), (3, 5), (4, 9), (5, 17)] do
    selfOne T X F s!"blocks {r} x {c}"
      (SelfGer.block (2 * r + 1) (c + 3) r c 0 1 (by omega) (by omega))
      (SelfGer.block (2 * r + 1) (c + 3) r c (r + 1) 2 (by omega) (by omega))
      (SelfGer.block_injective _ _ _ _ _ _ _ _) (SelfGer.blocks_disjoint _ _ _ _ _ _ _ _ _ _ _ _ (by omega))
    -- blocks of full rows: the two axes chain, the launch has one axis
    selfOne T X F s!"blocks of rows {r} x {c}"
      (SelfGer.block (2 * r) c r c 0 0 (by omega) (by omega))
      (SelfGer.block (2 * r) c r c r 0 (by omega) (by omega))
      (SelfGer.block_injective _ _ _ _ _ _ _ _) (SelfGer.blocks_disjoint _ _ _ _ _ _ _ _ _ _ _ _ (by omega))

end

/-- **`axpySelfD` in place**: a tensor that nothing else holds is stored into; a tensor that is still held is not
changed. -/
unsafe def runSelfInPlace : IO Unit := do
  -- a size that the compiler does not know: a tensor that is a constant of the program is held by the program
  let n := 1000 + (← IO.rand 0 0)
  let src : Layout h(n) h(2 * n) := Layout.contiguous1D 0 (by omega)
  let dst : Layout h(n) h(2 * n) := Layout.contiguous1D n (by omega)
  have hdst : dst.Injective := FinHTupleMap.Lemmas.injective_contiguous1D n (by omega)
  have hdis : Disjoint src.range dst.range := SelfGer.halves_disjoint n
  let d0 : Float64^[2 * n] := vec (2 * n) (g p64 92)
  let a : Float64 := 0.3
  let want := Ops.axpySelfR a d0 src dst hdst
  -- a tensor of its own (built from `d0` by another expression: the compiler shares equal expressions)
  let d : Float64^[2 * n] := Tensor.ofFn fun i => d0[i]
  let addr := ptrAddrUnsafe d.data
  let r := Host.Ops.axpySelfD axpySelfN.host64 a d src dst hdst hdis
  same p64 "axpySelfD in place, a tensor of its own" r want
  unless ptrAddrUnsafe r.data == addr do
    throw <| IO.userError "host backend test failed: axpySelfD of a tensor that nothing else holds made a copy"
  -- a tensor that is still held
  let d' : Float64^[2 * n] := Tensor.ofFn fun i => d0[i] + 0
  let addr' := ptrAddrUnsafe d'.data
  let r' := Host.Ops.axpySelfD axpySelfN.host64 a d' src dst hdst hdis
  same p64 "axpySelfD in place, a held tensor" r' want
  if ptrAddrUnsafe r'.data == addr' then
    throw <| IO.userError "host backend test failed: axpySelfD stored into a tensor that is still held"
  same p64 "axpySelfD in place, the held tensor afterwards" d' d0
  IO.println "host backend: axpySelfD stores into a tensor that nothing else holds, and copies one that is held"

/-- `axpySelfD` and `gerD` at both precisions. -/
def runSelfGer : IO Unit := do
  let T ← Tally.new
  selfAll T p32 axpySelfN.host32
  selfAll T p64 axpySelfN.host64
  IO.println s!"host backend: {← T.launches.get} compiled launches of axpySelfD agree with the interpreter (axpySelfR) bit for bit"

end NumLean.Tests.KernelLang.Host

/-- The tests of `axpySelfD` and `gerD`. -/
def main : IO Unit := do
  NumLean.Tests.KernelLang.Host.runSelfGer
  unsafe NumLean.Tests.KernelLang.Host.runSelfInPlace
