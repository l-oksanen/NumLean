/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public meta import Tests.IR.DispatchCheck

/-!
# IR checks of the `SparseVector.toDense`, `ofDense`, `axpy` and `add` bodies

`SparseVector.toDense` at `Float64` (its formula `Tensor.ofFn fun i => x[i]` is compiled as `toDenseImpl`, a call of
`SparseVector.Internal.toDense`, by `@[csimp]`) is the template of `Storage/Internal/IndexArray/WithStorage.lean`: the size rule, then one `withStorage`;
it dispatches once on the storage of the indices and runs the scatter kernel
in a copy specialised to that width: the family of the dispatch has no closure and no instance object,
and the scatter loops of the 32-bit and 64-bit branches read the packed words directly and do not box.

`SparseVector.ofDense` at `Float64` (its formula on `Pattern.filter` is compiled as `ofDenseImpl`, a call of
`SparseVector.Internal.ofDense`, by `@[csimp]`) has one size test (`CompactFit`: `nI`, `nX` and `nI * nX` against
`USize.size`, folded for a literal `nI`), the compaction kernel in a copy specialised to the entry type that `nI`
chooses, and the cold formula `ofDenseFormula` (`nospecialize`, called once). The family has no closure and no
instance object once its closed constants are left out: they hold the instance objects that the cold call is
passed. The compaction loop (`compactLoop`) counts with a `USize` and reads the entry at the `USize` offset `k * nX`;
it passes the hot-path preset but for the `Nat.shiftRight`/`Nat.mul` of `push` on its two output buffers (its output
count is not the counter, and `HasFlatRepr` has no `pushAt`) and the pair it returns at its exit.

`SparseVector.add` (`x + y`) at `Float64` on `Fin 100` (its formula is compiled as `addImpl`, a call of
`SparseVector.Internal.add`, by `@[csimp]`; `axpy` likewise as `axpyImpl`) chooses the 32-bit output (the literal `nI` folds the
choice away) and is the two-input form of the template: `checkNestedDispatch` asserts one size test per input
array, the formula `addFormula` once in each cold branch, and nine kernel copies, one per pair of storages,
whose merge loops read the packed words of both inputs at their widths, with no `box`. The loops pass the
hot-path preset with two exemptions: the `Nat.shiftRight`/`Nat.mul` of `Buffer.push` and `HasFlatRepr.push`
on the output buffers (the merge and compaction loops, `mergeLoop` and `compactLoop`, still push with `push`, because
their output count is not a loop variable, so `Buffer.pushAt` is not used there; the `Nat.mul` that
remain in a copy of `mergeLoop` are those of the pushes; the two entries of a two-sided position are read with
`HasFlatRepr.uget` at the `USize` offsets `i * nX` and `j * nX`),
and the pair that the loop returns once at its exit. The family has no closure and no instance object, and a two-sided entry is one `Float.add`.
-/

namespace NumLean.Tests.SparseVectorIR

open NumLean NumLean.CodegenCheck NumLean.Tests.DispatchCheck

/-- The tier-1 `toDense`, compiled as `toDenseImpl` (`@[csimp]`). -/
@[noinline] def toDenseProbe (x : SparseVector Float64 (Fin 100)) : Tensor Float64 (Fin 100) :=
  SparseVector.toDense x

/-- The tier-1 `ofDense`, compiled as `ofDenseImpl` (`@[csimp]`). -/
@[noinline] def ofDenseProbe (x : Tensor Float64 (Fin 100)) : SparseVector Float64 (Fin 100) :=
  SparseVector.ofDense x

/-- The tier-1 `axpy`, compiled as `axpyImpl` (`@[csimp]`). -/
@[noinline] def axpyProbe (a : Float64) (x : SparseVector Float64 (Fin 100))
    (y : Tensor Float64 (Fin 100)) : Tensor Float64 (Fin 100) :=
  x.axpy a y

/-- The tier-1 `x + y`, compiled as `addImpl` (`@[csimp]`). -/
@[noinline] def addProbe (x y : SparseVector Float64 (Fin 100)) : SparseVector Float64 (Fin 100) :=
  x + y

run_meta do
  assertIRLacks ``toDenseProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``toDenseProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.Bytes.uwriteFloat"] (family := true)
  checkDispatch ``toDenseProbe ``SparseVector.Internal.toDenseFormula
  assertIRLacks ``axpyProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``axpyProbe ["NumLean.Bytes.uwriteFloat", "Float.add"] (family := true)
  checkDispatch ``axpyProbe ``SparseVector.Internal.axpyFormula
  -- the family without its closed constants: those hold the instance objects that the cold call of
  -- `ofDenseFormula` (`nospecialize`) is passed, which are partial applications built once
  let ds ← irDeclsOfFamily ``ofDenseProbe (boxed := false) (closed := false)
  for d in ds do
    let text := toString (Lean.format d)
    for needle in ["app ", "pap ", "IndexInteger.mk"] do
      if containsStr text needle then
        Lean.throwError "{d.name} mentions `{needle}`:\n{text}"
  assertIRHas ``ofDenseProbe ["compactLoop", "ofDenseFormula"] (family := true)
  -- the compaction loop: a `USize` counter and `USize` offsets, so no `Nat` comparison or addition and no
  -- conversion from `Nat`; the one exemption is the `Nat.shiftRight`/`Nat.mul` of `push` on the two output
  -- buffers, and the pair that the loop returns once, at its exit
  let compact := ds.filter fun d =>
    containsStr d.name.toString ".spec_" && containsStr d.name.toString "compactLoop._at_"
  unless compact.size ≥ 1 do
    Lean.throwError "ofDenseProbe: expected a specialised copy of `compactLoop`, found {ds.map (·.name)}"
  for d in compact do
    assertHotPath d.name (allow := ["Nat.shiftRight", "Nat.mul", "ctor_0[Prod.mk]"]) (family := false)
    assertIRLacks d.name ["box ", "unbox ", "Nat.decLt", "Nat.add", "USize.ofNat", "UInt32.ofNat"]
  assertIRLacks ``addProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``addProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64", "Array.uget",
    "Float.add"] (family := true)
  -- the exemptions of the merge loops: `Nat.shiftRight`/`Nat.mul` of `Buffer.push` and `HasFlatRepr.push`
  -- (the byte size of the output buffers), and the pair of the output store and values that the
  -- loop returns once, at its exit; `mergeLoop` and `compactLoop` keep `push` (their count is not at hand).
  -- The reads of the two-sided position are `HasFlatRepr.uget` at `USize` offsets: no `Nat.mul` of theirs
  checkNestedDispatch ``addProbe ``SparseVector.Internal.addFormula
    (allow := ["Nat.shiftRight", "Nat.mul", "ctor_0[Prod.mk]"])

@[noinline] def cscToDenseProbe (A : CscMatrix Float64 (Fin 9) (Fin 7)) : Tensor Float64 (Fin 9 × Fin 7) :=
  SparseMatrix.toDense A

run_meta do
  assertIRLacks ``cscToDenseProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  checkDispatchLoops ``cscToDenseProbe coldSize (some ``SparseMatrix.Internal.toDenseFormula)
  checkDispatchShape ``cscToDenseProbe ``SparseMatrix.Internal.toDenseFormula
    (sizeCalls := [Lean.Name.str ``CompressedPattern.Internal.linearCompiled "_redArg"])

/-- The tier-1 `SparseMatrix.toDense` by rows: the same kernel as by columns, with the strides `(nJ, 1)`. -/
@[noinline] def csrToDenseProbe (A : CsrMatrix Float64 (Fin 9) (Fin 7)) : Tensor Float64 (Fin 9 × Fin 7) :=
  SparseMatrix.toDense A

run_meta do
  assertIRLacks ``csrToDenseProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  checkDispatchLoops ``csrToDenseProbe coldSize (some ``SparseMatrix.Internal.toDenseFormula)
  checkDispatchShape ``csrToDenseProbe ``SparseMatrix.Internal.toDenseFormula
    (sizeCalls := [Lean.Name.str ``CompressedPattern.Internal.linearCompiled "_redArg"])

end NumLean.Tests.SparseVectorIR
