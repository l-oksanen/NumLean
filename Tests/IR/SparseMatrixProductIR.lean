module

public import NumLean.Sparse
public import NumLean.Meta.CodegenCheck
public import NumLean
public meta import NumLean.Meta.CodegenCheck
public meta import Tests.IR.DispatchCheck

/-!
# IR checks of the row kernel of the products

`CompressedLayout.Internal.segmentProduct` at `Float64` is the two-input form of the template: two nested
`withStorage` on the storages of the pointers and the indices, each function only applying a named
`@[specialize]` definition (`segmentProductInner`, then `segmentProductArray`). The family has no closure and
no instance object, the 32-bit and 64-bit stores are read as packed words, and the loop multiplies and adds
unboxed floats. `checkNestedDispatch` asserts the shape (one size test per array, the formula
`segmentProductFormula` once in each cold branch, nine kernel copies); the size `nOuter + 1` of the pointers is
computed by `Nat.add`, which the probe allows (`nOuter` is a variable, so that both size tests run). The inner
loop (`segmentDotLoop`, one copy per storage of the indices) passes the hot-path preset with nothing exempted:
no `Nat` operation, no boxing, no allocation; so does the loop over the segments (`segmentProductLoop`)
where the pointers are packed words: the pointer reads and the in-place write of `out[o]`.

The second probe calls the tier-1 `CsrMatrix.matVecMul`, which is `@[inline]` and so specialised at `Float64`
into the caller: its family is that of the first probe, which is what an importer of the generic operation
gets.

The scatter kernel (`scatterProduct`, below) and the two kernels of the products with a dense matrix
(`rowMatrix`, `scatterMatrix`, the end of the file) are checked the same way.
-/

namespace NumLean.Tests.SparseMatrixProductIR

open NumLean NumLean.CodegenCheck NumLean.Tests.DispatchCheck

@[noinline] def segmentProductProbe {nOuter nInner : Nat} (L : CompressedLayout Float64 nOuter nInner)
    (x : Tensor Float64 (Fin nInner)) : Tensor Float64 (Fin nOuter) :=
  CompressedLayout.Internal.segmentProduct L x

/-- The specialised copies of the inner loop in the family of `decl`. -/
meta def innerLoopsOf (decl : Lean.Name) : Lean.CoreM (Array Lean.IR.Decl) := do
  let ds ← irDeclsOfFamily decl (boxed := false) (closed := false)
  return ds.filter fun d =>
    containsStr d.name.toString ".spec_" && containsStr d.name.toString "segmentDotLoop"

run_meta do
  assertIRLacks ``segmentProductProbe ["app ", "pap ", "IndexInteger.mk"] (family := true)
    (boxed := false)
  assertIRHas ``segmentProductProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.CompressedLayout.Internal.segmentProductLoop",
    "NumLean.CompressedLayout.Internal.segmentDotLoop", "NumLean.Bytes.ureadFloat", "Float.add",
    "Float.mul"]
    (family := true)
  let loops ← innerLoopsOf ``segmentProductProbe
  let text (d : Lean.IR.Decl) : String := toString (Lean.format d)
  let loops32 := loops.filter fun d => containsStr (text d) "ureadUInt32"
  let loops64 := loops.filter fun d => containsStr (text d) "ureadUInt64"
  unless loops32.size ≥ 1 && loops64.size ≥ 1 do
    throwError "segmentProductProbe: expected an inner loop per packed width, found {loops.map (·.name)}"
  for d in loops32 ++ loops64 do
    assertHotPath d.name (family := false)
    assertIRLacks d.name ["box ", "unbox ", "Nat."]
  -- the loop over the segments: the pointer reads and the in-place write of `out[o]`, no `Nat`
  let outer ← irDeclsOfFamily ``segmentProductProbe (boxed := false) (closed := false)
  let outer := outer.filter fun d =>
    containsStr d.name.toString ".spec_" && containsStr d.name.toString "segmentProductLoop._at_" &&
      !containsStr d.name.toString "segmentDotLoop"
  let outerPacked := outer.filter fun d =>
    containsStr (text d) "ureadUInt32" || containsStr (text d) "ureadUInt64"
  unless outerPacked.size ≥ 2 do
    throwError m!"segmentProductProbe: expected the loop over the segments per packed width, " ++
      m!"found {outer.map (·.name)}"
  for d in outerPacked do
    assertHotPath d.name (family := false)
    assertIRLacks d.name ["box ", "unbox ", "Nat."]
  checkNestedDispatch ``segmentProductProbe ``CompressedLayout.Internal.segmentProductFormula

/-- The tier-1 operation: the generic definition is specialised at `Float64` in the caller. -/
@[noinline] def matVecMulTier1Probe {nOuter nInner : Nat}
    (A : CsrMatrix Float64 (Fin nOuter) (Fin nInner)) (x : Tensor Float64 (Fin nInner)) :
    Tensor Float64 (Fin nOuter) :=
  A.matVecMul x

run_meta do
  assertIRLacks ``matVecMulTier1Probe ["app ", "pap ", "IndexInteger.mk"] (family := true)
    (boxed := false)
  -- the specialisation cache shares the copies with `segmentProductProbe`, which belong to its family: the
  -- importer's dispatch is the same nested dispatch, and the nine kernels it calls reach the specialised
  -- loops, which read the packed words and the `Float64` entries, unboxed
  checkNestedDispatch ``matVecMulTier1Probe ``CompressedLayout.Internal.segmentProductFormula
  let mut text := ""
  let mut loops : Array Lean.Name := #[]
  for inner in ← storageCallees ``matVecMulTier1Probe do
    for kernel in ← storageCallees inner do
      for d in ← reachableSpecs kernel do
        unless loops.contains d do
          loops := loops.push d
          text := text ++ (← irOf d)
  for needle in ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
      "NumLean.CompressedLayout.Internal.segmentProductLoop",
      "NumLean.CompressedLayout.Internal.segmentDotLoop", "NumLean.Bytes.ureadFloat", "Float.add",
      "Float.mul"] do
    unless containsStr text needle do
      throwError "matVecMulTier1Probe: the kernels do not reach `{needle}`:\n{text}"

/-! ## The scatter kernel

`CompressedLayout.Internal.scatterProduct` at `Float64`: the same nested dispatch (`scatterProductInner`, then
`scatterProductArray`), no closure and no instance object in the family, the 32-bit and 64-bit stores read as
packed words; `checkNestedDispatch` asserts the shape against `scatterProductFormula`. The kernel is the segment walk
(`CompressedPattern.Internal.segmentWalk`, `Tensor/Internal/Compressed/SegmentLoop.lean`) with the step
`scatterProductStep`. Its inner loop (`segmentWalkSegment`, one copy per storage of the indices) reads
`out[idx[k]]` and writes it back in place (`ureadFloat`, `uwriteFloat`) with an unboxed multiply and add, and
passes the hot-path preset with nothing exempted: no `Nat` operation, no boxing, no allocation; so does the
loop over the segments (`segmentWalk`) where the pointers are packed words, which reads the scale `x[o]` once
per segment.
The second probe calls the tier-1 `CscMatrix.matVecMul`, which is `@[inline]`, as for the row kernel. -/

@[noinline] def scatterProductProbe {nOuter nInner : Nat} (L : CompressedLayout Float64 nOuter nInner)
    (x : Tensor Float64 (Fin nOuter)) : Tensor Float64 (Fin nInner) :=
  CompressedLayout.Internal.scatterProduct L x

run_meta do
  assertIRLacks ``scatterProductProbe ["app ", "pap ", "IndexInteger.mk"] (family := true)
    (boxed := false)
  assertIRHas ``scatterProductProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.CompressedPattern.Internal.segmentWalk",
    "NumLean.CompressedPattern.Internal.segmentWalkSegment", "NumLean.Bytes.ureadFloat",
    "NumLean.Bytes.uwriteFloat", "Float.add", "Float.mul"]
    (family := true)
  checkNestedDispatch ``scatterProductProbe ``CompressedLayout.Internal.scatterProductFormula
  let text (d : Lean.IR.Decl) : String := toString (Lean.format d)
  let family ← irDeclsOfFamily ``scatterProductProbe (boxed := false) (closed := false)
  let packed (d : Lean.IR.Decl) : Bool :=
    containsStr (text d) "ureadUInt32" || containsStr (text d) "ureadUInt64"
  -- the inner loop, per packed width of the indices
  let inner := family.filter fun d =>
    containsStr d.name.toString ".spec_" && containsStr d.name.toString "segmentWalkSegment"
  let inner32 := inner.filter fun d => containsStr (text d) "ureadUInt32"
  let inner64 := inner.filter fun d => containsStr (text d) "ureadUInt64"
  unless inner32.size ≥ 1 && inner64.size ≥ 1 do
    throwError "scatterProductProbe: expected an inner loop per packed width, found {inner.map (·.name)}"
  for d in inner32 ++ inner64 do
    assertHotPath d.name (family := false)
    assertIRLacks d.name ["box ", "unbox ", "Nat."]
  -- the loop over the segments, where the pointers are packed words
  let outer := family.filter fun d =>
    containsStr d.name.toString ".spec_" && containsStr d.name.toString "segmentWalk._at_" &&
      !containsStr d.name.toString "segmentWalkSegment" && packed d
  unless outer.size ≥ 2 do
    throwError m!"scatterProductProbe: expected the loop over the segments per packed width, " ++
      m!"found {outer.map (·.name)}"
  for d in outer do
    assertHotPath d.name (family := false)
    assertIRLacks d.name ["box ", "unbox ", "Nat."]

/-- The tier-1 operation: the generic definition is specialised at `Float64` in the caller. -/
@[noinline] def scatterTier1Probe {nOuter nInner : Nat}
    (A : CscMatrix Float64 (Fin nInner) (Fin nOuter)) (x : Tensor Float64 (Fin nOuter)) :
    Tensor Float64 (Fin nInner) :=
  A.matVecMul x

run_meta do
  assertIRLacks ``scatterTier1Probe ["app ", "pap ", "IndexInteger.mk"] (family := true)
    (boxed := false)
  checkNestedDispatch ``scatterTier1Probe ``CompressedLayout.Internal.scatterProductFormula
  let mut text := ""
  let mut seen : Array Lean.Name := #[]
  for inner in ← storageCallees ``scatterTier1Probe do
    for kernel in ← storageCallees inner do
      for d in ← reachableSpecs kernel do
        unless seen.contains d do
          seen := seen.push d
          text := text ++ (← irOf d)
  for needle in ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
      "NumLean.CompressedPattern.Internal.segmentWalk",
      "NumLean.CompressedPattern.Internal.segmentWalkSegment", "NumLean.Bytes.ureadFloat",
      "NumLean.Bytes.uwriteFloat", "Float.add", "Float.mul"] do
    unless containsStr text needle do
      throwError "scatterTier1Probe: the kernels do not reach `{needle}`:\n{text}"

/-! ## The kernels of the products with a dense matrix

`CompressedLayout.Internal.rowMatrix` and `scatterMatrix` at `Float64` with `nL = 3`: the same nested
dispatch, asserted by `checkNestedDispatch` against `rowMatrixFormula` and `scatterMatrixFormula` (the
sizes `nOuter`, `nInner` are variables, so that both size tests run), no closure and no instance object in
the family, the 32-bit and 64-bit stores read as packed words, the unboxed floats
read and written in place (`ureadFloat`, `uwriteFloat`). Both kernels are the segment walk
(`CompressedPattern.Internal.segmentWalk`) with the steps `rowMatrixStep` and `scatterMatrixStep`. The loop
over the stored positions of a segment (`segmentWalkSegment`, one copy per storage of the indices) and the loop
over the segments (`segmentWalk`, one copy per storage of the pointers) pass the hot-path preset with
nothing exempted: no `Nat` operation, no boxing, no allocation; so does the innermost loop over the `nL`
entries of a row, `addScaledBlock.loop`. -/

@[noinline] def rowMatrixProbe {nOuter nInner : Nat} (L : CompressedLayout Float64 nOuter nInner)
    (B : Tensor Float64 (Fin (nInner * 3))) : Tensor Float64 (Fin (nOuter * 3)) :=
  CompressedLayout.Internal.rowMatrix L B

@[noinline] def scatterMatrixProbe {nOuter nInner : Nat} (L : CompressedLayout Float64 nOuter nInner)
    (B : Tensor Float64 (Fin (nOuter * 3))) : Tensor Float64 (Fin (nInner * 3)) :=
  CompressedLayout.Internal.scatterMatrix L B

/-- The checks of one matrix kernel: `probe` is the probe, `axpy` the name of the loop over the stored
positions of a segment (`segmentWalkSegment`), `outer` the name of the loop over the segments
(`segmentWalk`), `formula` the cold formula of the dispatch. -/
meta def checkMatrixKernel (probe axpy outer formula : Lean.Name) : Lean.CoreM Unit := do
  checkNestedDispatch probe formula
  assertIRLacks probe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas probe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64", axpy.toString,
    outer.toString, "NumLean.Bytes.ureadFloat"]
    (family := true)
  let text (d : Lean.IR.Decl) : String := toString (Lean.format d)
  let family ← irDeclsOfFamily probe (boxed := false) (closed := false)
  let packed (d : Lean.IR.Decl) : Bool :=
    containsStr (text d) "ureadUInt32" || containsStr (text d) "ureadUInt64"
  let spec (d : Lean.IR.Decl) (name : Lean.Name) : Bool :=
    containsStr d.name.toString ".spec_" && containsStr d.name.toString name.toString
  -- the loop over the stored positions of a segment, per packed width of the indices
  let inner := family.filter fun d => spec d axpy && packed d
  unless (inner.filter fun d => containsStr (text d) "ureadUInt32").size ≥ 1 &&
      (inner.filter fun d => containsStr (text d) "ureadUInt64").size ≥ 1 do
    throwError "{probe}: expected a loop over the stored positions per packed width, found {inner.map (·.name)}"
  -- the loop over the segments, where the pointers are packed words
  let segments := family.filter fun d =>
    spec d outer && !containsStr d.name.toString axpy.toString && packed d
  unless segments.size ≥ 2 do
    throwError "{probe}: expected the loop over the segments per packed width, found {segments.map (·.name)}"
  for d in inner ++ segments do
    assertHotPath d.name (family := false)
    assertIRLacks d.name ["box ", "unbox ", "Nat."]

/-- The innermost loop over the entries of a row, `addScaledBlock.loop`, in the families of the two probes:
the compiler shares one specialised copy between them, which belongs to the family of the probe that is
compiled first, so it is checked in the union. -/
meta def checkBlockLoop (probes : List Lean.Name) : Lean.CoreM Unit := do
  let mut block : Array Lean.IR.Decl := #[]
  for probe in probes do
    let family ← irDeclsOfFamily probe (boxed := false) (closed := false)
    block := block ++ family.filter fun d =>
      containsStr d.name.toString ".spec_" &&
        containsStr d.name.toString "NumLean.CompressedLayout.Internal.addScaledBlock.loop" &&
        containsStr d.name.toString "_redArg" && !block.any (·.name == d.name)
  unless block.size ≥ 1 do
    throwError "expected the loop over the entries of a row (`addScaledBlock.loop`) in the families of {probes}"
  let text (d : Lean.IR.Decl) : String := toString (Lean.format d)
  for d in block do
    for needle in ["NumLean.Bytes.ureadFloat", "NumLean.Bytes.uwriteFloat", "Float.add", "Float.mul"] do
      unless containsStr (text d) needle do
        throwError "{d.name}: the loop over the entries of a row lacks `{needle}`"
    assertHotPath d.name (family := false)
    assertIRLacks d.name ["box ", "unbox ", "Nat."]

run_meta do
  checkMatrixKernel ``rowMatrixProbe `NumLean.CompressedPattern.Internal.segmentWalkSegment
    `NumLean.CompressedPattern.Internal.segmentWalk ``CompressedLayout.Internal.rowMatrixFormula
  checkMatrixKernel ``scatterMatrixProbe `NumLean.CompressedPattern.Internal.segmentWalkSegment
    `NumLean.CompressedPattern.Internal.segmentWalk
    ``CompressedLayout.Internal.scatterMatrixFormula
  checkBlockLoop [``rowMatrixProbe, ``scatterMatrixProbe]

/-! ## The other tier-1 products

`vecMatMul` and `matMul` of both formats, compiled through their `…Impl` (`@[csimp]`): the family has no
closure and no instance object, and the dispatch is the nested dispatch of the layout kernel that the probe
above checks (the specialised loops are shared with it). -/

@[noinline] def csrVecMatMulTier1Probe {nOuter nInner : Nat}
    (x : Tensor Float64 (Fin nOuter)) (A : CsrMatrix Float64 (Fin nOuter) (Fin nInner)) :
    Tensor Float64 (Fin nInner) :=
  x *ᵥ A

@[noinline] def cscVecMatMulTier1Probe {nOuter nInner : Nat}
    (x : Tensor Float64 (Fin nInner)) (A : CscMatrix Float64 (Fin nInner) (Fin nOuter)) :
    Tensor Float64 (Fin nOuter) :=
  x *ᵥ A

@[noinline] def csrMatMulTier1Probe {nOuter nInner : Nat}
    (A : CsrMatrix Float64 (Fin nOuter) (Fin nInner)) (B : Tensor Float64 (Fin nInner × Fin 3)) :
    Tensor Float64 (Fin nOuter × Fin 3) :=
  A *ᵥ B

@[noinline] def cscMatMulTier1Probe {nOuter nInner : Nat}
    (A : CscMatrix Float64 (Fin nInner) (Fin nOuter)) (B : Tensor Float64 (Fin nOuter × Fin 3)) :
    Tensor Float64 (Fin nInner × Fin 3) :=
  A *ᵥ B

run_meta do
  for (probe, formula) in [(``csrVecMatMulTier1Probe, ``CompressedLayout.Internal.scatterProductFormula),
      (``cscVecMatMulTier1Probe, ``CompressedLayout.Internal.segmentProductFormula),
      (``csrMatMulTier1Probe, ``CompressedLayout.Internal.rowMatrixFormula),
      (``cscMatMulTier1Probe, ``CompressedLayout.Internal.scatterMatrixFormula)] do
    assertIRLacks probe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
    checkNestedDispatch probe formula

end NumLean.Tests.SparseMatrixProductIR
