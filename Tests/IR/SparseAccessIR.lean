module

public import NumLean.Sparse
public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck

/-!
# IR of the reads of stored entries of the sparse formats

The reads of one stored entry (`IndexArray` entries, the pointers and indices of `CsrMatrix`, `CscMatrix` and
`CooTensor`, the segment bounds, the values) and the kernels that use a stored entry as a position in a dense
tensor (the gathers, the products, the scatters), at `Float64` and `Fin` indices, checked on the final IR of this
module (`NumLean.CodegenCheck`). Every probe is `@[noinline]` and takes its arrays borrowed (`@&`).

The width of the indices is a run-time tag of the storage (`IndexArray.Storage`: `u32`, `u64`, `nat`), so one probe
covers the 32-bit and the 64-bit storage: its IR is one `case` on the storage with a branch per width, and the
assertions are on the whole family.

* (a) **Entries as values** (`x[i] : Nat`): `x[i]` of an `IndexArray`, `A.pointers[o]` and `A.indices[k]` of a
  `CsrMatrix` and a `CscMatrix`, `x.indices[k]` of a `CooTensor`. One `case`, then at 32 and 64 bit
  `Bytes.unboxIndex` of the `Fin` (the offset as a `USize`), one shift, `ureadUInt32`/`ureadUInt64`, and the `Nat`
  of the word, `UInt32.toNat`/`UInt64.toNat`. These are the only probes where `UInt64.toNat` is allowed: they
  return the entry as a `Nat` (whose 64-bit conversion has a big-number branch in C above `2 ^ 63`). The `nat`
  branch reads `Array.getInternalBorrowed` and `inc`s the entry. Hot-path preset with nothing exempted, no
  `Nat.` call, no `Option.some`.
* (b) **Entries as positions** (`IndexArray.Internal.uentry : USize`): the read of an entry at a `USize`
  position, to a `USize`, on an `IndexArray`, on the pointers and indices, and the segment bounds
  `CompressedPattern.Internal.ustart`/`ustop` of a CSR and a CSC matrix. At 32 and 64 bit it is one shift, the
  word read and `UInt32.toUSize`/`UInt64.toUSize`; `ustop` forms the position `o + 1` by one `USize.add`. No
  `UInt32.toNat`, no `UInt64.toNat`, no `USize.toNat`, no `Nat.` call, no `Option.some`, and the hot-path preset
  with nothing exempted. The `nat` branch reads `Array.ugetBorrowed` and truncates by `USize.ofNat`, which the
  preset does not flag (a call in the namespace `USize`); it is the only branch that forms a `Nat`.
* (c) **Values** (`A.values[k]`, `x.values[k]`): `Tensor.getImpl` at `Fin`, one `ureadFloat` at a `USize`
  offset; no `Nat.` call, no dispatch.
* (d) **Kernels that use a stored entry as a position**: `Tensor.gatherAt`, `IndexArray.gather`, the scalar,
  dense-matrix and block products in both forms, the diagonal, the symmetry fold, the `toDense` of a `CooTensor`
  and of a `SparseVector`, and `SparseVector.axpy`. Each kernel reads the stored word and converts it with
  `UInt32.toUSize`/`UInt64.toUSize` (`IndexInteger.toUSize`). No declaration of the family other than the cold
  formula (a declaration whose name contains `Formula`, which reads the entries as `Nat`s by definition) has
  `UInt32.toNat` or `UInt64.toNat`. The family is asserted to contain the 64-bit kernel (`ureadUInt64`), so the
  check is not vacuous. The other properties of these kernels (dispatch shape, loops on the hot path) are those of
  their own IR tests (`GatherIR`, `SparseMatrixProductIR`, `BlockMatrixProductIR`, `SparseMatrixDiagonalIR`,
  `SparseMatrixSymmetryIR`, `CooTensorIR`, `SparseVectorIR`).

The search of `A[i, j]` and `v[i]` is not checked here.
-/

namespace NumLean.Tests.SparseAccessIR

open NumLean NumLean.CodegenCheck

/-! The names are chosen so that none is a substring of another: the family of a declaration is found by
name. -/

/-! ### (a) Entries as values -/

/-- `x[i]` of an `IndexArray`. -/
@[noinline] def idxArrayEntry {n : Nat} (x : @& IndexArray n) (i : Fin n) : Nat := x[i]

/-- `A.pointers[o]` of a CSR matrix. -/
@[noinline] def csrPointerEntry {m n : Nat} (A : @& CsrMatrix Float64 (Fin m) (Fin n)) (o : Fin (m + 1)) :
    Nat :=
  A.pointers[o]

/-- `A.indices[k]` of a CSR matrix. -/
@[noinline] def csrIndexEntry {m n : Nat} (A : @& CsrMatrix Float64 (Fin m) (Fin n)) (k : Fin A.nnz) : Nat :=
  A.indices[k]

/-- `A.pointers[o]` of a CSC matrix. -/
@[noinline] def cscPointerEntry {m n : Nat} (A : @& CscMatrix Float64 (Fin m) (Fin n)) (o : Fin (n + 1)) :
    Nat :=
  A.pointers[o]

/-- `A.indices[k]` of a CSC matrix. -/
@[noinline] def cscIndexEntry {m n : Nat} (A : @& CscMatrix Float64 (Fin m) (Fin n)) (k : Fin A.nnz) : Nat :=
  A.indices[k]

/-- `x.indices[k]` of a `CooTensor`. -/
@[noinline] def cooIndexEntry {n : Nat} (x : @& CooTensor Float64 (Fin n)) (k : Fin x.nnz) : Nat :=
  x.indices[k]

/-- The probes of (a). -/
meta def valueProbes : List Lean.Name :=
  [``idxArrayEntry, ``csrPointerEntry, ``csrIndexEntry, ``cscPointerEntry, ``cscIndexEntry, ``cooIndexEntry]

run_meta do
  for d in valueProbes do
    assertHotPath d
    assertIRHas d ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64", "UInt32.toNat", "UInt64.toNat"]
      (family := true)
    assertIRLacks d ["Nat.", "Option.some", "app ", "pap "] (family := true) (boxed := false)

/-! ### (b) Entries as positions -/

/-- `IndexArray.Internal.uentry`: entry `i` as a `USize`. -/
@[noinline] def idxArrayWord {n : Nat} (x : @& IndexArray n) (i : USize) (hi : i.toNat < n) : USize :=
  IndexArray.Internal.uentry x i hi

/-- The pointer `o` of a CSR matrix as a `USize`. -/
@[noinline] def csrPointerWord {m n : Nat} (A : @& CsrMatrix Float64 (Fin m) (Fin n)) (o : USize)
    (ho : o.toNat < m + 1) : USize :=
  IndexArray.Internal.uentry A.pointers o ho

/-- The column index `k` of a CSR matrix as a `USize`. -/
@[noinline] def csrIndexWord {m n : Nat} (A : @& CsrMatrix Float64 (Fin m) (Fin n)) (k : USize)
    (hk : k.toNat < A.nnz) : USize :=
  IndexArray.Internal.uentry A.indices k hk

/-- The position `k` of a `CooTensor` as a `USize`. -/
@[noinline] def cooIndexWord {n : Nat} (x : @& CooTensor Float64 (Fin n)) (k : USize) (hk : k.toNat < x.nnz) :
    USize :=
  IndexArray.Internal.uentry x.indices k hk

/-- The start of the row `o` of a CSR matrix. -/
@[noinline] def csrStartWord {m n : Nat} (A : @& CsrMatrix Float64 (Fin m) (Fin n)) (o : USize)
    (ho : o.toNat < m) : USize :=
  CompressedPattern.Internal.ustart A.pattern o ho

/-- The end of the row `o` of a CSR matrix. -/
@[noinline] def csrStopWord {m n : Nat} (A : @& CsrMatrix Float64 (Fin m) (Fin n)) (o : USize)
    (ho : o.toNat < m) : USize :=
  CompressedPattern.Internal.ustop A.pattern o ho

/-- The start of the column `o` of a CSC matrix. -/
@[noinline] def cscStartWord {m n : Nat} (A : @& CscMatrix Float64 (Fin m) (Fin n)) (o : USize)
    (ho : o.toNat < n) : USize :=
  CompressedPattern.Internal.ustart A.pattern o ho

/-- The end of the column `o` of a CSC matrix. -/
@[noinline] def cscStopWord {m n : Nat} (A : @& CscMatrix Float64 (Fin m) (Fin n)) (o : USize)
    (ho : o.toNat < n) : USize :=
  CompressedPattern.Internal.ustop A.pattern o ho

/-- The probes of (b). -/
meta def wordProbes : List Lean.Name :=
  [``idxArrayWord, ``csrPointerWord, ``csrIndexWord, ``cooIndexWord, ``csrStartWord, ``csrStopWord,
    ``cscStartWord, ``cscStopWord]

run_meta do
  for d in wordProbes do
    assertHotPath d
    assertIRHas d ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64", "UInt32.toUSize", "UInt64.toUSize"]
      (family := true)
    assertIRLacks d ["UInt32.toNat", "UInt64.toNat", "USize.toNat", "Nat.", "Option.some", "app ", "pap "]
      (family := true) (boxed := false)
  -- one `case` on the storage per read
  for d in wordProbes do
    let cases ← countIn d "NumLean.IndexArray.Storage.u64 →"
    unless cases == 1 do throwError "{d}: expected one branch on the 64-bit storage, found {cases}"
  -- `o + 1` of the end of a segment is one machine addition
  for d in [``csrStopWord, ``cscStopWord] do
    assertIRHas d ["USize.add"] (family := true)

/-! ### (c) Values -/

/-- `A.values[k]` of a CSR matrix. -/
@[noinline] def csrValueEntry {m n : Nat} (A : @& CsrMatrix Float64 (Fin m) (Fin n)) (k : Fin A.nnz) :
    Float64 :=
  A.values[k]

/-- `x.values[k]` of a `CooTensor`. -/
@[noinline] def cooValueEntry {n : Nat} (x : @& CooTensor Float64 (Fin n)) (k : Fin x.nnz) : Float64 :=
  x.values[k]

run_meta do
  for d in [``csrValueEntry, ``cooValueEntry] do
    assertHotPath d
    assertIRHas d ["NumLean.Bytes.ureadFloat"] (family := true)
    assertIRLacks d ["Nat.", "UInt64.toNat", "Option.some", "IndexArray.Storage"] (family := true)
      (boxed := false)

/-! ### (d) Kernels that use a stored entry as a position -/

/-- `Tensor.gatherAt`. -/
@[noinline] def gatherAtProbe (xs : Tensor Float64 (Fin 100)) (idx : IndexArray 50) (h : idx.Bounded 100) :
    Tensor Float64 (Fin 50) :=
  xs.gatherAt idx h

/-- `IndexArray.gather`. -/
@[noinline] def gatherIdxProbe (x : IndexArray 100) (map : Tensor.LookupMap 50 100) : IndexArray 50 :=
  x.gather map

/-- The row product `A *ᵥ x` of a CSR matrix. -/
@[noinline] def rowVecProbe (A : CsrMatrix Float64 (Fin 30) (Fin 40)) (x : Tensor Float64 (Fin 40)) :
    Tensor Float64 (Fin 30) :=
  A.matVecMul x

/-- The scatter product `A *ᵥ x` of a CSC matrix. -/
@[noinline] def colVecProbe (A : CscMatrix Float64 (Fin 30) (Fin 40)) (x : Tensor Float64 (Fin 40)) :
    Tensor Float64 (Fin 30) :=
  A.matVecMul x

/-- The row product with a dense matrix. -/
@[noinline] def rowMatProbe (L : CompressedLayout Float64 10 20) (B : Tensor Float64 (Fin (20 * 3))) :
    Tensor Float64 (Fin (10 * 3)) :=
  CompressedLayout.Internal.rowMatrix L B

/-- The scatter product with a dense matrix. -/
@[noinline] def colMatProbe (L : CompressedLayout Float64 10 20) (B : Tensor Float64 (Fin (10 * 3))) :
    Tensor Float64 (Fin (20 * 3)) :=
  CompressedLayout.Internal.scatterMatrix L B

/-- The row block product. -/
@[noinline] def blockRowProbe (L : CompressedLayout (SmallTensor Float64 h(3, 3)) 10 30)
    (x : Tensor (SmallTensor Float64 h(3)) (Fin 30)) : Tensor (SmallTensor Float64 h(3)) (Fin 10) :=
  CompressedLayout.Internal.blockProduct L x

/-- The scatter block product. -/
@[noinline] def blockColProbe (L : CompressedLayout (SmallTensor Float64 h(3, 3)) 10 30)
    (x : Tensor (SmallTensor Float64 h(3)) (Fin 10)) : Tensor (SmallTensor Float64 h(3)) (Fin 30) :=
  CompressedLayout.Internal.blockScatter L x

/-- The diagonal of a CSR matrix (the segment search on `USize`). -/
@[noinline] def diagProbe (A : CsrMatrix Float64 (Fin 20) (Fin 20)) : Tensor Float64 (Fin 20) := A.diagonal

/-- The symmetry test of a CSR matrix (the mirrored read). -/
@[noinline] def symProbe (A : CsrMatrix Float64 (Fin 20) (Fin 20)) : Bool := A.isSymmetric

/-- The scatter-add of a `CooTensor` into zeros. -/
@[noinline] def cooDenseProbe (x : CooTensor Float64 (Fin 100)) : Tensor Float64 (Fin 100) := x.toDense

/-- The scatter of a `SparseVector` into zeros. -/
@[noinline] def svDenseProbe (x : SparseVector Float64 (Fin 100)) : Tensor Float64 (Fin 100) := x.toDense

/-- `y + a • x` for a sparse `x`. -/
@[noinline] def svAxpyProbe (a : Float64) (x : SparseVector Float64 (Fin 100)) (y : Tensor Float64 (Fin 100)) :
    Tensor Float64 (Fin 100) :=
  SparseVector.Internal.axpy a x.pattern x.values y

/-- The declarations of the family of `decl` outside its cold formula that convert a stored word to a `Nat`. -/
meta def natReadsOutsideFormula (decl : Lean.Name) : Lean.CoreM (Array Lean.Name) := do
  let ds ← irDeclsOfFamily decl (boxed := false) (closed := false)
  return (ds.filter fun d =>
    let t := toString (Lean.format d)
    !containsStr d.name.toString "Formula" &&
      (containsStr t "UInt32.toNat" || containsStr t "UInt64.toNat")).map (·.name)

run_meta do
  let positionKernels := [``gatherAtProbe, ``rowVecProbe, ``colVecProbe, ``rowMatProbe, ``colMatProbe,
    ``blockRowProbe, ``blockColProbe, ``diagProbe, ``symProbe, ``cooDenseProbe, ``svDenseProbe, ``svAxpyProbe]
  for d in positionKernels ++ [``gatherIdxProbe] do
    assertIRHas d ["NumLean.Bytes.ureadUInt64"] (family := true)
    let bad ← natReadsOutsideFormula d
    unless bad.isEmpty do
      throwError "{d}: a stored word is converted to a Nat outside the cold formula, in {bad}"
  -- the entry used as a position is the word converted to a `USize`
  for d in positionKernels do
    assertIRHas d ["UInt64.toUSize"] (family := true)

end NumLean.Tests.SparseAccessIR
