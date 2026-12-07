/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean
public import Tests.Storage.IndexArrayRun
public import Tests.Tensor.CompressedPatternRun
public import Tests.Sparse.SparseVectorRun

public section

/-! Run-time tests of the raw access to the arrays of `CsrMatrix` and `CscMatrix` for foreign code
(`SparseMatrix.pointersBuffer`, `indicesBuffer`, `valuesData` and `ofBuffers`, in `Sparse/SparseMatrix.lean`), with a C function that reads them through a struct with the field layout of
CSparse's `cs`: `nzmax, m, n, p, i, x, nz` with `int32_t` words for `cs_di` and `int64_t` for `cs_dl`
(no SuiteSparse is linked). The function fills the struct with the pointers of the buffers, copying
nothing, `nz = -1` for compressed columns, runs the loop of `cs_gaxpy` (`y[Ai[p]] += Ax[p] * x[j]`) into a
temporary array and returns the checksum `Σ y[i] * (i + 1)`.

The entries are small integers, so every sum is exact and the checksum computed in Lean from `toDense` is
the same number. `CscMatrix` has the arrays of `cs` directly, `CsrMatrix` those of the `cs` of its transpose.
The pointers and indices are stored in the 9 pairs of storages (bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`): where
the stored words have the width the C struct asks for the buffer is the stored one (the address is compared
with the one of `unsafeStorage`), otherwise it is a converted copy; both go to C. The extern functions are
never evaluated at compile time. -/

namespace NumLean.Tests.CompressedRaw

open NumLean.Tests.IndexArray NumLean.Tests.CompressedPattern

/-- `cs_gaxpy` on a `cs_di` (`int32_t` pointers and indices, `double` values): the three buffers are
read in place, the checksum `Σ y[i] * (i + 1)` of `y = A x` is returned. `m` and `n` are the numbers of
rows and columns of the `cs`. -/
@[extern c inline "({ b_lean_obj_arg p_ = (#1); b_lean_obj_arg i_ = (#2); b_lean_obj_arg v_ = (#3); size_t m_ = (#4); size_t n_ = (#5); b_lean_obj_arg xv_ = (#6); typedef struct { int32_t nzmax; int32_t m; int32_t n; int32_t *p; int32_t *i; double *x; int32_t nz; } cs_di_t; cs_di_t A_; A_.nzmax = (int32_t)(lean_sarray_size(i_) / sizeof(int32_t)); A_.m = (int32_t)m_; A_.n = (int32_t)n_; A_.p = (int32_t*)lean_sarray_cptr(p_); A_.i = (int32_t*)lean_sarray_cptr(i_); A_.x = (double*)lean_sarray_cptr(v_); A_.nz = -1; double *y_ = (double*)__builtin_calloc(m_ > 0 ? m_ : 1, sizeof(double)); const double *x_ = (const double*)lean_sarray_cptr(xv_); for (int32_t j_ = 0; j_ < A_.n; j_++) for (int32_t q_ = A_.p[j_]; q_ < A_.p[j_ + 1]; q_++) y_[A_.i[q_]] += A_.x[q_] * x_[j_]; double s_ = 0.0; for (int32_t k_ = 0; k_ < A_.m; k_++) s_ += y_[k_] * (double)(k_ + 1); __builtin_free(y_); s_; })"]
opaque csGaxpyDi (p : @& Buffer UInt32) (i : @& Buffer UInt32) (v : @& Buffer Float64) (m n : USize)
    (x : @& Buffer Float64) : Float

/-- `cs_gaxpy` on a `cs_dl` (`int64_t` pointers and indices): as `csGaxpyDi`. -/
@[extern c inline "({ b_lean_obj_arg p_ = (#1); b_lean_obj_arg i_ = (#2); b_lean_obj_arg v_ = (#3); size_t m_ = (#4); size_t n_ = (#5); b_lean_obj_arg xv_ = (#6); typedef struct { int64_t nzmax; int64_t m; int64_t n; int64_t *p; int64_t *i; double *x; int64_t nz; } cs_dl_t; cs_dl_t A_; A_.nzmax = (int64_t)(lean_sarray_size(i_) / sizeof(int64_t)); A_.m = (int64_t)m_; A_.n = (int64_t)n_; A_.p = (int64_t*)lean_sarray_cptr(p_); A_.i = (int64_t*)lean_sarray_cptr(i_); A_.x = (double*)lean_sarray_cptr(v_); A_.nz = -1; double *y_ = (double*)__builtin_calloc(m_ > 0 ? m_ : 1, sizeof(double)); const double *x_ = (const double*)lean_sarray_cptr(xv_); for (int64_t j_ = 0; j_ < A_.n; j_++) for (int64_t q_ = A_.p[j_]; q_ < A_.p[j_ + 1]; q_++) y_[A_.i[q_]] += A_.x[q_] * x_[j_]; double s_ = 0.0; for (int64_t k_ = 0; k_ < A_.m; k_++) s_ += y_[k_] * (double)(k_ + 1); __builtin_free(y_); s_; })"]
opaque csGaxpyDl (p : @& Buffer UInt64) (i : @& Buffer UInt64) (v : @& Buffer Float64) (m n : USize)
    (x : @& Buffer Float64) : Float

/-- The small integer at the position `k`: in `-5 ≤ v ≤ 5`, zero included. -/
def smallValue (seed k : Nat) : Float64 := ((seed * 7 + k * 5 + 3) % 11).toFloat - 5.0

/-- The entry `j` of the dense vector: `1 ≤ x[j] ≤ 5`. -/
def xValue (j : Nat) : Float64 := (j % 5).toFloat + 1.0

/-- The checksum `Σ y[r] * (r + 1)` of `y = M x`, `M` the `m × n` matrix `entry r c`, summed in the order of
`cs_gaxpy` (by column, then by row). Exact for small integers. -/
def checksum (m n : Nat) (entry : Nat → Nat → Float64) : Float64 :=
  let y := (List.range n).foldl (fun (y : Array Float64) c =>
    (List.range m).foldl (fun y r => y.modify r (· + entry r c * xValue c)) y) (Array.replicate m 0.0)
  (List.range m).foldl (fun s r => s + y[r]! * (r + 1).toFloat) 0.0

/-- The bits of the entries of a tensor over `Fin n`. -/
def bitsOf {n : Nat} (t : Tensor Float64 (Fin n)) : List UInt64 :=
  (List.finRange n).map fun k => (t[k]).toBits

/-- The dense vector `x` for `n` columns. -/
def xBuffer (n : Nat) : Buffer Float64 := (Tensor.ofFn (I := Fin n) fun j => xValue j.1).data

/-- The values as a tensor. -/
def valuesOf (seed k : Nat) : Tensor Float64 (Fin k) := Tensor.ofFn fun j => smallValue seed j.1

/-- The words of a 32-bit buffer are the entries of the array `x` (the list of its entries). -/
def words32 (b : Buffer UInt32) (xs : List Nat) : Bool :=
  b.size == xs.length && (List.range xs.length).all fun i =>
    if hb : i < b.size then (b.get i hb).toNat == xs[i]! else false

/-- The words of a 64-bit buffer are the entries of the array `x` (the list of its entries). -/
def words64 (b : Buffer UInt64) (xs : List Nat) : Bool :=
  b.size == xs.length && (List.range xs.length).all fun i =>
    if hb : i < b.size then (b.get i hb).toNat == xs[i]! else false

/-- One compressed matrix with `nSeg` segments and `nInner` inner indices, as the `cs` of `m = nInner` rows
and `n = nSeg` columns, in both widths: the buffers go to C, the checksum is compared with the Lean one,
where the stored words have the width the buffer is the stored one, and the buffers are wrapped back into
the same pattern without a copy. `entry r c` is the entry of the `cs` (inner index `r`, segment `c`). -/
def checkRaw {nSeg nInner : Nat} (tag : String) (p : CompressedPattern nSeg nInner)
    (values : Buffer Float64) (entry : Nat → Nat → Float64) : IO Unit := do
  let want := (checksum nInner nSeg entry).toBits
  let x := xBuffer nSeg
  if h32 : p.nnz < 2 ^ 31 then
    if hi32 : nInner ≤ 2 ^ 31 then
      let pb := p.pointersBuffer UInt32 h32
      let ib := p.indicesBuffer UInt32 hi32
      let got := (csGaxpyDi pb ib values nInner.toUSize nSeg.toUSize x).toBits
      check (got == want) s!"cs_di gaxpy ({tag}): {got}, {want}"
      check (words32 pb p.pointers.table.toList && words32 ib p.indices.table.toList) s!"32-bit words ({tag})"
      if width p.pointers.table == 32 then check (addr pb == addr32 p.pointers.table) s!"32-bit pointers are not copied ({tag})"
      if width p.indices.table == 32 then check (addr ib == addr32 p.indices.table) s!"32-bit indices are not copied ({tag})"
      match CompressedPattern.ofBuffers (nInner := nInner) pb (CompressedPattern.Lemmas.size_pointersBuffer p h32)
          ib (CompressedPattern.Lemmas.size_indicesBuffer p hi32) with
      | some q =>
        check (decide (q = p)) s!"ofBuffers (32-bit) round trip ({tag})"
        check (addr32 q.pointers.table == addr pb && addr32 q.indices.table == addr ib) s!"ofBuffers (32-bit) copies ({tag})"
      | none => throw (IO.userError s!"CompressedRaw test failed: ofBuffers (32-bit) rejects ({tag})")
      -- a negative `int32_t` as an index, and a first pointer that is not 0, are rejected
      if h : 0 < p.nnz then
        let bad : Buffer UInt32 := Buffer.ofFn p.nnz fun _ => (0xFFFFFFFF : UInt32)
        check (CompressedPattern.ofBuffers (nInner := nInner) pb (CompressedPattern.Lemmas.size_pointersBuffer p h32)
          bad (Buffer.Lemmas.size_ofFn ..)).isNone s!"ofBuffers (32-bit) accepts a negative index ({tag})"
        let bad0 : Buffer UInt32 := pb.set 0 1 (by rw [CompressedPattern.Lemmas.size_pointersBuffer]; omega)
        check (CompressedPattern.ofBuffers (nInner := nInner) bad0 (by rw [Buffer.Lemmas.size_set]; exact CompressedPattern.Lemmas.size_pointersBuffer p h32)
          ib (CompressedPattern.Lemmas.size_indicesBuffer p hi32)).isNone s!"ofBuffers (32-bit) accepts a first pointer 1 ({tag})"
  if h64 : p.nnz < 2 ^ 63 then
    if hi64 : nInner ≤ 2 ^ 63 then
      let pb := p.pointersBuffer UInt64 h64
      let ib := p.indicesBuffer UInt64 hi64
      let got := (csGaxpyDl pb ib values nInner.toUSize nSeg.toUSize x).toBits
      check (got == want) s!"cs_dl gaxpy ({tag}): {got}, {want}"
      check (words64 pb p.pointers.table.toList && words64 ib p.indices.table.toList) s!"64-bit words ({tag})"
      if width p.pointers.table == 64 then check (addr pb == addr64 p.pointers.table) s!"64-bit pointers are not copied ({tag})"
      if width p.indices.table == 64 then check (addr ib == addr64 p.indices.table) s!"64-bit indices are not copied ({tag})"
      match CompressedPattern.ofBuffers (nInner := nInner) pb (CompressedPattern.Lemmas.size_pointersBuffer p h64)
          ib (CompressedPattern.Lemmas.size_indicesBuffer p hi64) with
      | some q =>
        check (decide (q = p)) s!"ofBuffers (64-bit) round trip ({tag})"
        check (addr64 q.pointers.table == addr pb && addr64 q.indices.table == addr ib) s!"ofBuffers (64-bit) copies ({tag})"
      | none => throw (IO.userError s!"CompressedRaw test failed: ofBuffers (64-bit) rejects ({tag})")

/-- One case at one pair of storages, with 8 inner indices: the CSC matrix (the `cs` itself) and the CSR
matrix (the `cs` of its transpose) with the same arrays. The matrix-level wrappers hand out the same
buffers as the pattern, and the matrices wrapped back from them have the same dense matrix. -/
def checkCase (c : Case) (pb ib seed : Nat) (hpb : 0 < pb) (hib : 0 < ib) : IO Unit := do
  let nSeg := c.ptrs.length - 1
  let ptr : IndexArray (nSeg + 1) := IndexArray.ofFn pb (fun i => c.ptrs[i.1]! % pb)
    (fun _ => Nat.mod_lt _ hpb)
  let ind : IndexArray c.offsets.length := IndexArray.ofFn ib (fun i => c.offsets[i.1]! % ib)
    (fun _ => Nat.mod_lt _ hib)
  let values := valuesOf seed c.offsets.length
  let tag := s!"{c.name}, pointers {pb}, indices {ib}, seed {seed}"
  match (SparseMatrix.mk? ptr ind values : Option (CscMatrix Float64 (Fin 8) (Fin nSeg))),
      (SparseMatrix.mk? ptr ind values : Option (CsrMatrix Float64 (Fin nSeg) (Fin 8))) with
  | some A, some R =>
    check c.valid s!"mk? accepted an invalid matrix ({tag})"
    let d := SparseMatrix.toDense A
    let entryCsc : Nat → Nat → Float64 := fun r k =>
      if hr : r < 8 then (if hk : k < nSeg then d[((⟨r, hr⟩ : Fin 8), (⟨k, hk⟩ : Fin nSeg))] else 0.0) else 0.0
    checkRaw s!"CSC, {tag}" A.pattern A.valuesData entryCsc
    let dr := SparseMatrix.toDense R
    -- the `cs` of the transpose: its row `r` is the column `r` of `R`, its column `k` the row `k`
    let entryCsr : Nat → Nat → Float64 := fun r k =>
      if hr : r < 8 then (if hk : k < nSeg then dr[((⟨k, hk⟩ : Fin nSeg), (⟨r, hr⟩ : Fin 8))] else 0.0) else 0.0
    checkRaw s!"CSR, {tag}" R.pattern R.valuesData entryCsr
    -- the matrix-level wrappers are the pattern's buffers, and wrap back to the same matrix
    if h : A.nnz < 2 ^ 31 then
      if hi : 8 ≤ 2 ^ 31 then
        check (words32 (A.pointersBuffer UInt32 h) A.pointers.table.toList && words32 (A.indicesBuffer UInt32 hi) A.indices.table.toList)
          s!"CSC buffers ({tag})"
        match (SparseMatrix.ofBuffers (I := Fin 8) (J := Fin nSeg) (A.pointersBuffer UInt32 h)
          (CompressedPattern.Lemmas.size_pointersBuffer A.pattern h) (A.indicesBuffer UInt32 hi)
          (CompressedPattern.Lemmas.size_indicesBuffer A.pattern hi) A.values) with
        | some B =>
          check (decide (B.pattern = A.pattern)) s!"CSC ofBuffers (32-bit) ({tag})"
          check (bitsOf B.values == bitsOf A.values) s!"CSC ofBuffers (32-bit) values ({tag})"
        | none => throw (IO.userError s!"CompressedRaw test failed: CSC ofBuffers (32-bit) ({tag})")
    if hR : R.nnz < 2 ^ 31 then
      if hi : 8 ≤ 2 ^ 31 then
        match (SparseMatrix.ofBuffers (I := Fin nSeg) (J := Fin 8) (R.pointersBuffer UInt32 hR)
          (CompressedPattern.Lemmas.size_pointersBuffer R.pattern hR) (R.indicesBuffer UInt32 hi)
          (CompressedPattern.Lemmas.size_indicesBuffer R.pattern hi) R.values) with
        | some B =>
          check (decide (B.pattern = R.pattern)) s!"CSR ofBuffers (32-bit) ({tag})"
        | none => throw (IO.userError s!"CompressedRaw test failed: CSR ofBuffers (32-bit) ({tag})")
  | none, none => check (!c.valid) s!"mk? rejected a valid matrix ({tag})"
  | _, _ => throw (IO.userError s!"CompressedRaw test failed: mk? disagree ({tag})")

def run : IO Unit := do
  for pb in bounds do
    for ib in bounds do
      if hpb : 0 < pb then
        if hib : 0 < ib then
          for c in (cases ++ randomCases).filter (·.valid) do
            for seed in [1, 2] do
              checkCase c pb ib seed hpb hib

end NumLean.Tests.CompressedRaw
