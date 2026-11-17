module

public import NumLean.Mathlib.Data.UInt
public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor
public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.Internal.Compressed.Fold
public import NumLean.Storage.Internal.IndexArray.Raw

/-!
# The row kernel of the block product: gather, block product and segmented sum in one pass

`A *ᵥ x` for `A : CsrMatrix (SmallTensor R h(m, n)) I J` and `x : Tensor (SmallTensor R h(n)) J` is, per rule 3 of the
plan, a gather of the blocks of `x` at the column indices, one small product `v.matVecMul xb` per stored
block, and a segmented sum over the row pointers. As in the product with scalar entries
(`Internal/SparseMatrixProduct/Kernels.lean`), the kernel does the three in one pass over the pointers:
neither the gathered blocks (`nnz * n` scalars) nor the products (`nnz * m`) are stored. NumLean's batched
GEMV would store both (`NUMLEAN_GAPS.md`, "A segmented block product with a gathered operand").

The values are the flat storage of `A.values`, block `k` at `k * (m * n)`, row-major (decision 6,
`SmallTensor.getElem_getElem_eq_getElem_flat`), and the blocks of `x` are those of `x.data`, block `j` at
`j * n`. Block `o` of the output, at `o * m`, is the accumulator of the row `o`: it starts at `0` and every
stored block of the row adds `v.matVecMul xb` to it, in place, in stored order: the additions of the
fold (`CompressedLayout.foldSegment`, from `0`, the accumulator on the left, the small product of
NumLean). At `Float64` the kernel gives the bits of the fold.

## Structure

* `blockSegmentLoop`: the stored positions of one segment, a loop on `USize`; each position applies the
  block step to the output;
* `blockProductLoop`: the segments, the pointers in an `[IndexInteger ι]` store; the end of each segment
  is clamped to `nnz`, as `segmentProductLoop` does;
* `blockProductKernel`: over `[IndexInteger ι] [IndexInteger κ]`, the fresh output of zeros, `none` where
  `nOuter * m`, `nInner * n` or `nnz * (m * n)` does not fit a `USize` (`BlockProductFit`);
* the dispatch is in `RowDispatch.lean` (`blockProduct`: two nested `withStorage`, each function one
  call, with the cold formula `blockProductFormula`), and the specification in `KernelsSpec.lean`
  (`getElem_blockProductKernel`).

## The block step reaches the loops with the shape

The shape `(m, n)` is a `Nat`, which the specialiser does not specialise on. So the loops do not know
the shape: they take the block step, a function `(k, j, o, out) ↦ out'`, as an argument, and the
specialiser compiles a copy of them for each step they are applied to. `blockStep` builds it and
`blockProduct` (`RowDispatch.lean`), which applies it, is `@[inline]`, as is the tier-1
`CsrMatrix.blockMatVecMul`: at a call with a literal shape the step is built with the literal, and the
small tensors of the step fold to
straight-line scalar code at a covered shape (`SmallTensor.ofFn` of loads, NumLean's unrolled
`matVecMul`, one store per component, `blockWrites`). At a variable shape the step dispatches on the shape
at run time. A caller at a concrete scalar should call the product at a literal shape: with a variable
shape, the step built at the concrete scalar is NumLean's dispatch over every covered shape for every
component, which the code generator does not finish (`NUMLEAN_GAPS.md`, "Code generation of
`SmallTensor.matVecMul` at a concrete scalar").

## The reads and writes

The step reads the values, `x` and the output, and writes the output, with `ArrayType.uget`/`uset` at
`USize` offsets (`blockRead`, `blockWrites`), each with the proof of its bound: there is no `lcProof` in
the step. The kernel's size test (`BlockProductFit`: `nnz * (m * n)`, `nInner * n` and `nOuter * m` fit a
`USize`) reaches the step as a proof argument, and the loops give `k < nnz` (the segment ends are clamped),
`j < nInner` (the bound `hb` of the indices) and `o < nOuter` (the loop test), with the size of the output;
so the `USize` offsets are the `Nat` offsets, and every read and write is in range. Every write is an
`ArrayType.uset`, so the step keeps the size of the output, which it returns with the output. The component
laws of the reads, the writes and the step are in `StepSpec.lean`. No read is checked per element and the
body never panics.

The dispatch (`blockProduct`) gives `hb`, the bound of the indices, from `pattern.bounded` through the link
of the store (`IndexArray.Internal.toNat_uget_lt_of_entry_lt`).

## The body

`CsrMatrix.blockMatVecMul` is one call of `CsrMatrix.Internal.blockMatVecMul` (`RowDispatch.lean`), which runs
`blockProduct` on the layout, `x` read as a `Tensor _ (Fin nJ)` (no copy); where the kernel gives `none` the
dispatch falls back to the formula.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal

/-- The sizes that the loops and the block step form as `USize`s fit: the pointers, the stored blocks,
the columns, and the scalars of the output (`nOuter * m`), of `x` (`nInner * n`) and of the values
(`nnz * (m * n)`). -/
def BlockProductFit (nOuter nInner nnz m n : Nat) : Prop :=
  nOuter + 1 < USize.size ∧ nnz < USize.size ∧ nInner < USize.size ∧ nOuter * m < USize.size ∧
    nInner * n < USize.size ∧ nnz * (m * n) < USize.size

instance (nOuter nInner nnz m n : Nat) : Decidable (BlockProductFit nOuter nInner nnz m n) := by
  unfold BlockProductFit; infer_instance

section Loops

variable {R Ks : Type} [ArrayType Ks R] {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The stored positions `k ≤ k' < stop` of the segment `o`, in order: `out` becomes
`step k' idx[k'] o out` for each. `sx` holds the column indices `idx`, `nnz` of them, below `nInner`
(`hb`); the segment `o` is below `nOuter`. The step gets these facts as proofs, and keeps the size `N` of
the output. -/
@[specialize] def blockSegmentLoop {nnz nInner nOuter : Nat} (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner) (N : Nat)
    (step : (k j o : USize) → k.toNat < nnz → j.toNat < nInner → o.toNat < nOuter → (out : Ks) →
      ArrayType.size out = N → { y : Ks // ArrayType.size y = N })
    (o : USize) (ho : o.toNat < nOuter) (stop : USize) (hstop : stop.toNat ≤ size sx) (k : USize)
    (out : Ks) (hout : ArrayType.size out = N) : { y : Ks // ArrayType.size y = N } :=
  if hk : k < stop then
    have hks : k.toNat < size sx := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
    let y := step k (toUSize (uget sx k hks)) o (hx ▸ hks) (hb k hks) ho out hout
    blockSegmentLoop sx hx hb N step o ho stop hstop (k + 1) y.1 y.2
  else
    ⟨out, hout⟩
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- The segments from `o` on, `cur` being the start of the segment `o`: `blockSegmentLoop` over
`cur ≤ k < min pointers[o' + 1] nx` for every `o ≤ o' < no`, in order. `sp` holds the pointers, `sx` the
`nx` indices; `no ≤ nOuter`. -/
@[specialize] def blockProductLoop {nnz nInner nOuter : Nat} (sp : Store ι) (sx : Store κ)
    (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner) (N : Nat)
    (step : (k j o : USize) → k.toNat < nnz → j.toNat < nInner → o.toNat < nOuter → (out : Ks) →
      ArrayType.size out = N → { y : Ks // ArrayType.size y = N })
    (no nx : USize) (hno : no.toNat < size sp) (hnoO : no.toNat ≤ nOuter) (hnx : nx.toNat ≤ size sx)
    (o cur : USize) (out : Ks) (hout : ArrayType.size out = N) : { y : Ks // ArrayType.size y = N } :=
  if ho : o < no then
    have ho' := USize.lt_iff_toNat_lt.mp ho
    have h1 : (o + 1).toNat < size sp := by rw [USize.toNat_add_one_of_lt ho]; omega
    let next := toUSize (uget sp (o + 1) h1)
    let stop := if next ≤ nx then next else nx
    have hstop : stop.toNat ≤ nx.toNat := by
      dsimp only [stop]
      split
      · exact USize.le_iff_toNat_le.mp (by assumption)
      · exact Nat.le_refl _
    let y := blockSegmentLoop sx hx hb N step o (by omega) stop (Nat.le_trans hstop hnx) cur out hout
    blockProductLoop sp sx hx hb N step no nx hno hnoO hnx (o + 1) next y.1 y.2
  else
    ⟨out, hout⟩
termination_by no.toNat - o.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

/-- The output of the block product, `nOuter` blocks of `m` scalars: `blockProductLoop` from the start
`pointers[0]` into a fresh output of zeros, `step` adding the product of the stored block `k` with the
block `j` of `x` to the block `o` of the output. `sp` holds the pointers, `sx` the indices, which are
below `nInner` (`hb`). The step gets the size test as a proof. `none` where a size does not fit a
`USize`. -/
@[specialize] def blockProductKernel [Zero R] {nOuter nInner nnz : Nat} (m n : Nat) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (step : BlockProductFit nOuter nInner nnz m n → (k j o : USize) → k.toNat < nnz → j.toNat < nInner →
      o.toNat < nOuter → (out : Ks) → ArrayType.size out = nOuter * m →
      { y : Ks // ArrayType.size y = nOuter * m }) :
    Option { y : Ks // ArrayType.size y = nOuter * m } :=
  if hfit : BlockProductFit nOuter nInner nnz m n then
    have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hnx : nnz.toUSize.toNat = nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
    have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
    some (blockProductLoop sp sx hx
      (fun k hk => by rw [toNat_toUSize _ (by have := hb k hk; have := hfit.2.2.1; omega)]; exact hb k hk)
      (nOuter * m) (step hfit) nOuter.toUSize nnz.toUSize (by rw [hno, hp]; exact Nat.lt_succ_self _)
      (by rw [hno]) (by rw [hnx, hx]) 0 (toUSize (uget sp 0 h0)) (ArrayType.replicate (nOuter * m) 0)
      (ArrayType.size_replicate _ _))
  else
    none

end Loops

section Step

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]

/-- A sequence of in-place writes to a store of `N` entries, composed in order (`then`). A structure with
one field, so that the function that gives the write of the component `a` has one argument:
`SmallTensor.unrolledSum` applies it under an `inline` marker at every literal component, which inlines it
only when the application is complete. With a bare function the compiler merges it with the argument of
the write, and the writes of the components become one lifted function that dispatches on the component
at run time. The size travels with the store (`{ks // size ks = N}`, which the compiler erases), so that
each write is in range by a proof. -/
structure BlockWrites (Ks : Type) {K : Type} [ArrayType Ks K] (N : Nat) where
  /-- Apply the writes. -/
  run : { ks : Ks // ArrayType.size ks = N } → { ks : Ks // ArrayType.size ks = N }

/-- `f`, then `g`. -/
@[inline] def BlockWrites.andThen {Ks K : Type} [ArrayType Ks K] {N : Nat} (f g : BlockWrites Ks N) :
    BlockWrites Ks N :=
  ⟨fun ks => g.run (f.run ks)⟩

/-- `r` written at `base, …, base + m - 1` of `ks`, one `ArrayType.uset` per component in order: the
writes `fun ks => uset ks (base + a) r[a]` composed by NumLean's `SmallTensor.unrolledSum`, so unrolled where
the sums are (`m ≤ 16`), and a loop of composed writes above. The block is in range (`h`) and the store
fits a `USize` (`hs`), so the `USize` positions are exact. NumLean's writer `SmallTensor.writeFlatImpl` takes
the offset as a `Nat` and converts it per call, a `USize.toNat`/`USize.ofNat` round trip in the loop of a
kernel that holds the offset as a `USize` (`NUMLEAN_GAPS.md`). -/
@[inline] def blockWrites {m : Nat} (ks : Ks) (base : USize) (r : SmallTensor R h(m))
    (h : base.toNat + m ≤ ArrayType.size ks) (hs : ArrayType.size ks < USize.size) : Ks :=
  ((@SmallTensor.unrolledSum (BlockWrites Ks (ArrayType.size ks)) ⟨BlockWrites.andThen⟩ ⟨⟨fun ks => ks⟩⟩ m
    fun a => ⟨fun ks' => ⟨ArrayType.uset ks'.1 (base + a.val.toUSize) r[a]
      (by rw [ks'.2, USize.toNat_add_toUSize base a.val (by have := a.2; omega)]; have := a.2; omega),
      (ArrayType.size_uset _ _ _ _).trans ks'.2⟩⟩).run ⟨ks, rfl⟩).1

/-- `blockWrites` keeps the size of the store. -/
theorem size_blockWrites {m : Nat} (ks : Ks) (base : USize) (r : SmallTensor R h(m))
    (h : base.toNat + m ≤ ArrayType.size ks) (hs : ArrayType.size ks < USize.size) :
    ArrayType.size (blockWrites ks base r h hs) = ArrayType.size ks :=
  ((@SmallTensor.unrolledSum (BlockWrites Ks (ArrayType.size ks)) ⟨BlockWrites.andThen⟩ ⟨⟨fun ks => ks⟩⟩ m
    fun a => ⟨fun ks' => ⟨ArrayType.uset ks'.1 (base + a.val.toUSize) r[a]
      (by rw [ks'.2, USize.toNat_add_toUSize base a.val (by have := a.2; omega)]; have := a.2; omega),
      (ArrayType.size_uset _ _ _ _).trans ks'.2⟩⟩).run ⟨ks, rfl⟩).2

/-- The small tensor stored row-major at `base, …` of `ks`, read with `USize` offsets: the body of
`SmallTensor.readFlatImpl` with the offset already a `USize`. The block is in range (`h`) and the store fits a
`USize` (`hs`), so the `USize` positions are exact. -/
@[inline] def blockRead {r : Rank} {s : Shape r} (ks : Ks) (base : USize)
    (h : base.toNat + s.numel ≤ ArrayType.size ks) (hs : ArrayType.size ks < USize.size) : SmallTensor R s :=
  SmallTensor.ofFn fun i => ArrayType.uget ks (base + (SmallTensor.flatIndex i).val.toUSize)
    (by
      have := (SmallTensor.flatIndex i).2
      rw [USize.toNat_add_toUSize base _ (by omega)]; omega)

variable [Zero R] [Add R] [Mul R]

/-- The block step of `A *ᵥ x` on the flat stores of the values (`nnz` blocks of `m * n` scalars) and of
`x` (`nInner` blocks of `n`): the block `o` of the output, at `o * m`, becomes `acc + v.matVecMul xb`,
with `acc` the block there, `v` the stored block `k` (at `k * (m * n)`) and `xb` the block `j` of `x` (at
`j * n`). The offsets per block are computed once. The kernel gives the size test (`BlockProductFit`)
and the loops give `k < nnz`, `j < nInner`, `o < nOuter` and the size of the output, so every read and
write is in range and the `USize` offsets are exact. -/
@[inline] def blockStep (m n : Nat) {nOuter nInner nnz : Nat} (vals xs : Ks)
    (hvals : ArrayType.size vals = nnz * (m * n)) (hxs : ArrayType.size xs = nInner * n) :
    BlockProductFit nOuter nInner nnz m n → (k j o : USize) → k.toNat < nnz → j.toNat < nInner →
      o.toNat < nOuter → (out : Ks) → ArrayType.size out = nOuter * m →
      { y : Ks // ArrayType.size y = nOuter * m } :=
  let mn := (m * n).toUSize
  let nu := n.toUSize
  let mu := m.toUSize
  fun hfit k j o hk hj ho out hout =>
    let v : SmallTensor R h(m, n) := blockRead vals (k * mn)
      (by rw [hvals]; exact (USize.toNat_mul_toUSize_block k (m * n) nnz hk (by have := hfit.2.2.2.2.2; omega)).2)
      (by rw [hvals]; exact hfit.2.2.2.2.2)
    let xb : SmallTensor R h(n) := blockRead xs (j * nu)
      (by rw [hxs]; exact (USize.toNat_mul_toUSize_block j n nInner hj (by have := hfit.2.2.2.2.1; omega)).2)
      (by rw [hxs]; exact hfit.2.2.2.2.1)
    let base := o * mu
    have hbase : base.toNat + m ≤ ArrayType.size out := by
      rw [hout]; exact (USize.toNat_mul_toUSize_block o m nOuter ho (by have := hfit.2.2.2.1; omega)).2
    have hs : ArrayType.size out < USize.size := by rw [hout]; exact hfit.2.2.2.1
    let acc : SmallTensor R h(m) := blockRead out base hbase hs
    ⟨blockWrites out base (acc + v.matVecMul xb) hbase hs,
      (size_blockWrites out base _ hbase hs).trans hout⟩

end Step

end CompressedLayout.Internal

end NumLean
