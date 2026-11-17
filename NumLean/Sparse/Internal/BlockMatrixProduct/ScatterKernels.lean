module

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
public import NumLean.Sparse.Internal.BlockMatrixProduct.Kernels

/-!
# The column kernel of the block product: a scaled block scatter-add, row by row

`x *ᵥ A` for `x : Tensor (SmallTensor R h(m)) I` and `A : CsrMatrix (SmallTensor R h(m, n)) I J` sums over the stored
blocks of one column, which a CSR matrix does not store together. As for the products with scalar entries
(`Internal/SparseMatrixProduct/ScatterKernels.lean`), it is a scatter-add. The output, `nInner` blocks of
`n` scalars, starts at `0`. For the rows `o` in increasing order, the block `xo = x[o]` is read once, then
for the stored positions `k` of the row, in order, the output block at `idx[k] * n` is updated in place:
`out := out + (SmallTensor.transpose v).matVecMul xo`, with `v` the stored block `k` and the accumulator on the
left. An output block so receives its additions in increasing stored position, from `0`: the order of
`CompressedLayout.foldInner`, so at `Float64` the kernel gives the bits of the formula
(`blockScatterFormula`, `ScatterDispatch.lean`). Two rows that store the same column add into the same output block one after the
other.

## Structure

As the row kernel of the block product (`Kernels.lean`):

* `blockScatterSegmentLoop`: the stored positions of one row, a loop on `USize`, the output threaded
  through it (written in place: it is fresh, so exclusive);
* `blockScatterLoop`: the rows, the pointers in an `[IndexInteger ι]` store, the end of each row clamped
  to `nnz`, the block `x[o]` loaded once per row (`load`, `blockScatterLoad`);
* `blockScatterKernel`: over `[IndexInteger ι] [IndexInteger κ]`, the fresh output of zeros, `none` where a
  size does not fit a `USize` (`BlockProductFit` of the row kernel, with `nOuter * m` the scalars of `x`
  and `nInner * n` those of the output).

What it computes is `ScatterKernelsSpec.lean`, and its dispatch on the storages of a layout is
`ScatterDispatch.lean`.

The shape reaches the loops as in the row kernel. The loops take the load of `x[o]` and the block step
`(k, j, xo, out) ↦ out'` as function arguments, which the specialiser compiles into them, and
`blockScatter` (`ScatterDispatch.lean`) and the tier-1 `blockVecMatMul` are `@[inline]`. At a call with a literal shape the
step is straight-line scalar code at a covered shape (`SmallTensor.ureadFlat`, NumLean's `transpose` and
`matVecMul`, `SmallTensor.uwriteFlat`). `x[o]` is passed from the row loop to the inner loop as a small tensor: one
small tensor per row, none per stored block.

## The reads and writes

The step reads the values and the output, and writes the output, and `load` (`blockScatterLoad`) reads `x`,
all with the proof of their bounds, as in the row kernel: the size test (`BlockProductFit`) reaches them as a
proof argument, and the loops give `k < nnz` (the row ends are clamped), `j < nInner` (the bound `hb` of the
indices), `o < nOuter` (the loop test) and the size of the output. The step returns the output with its
size. The component law of the step is `get_blockScatterStep` (`StepSpec.lean`). No access is
checked per element and the body never panics. The bound of the indices is the hypothesis `hb` of the kernel;
the dispatch derives it from the `Bounded` field of the pattern through the link of the store.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal

section Loops

variable {R Ks X : Type} [ArrayType Ks R] {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The stored positions `k ≤ k' < stop` of a row whose block of `x` is `xo`, in order: `out` becomes
`step k' idx[k'] xo out` for each. `sx` holds the column indices `idx`, `nnz` of them, below `nInner`
(`hb`). The step gets these facts as proofs, and keeps the size `N` of the output. -/
@[specialize] def blockScatterSegmentLoop {nnz nInner : Nat} (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner) (N : Nat)
    (step : (k j : USize) → k.toNat < nnz → j.toNat < nInner → X → (out : Ks) →
      ArrayType.size out = N → { y : Ks // ArrayType.size y = N })
    (xo : X) (stop : USize) (hstop : stop.toNat ≤ size sx) (k : USize) (out : Ks)
    (hout : ArrayType.size out = N) : { y : Ks // ArrayType.size y = N } :=
  if hk : k < stop then
    have hks : k.toNat < size sx := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
    let y := step k (toUSize (uget sx k hks)) (hx ▸ hks) (hb k hks) xo out hout
    blockScatterSegmentLoop sx hx hb N step xo stop hstop (k + 1) y.1 y.2
  else
    ⟨out, hout⟩
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- The rows from `o` on, `cur` being the start of the row `o`: for every `o ≤ o' < no`,
`blockScatterSegmentLoop` with the block `load o'` of `x` over `cur ≤ k < min pointers[o' + 1] nx`. `sp`
holds the pointers, `sx` the `nx` indices; `no ≤ nOuter`, and `load` gets `o' < nOuter` as a proof. -/
@[specialize] def blockScatterLoop {nnz nInner nOuter : Nat} (sp : Store ι) (sx : Store κ)
    (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner) (N : Nat)
    (load : (o : USize) → o.toNat < nOuter → X)
    (step : (k j : USize) → k.toNat < nnz → j.toNat < nInner → X → (out : Ks) →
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
    let y := blockScatterSegmentLoop sx hx hb N step (load o (by omega)) stop (Nat.le_trans hstop hnx)
      cur out hout
    blockScatterLoop sp sx hx hb N load step no nx hno hnoO hnx (o + 1) next y.1 y.2
  else
    ⟨out, hout⟩
termination_by no.toNat - o.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

/-- The output of the transposed block product, `nInner` blocks of `n` scalars: `blockScatterLoop` from the
start `pointers[0]` into a fresh output of zeros, `load o` the block of `x` of the row `o` and `step` adding
the product of the transposed stored block `k` with it to the block `j` of the output. `sp` holds the
pointers, `sx` the indices, which are below `nInner` (`hb`). The load and the step get the size test as a
proof. `none` where a size does not fit a `USize` (`BlockProductFit`). -/
@[specialize] def blockScatterKernel [Zero R] {nOuter nInner nnz : Nat} (m n : Nat) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (load : BlockProductFit nOuter nInner nnz m n → (o : USize) → o.toNat < nOuter → X)
    (step : BlockProductFit nOuter nInner nnz m n → (k j : USize) → k.toNat < nnz → j.toNat < nInner →
      X → (out : Ks) → ArrayType.size out = nInner * n → { y : Ks // ArrayType.size y = nInner * n }) :
    Option { y : Ks // ArrayType.size y = nInner * n } :=
  if hfit : BlockProductFit nOuter nInner nnz m n then
    have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have hnx : nnz.toUSize.toNat = nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
    have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
    some (blockScatterLoop sp sx hx
      (fun k hk => by rw [toNat_toUSize _ (by have := hb k hk; have := hfit.2.2.1; omega)]; exact hb k hk)
      (nInner * n) (load hfit) (step hfit) nOuter.toUSize nnz.toUSize
      (by rw [hno, hp]; exact Nat.lt_succ_self _) (by rw [hno]) (by rw [hnx, hx]) 0
      (toUSize (uget sp 0 h0)) (ArrayType.replicate (nInner * n) 0) (ArrayType.size_replicate _ _))
  else
    none

end Loops

section Step

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [Zero R] [Add R] [Mul R]

/-- The block step of `x *ᵥ A` on the flat store of the values (`nnz` blocks of `m * n` scalars): the
block `j` of the output, at `j * n`, becomes `acc + (SmallTensor.transpose v).matVecMul xo`, with `acc` the
block there and `v` the stored block `k` (at `k * (m * n)`). The offsets per block are computed once. The
kernel gives the size test (`BlockProductFit`) and the loops give `k < nnz`, `j < nInner` and the size of
the output, so every read and write is in range and the `USize` offsets are exact. -/
@[inline] def blockScatterStep (m n : Nat) {nOuter nInner nnz : Nat} (vals : Ks)
    (hvals : ArrayType.size vals = nnz * (m * n)) :
    BlockProductFit nOuter nInner nnz m n → (k j : USize) → k.toNat < nnz → j.toNat < nInner →
      SmallTensor R h(m) → (out : Ks) → ArrayType.size out = nInner * n →
      { y : Ks // ArrayType.size y = nInner * n } :=
  let mn := (m * n).toUSize
  let nu := n.toUSize
  fun hfit k j hk hj xo out hout =>
    let v : SmallTensor R h(m, n) := SmallTensor.ureadFlat vals (k * mn)
      (by rw [hvals]; exact (USize.toNat_mul_toUSize_block k (m * n) nnz hk (by have := hfit.2.2.2.2.2; omega)).2)
      (by rw [hvals]; exact hfit.2.2.2.2.2)
    let base := j * nu
    have hbase : base.toNat + n ≤ ArrayType.size out := by
      rw [hout]; exact (USize.toNat_mul_toUSize_block j n nInner hj (by have := hfit.2.2.2.2.1; omega)).2
    have hs : ArrayType.size out < USize.size := by rw [hout]; exact hfit.2.2.2.2.1
    let acc : SmallTensor R h(n) := SmallTensor.ureadFlat out base hbase hs
    ⟨SmallTensor.uwriteFlat out base (acc + (SmallTensor.transpose v).matVecMul xo) hbase hs,
      (SmallTensor.size_uwriteFlat out base _ hbase hs).trans hout⟩

/-- The load of the scatter kernel: the block `o` of `x` (`nOuter` blocks of `m` scalars), at `o * m`. The
kernel gives the size test and the loop gives `o < nOuter`. -/
@[inline] def blockScatterLoad (m n : Nat) {nOuter nInner nnz : Nat} (xs : Ks)
    (hxs : ArrayType.size xs = nOuter * m) :
    BlockProductFit nOuter nInner nnz m n → (o : USize) → o.toNat < nOuter → SmallTensor R h(m) :=
  let mu := m.toUSize
  fun hfit o ho => SmallTensor.ureadFlat xs (o * mu)
    (by rw [hxs]; exact (USize.toNat_mul_toUSize_block o m nOuter ho (by have := hfit.2.2.2.1; omega)).2)
    (by rw [hxs]; exact hfit.2.2.2.1)

end Step

end CompressedLayout.Internal

end NumLean
