module

public import NumLean.Sparse.Internal.BlockMatrixProduct.ScatterKernels
public import NumLean.Sparse.Internal.Compressed.SegmentLoop
public import NumLean.Sparse.Internal.SparseVector.ScatterSpec

/-!
# The component laws of the block step

The reads and writes of the block kernels (`Kernels.lean`, `ScatterKernels.lean`) at a `USize` offset, and
the block steps built from them:

* `getElem_blockRead`: component `i` of the small tensor read at `base` is the element
  `base + flatIndex i` of the store;
* `get_blockWrites`: position `q` of the store after writing `r` at `base` is `r[q - base]` for
  `base ≤ q < base + m`, and unchanged otherwise. The writes are composed by NumLean's
  `SmallTensor.unrolledSum`, a left fold of the writes with no `0 +` where it is unrolled: it is the
  `Fin.foldl` of the writes (`SmallTensor.unrolledSum_eq_foldl`, for a zero that is a left unit, which the
  identity write is), so the law is the slot lemma `obs_foldl_eq_foldl` with one write per component;
* `get_blockStep`, `get_blockScatterStep`: the block `o` (resp. `j`) of the output becomes
  `acc + v.matVecMul xb` (resp. `acc + (SmallTensor.transpose v).matVecMul xo`), with `acc`, `v` and `xb` the
  blocks read, and every other position is unchanged.
-/

@[expose] public section

namespace NumLean

namespace SmallTensor

variable {R : Type} [Add R] [Zero R]

/-- `unrolledSum f` is the left fold of the terms from `0` when `0` is a left unit: the unrolled
alternatives have no `0 +`, and the loop above `16` starts at `0`. NumLean states the value of
`unrolledSum` only in an `AddCommMonoid` (`unrolledSum_eq_sum`); this is the law with no other
assumption (`NUMLEAN_GAPS.md`). -/
theorem unrolledSum_eq_foldl_of_le (hzero : ∀ x : R, 0 + x = x) :
    ∀ (n : Nat), n ≤ 16 → ∀ f : Fin n → R, unrolledSum f = Fin.foldl n (fun acc i => acc + f i) 0
  | 0, _, _ => rfl
  | 1, _, f => by rw [Fin.foldl_succ, Fin.foldl_zero, hzero]; rfl
  | n + 2, h, f => by
    rw [unrolledSum_castSucc (by omega) (by omega) f, unrolledSum_eq_foldl_of_le hzero (n + 1) (by omega)]
    conv_rhs => rw [Fin.foldl_succ_last]

/-- `unrolledSum f` is the left fold of the terms from `0` when `0` is a left unit. -/
theorem unrolledSum_eq_foldl (hzero : ∀ x : R, 0 + x = x) {n : Nat} (f : Fin n → R) :
    unrolledSum f = Fin.foldl n (fun acc i => acc + f i) 0 := by
  by_cases h : n ≤ 16
  · exact unrolledSum_eq_foldl_of_le hzero n h f
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 17 := ⟨n - 17, by omega⟩
    rfl

end SmallTensor

open Tensor FinHTuple

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

section Reads

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]

/-- The composed writes of `unrolledSum` over `BlockWrites` are the `Fin.foldl` of the writes. -/
theorem BlockWrites.run_unrolledSum {N m : Nat} (F : Fin m → BlockWrites Ks N)
    (s : { ks : Ks // ArrayType.size ks = N }) :
    (@SmallTensor.unrolledSum (BlockWrites Ks N) ⟨BlockWrites.andThen⟩ ⟨⟨fun ks => ks⟩⟩ m F).run s =
      Fin.foldl m (fun s a => (F a).run s) s := by
  rw [@SmallTensor.unrolledSum_eq_foldl _ ⟨BlockWrites.andThen⟩ ⟨⟨fun ks => ks⟩⟩ (fun _ => rfl)]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    exact congrArg (F (Fin.last m)).run (ih (fun a => F a.castSucc))

/-- Component `i` of the small tensor read at `base` is the element `base + flatIndex i` of the store. -/
theorem getElem_blockRead {r : Rank} {s : Shape r} (ks : Ks) (base : USize)
    (h : base.toNat + s.numel ≤ ArrayType.size ks) (hs : ArrayType.size ks < USize.size)
    (i : FinHTuple s) :
    (blockRead ks base h hs : SmallTensor R s)[i] =
      ArrayType.get ks (base.toNat + (SmallTensor.flatIndex i).val)
        (by have := (SmallTensor.flatIndex i).2; omega) := by
  unfold blockRead
  rw [SmallTensor.getElem_ofFn, ArrayType.uget_eq]
  have := (SmallTensor.flatIndex i).2
  exact ArrayType.get_congr _ (USize.toNat_add_toUSize base _ (by omega)) _ _

/-- Position `q` of the store after writing `r` at `base` is `r[q - base]` for `base ≤ q < base + m`, and
that of `ks` otherwise. -/
theorem get_blockWrites {m : Nat} (ks : Ks) (base : USize) (r : SmallTensor R h(m))
    (h : base.toNat + m ≤ ArrayType.size ks) (hs : ArrayType.size ks < USize.size) (q : Nat)
    (hq : q < ArrayType.size ks) :
    ArrayType.get (blockWrites ks base r h hs) q (by rw [size_blockWrites]; exact hq) =
      if hb : base.toNat ≤ q ∧ q < base.toNat + m then r[(⟨q - base.toNat, by omega⟩ : Fin m)]
      else ArrayType.get ks q hq := by
  let obs : { ks' : Ks // ArrayType.size ks' = ArrayType.size ks } → R := fun s =>
    ArrayType.get s.1 q (by rw [s.2]; exact hq)
  simp only [blockWrites, BlockWrites.run_unrolledSum]
  refine (obs_foldl_eq_foldl _ obs (fun a : Fin m => base.toNat + a.1) (fun a _ => r[a]) q ?_ _).trans ?_
  · intro a s
    have e := USize.toNat_add_toUSize base a.1 (by have := a.2; omega)
    simp only [obs, ArrayType.uset_eq]
    rw [ArrayType.get_set]
    by_cases hc : base.toNat + a.1 = q
    · rw [ite_eq_left (by omega), ite_eq_left hc]
    · rw [ite_eq_right (by omega), ite_eq_right hc]
  · split
    · rename_i hb
      exact SparseVector.Internal.foldl_update_of_eq _ _ q _ ⟨q - base.toNat, by omega⟩
        (fun a b e => Fin.ext (Nat.add_left_cancel e)) (by simp only; omega)
    · rename_i hb
      exact SparseVector.Internal.foldl_update_of_forall_ne _ _ q _
        (fun a ha => hb ⟨by omega, by have := a.2; omega⟩)

end Reads

section Steps

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [Zero R] [Add R] [Mul R]

/-- **The law of the row block step.** Position `q` of the output after the step at `(k, j, o)` is, in
the block `o` (`o * m ≤ q < o * m + m`), component `q - o * m` of `acc + v.matVecMul xb`, with `acc` the
block `o` of the output, `v` the stored block `k` and `xb` the block `j` of `x`, all read before the
write; every other position is unchanged. -/
theorem get_blockStep (m n : Nat) {nOuter nInner nnz : Nat} (vals xs : Ks)
    (hvals : ArrayType.size vals = nnz * (m * n)) (hxs : ArrayType.size xs = nInner * n)
    (hfit : BlockProductFit nOuter nInner nnz m n) (k j o : USize) (hk : k.toNat < nnz)
    (hj : j.toNat < nInner) (ho : o.toNat < nOuter) (out : Ks) (hout : ArrayType.size out = nOuter * m)
    (q : Nat) (hq : q < nOuter * m) :
    ArrayType.get (blockStep m n vals xs hvals hxs hfit k j o hk hj ho out hout).1 q
        (by rw [Subtype.property (p := fun y : Ks => ArrayType.size y = nOuter * m)]; exact hq) =
      if hb : o.toNat * m ≤ q ∧ q < o.toNat * m + m then
        ((blockRead out (o * m.toUSize)
            (by rw [hout]; exact (USize.toNat_mul_toUSize_block o m nOuter ho (by have := hfit.2.2.2.1; omega)).2)
            (by rw [hout]; exact hfit.2.2.2.1) : SmallTensor R h(m)) +
          (blockRead vals (k * (m * n).toUSize)
            (by
              rw [hvals]
              exact (USize.toNat_mul_toUSize_block k (m * n) nnz hk (by have := hfit.2.2.2.2.2; omega)).2)
            (by rw [hvals]; exact hfit.2.2.2.2.2) : SmallTensor R h(m, n)).matVecMul
            (blockRead xs (j * n.toUSize)
              (by rw [hxs]; exact (USize.toNat_mul_toUSize_block j n nInner hj (by have := hfit.2.2.2.2.1; omega)).2)
              (by rw [hxs]; exact hfit.2.2.2.2.1) : SmallTensor R h(n)))[(⟨q - o.toNat * m, by omega⟩ : Fin m)]
      else ArrayType.get out q (by rw [hout]; exact hq) := by
  have hbe := (USize.toNat_mul_toUSize_block o m nOuter ho (by have := hfit.2.2.2.1; omega)).1
  simp only [blockStep]
  rw [get_blockWrites _ _ _ _ _ q (by rw [hout]; exact hq)]
  by_cases hb : o.toNat * m ≤ q ∧ q < o.toNat * m + m
  · rw [dite_eq_left (by rw [hbe]; exact hb), dite_eq_left hb]
    congr 1
    exact Fin.ext (by simp only [hbe])
  · rw [dite_eq_right (by rw [hbe]; exact hb), dite_eq_right hb]

/-- **The law of the scatter block step.** Position `q` of the output after the step at `(k, j)` with the
block `xo` of `x` is, in the block `j` (`j * n ≤ q < j * n + n`), component `q - j * n` of
`acc + (SmallTensor.transpose v).matVecMul xo`, with `acc` the block `j` of the output and `v` the stored
block `k`, both read before the write; every other position is unchanged. -/
theorem get_blockScatterStep (m n : Nat) {nOuter nInner nnz : Nat} (vals : Ks)
    (hvals : ArrayType.size vals = nnz * (m * n)) (hfit : BlockProductFit nOuter nInner nnz m n)
    (k j : USize) (hk : k.toNat < nnz) (hj : j.toNat < nInner) (xo : SmallTensor R h(m)) (out : Ks)
    (hout : ArrayType.size out = nInner * n) (q : Nat) (hq : q < nInner * n) :
    ArrayType.get (blockScatterStep m n vals hvals hfit k j hk hj xo out hout).1 q
        (by rw [Subtype.property (p := fun y : Ks => ArrayType.size y = nInner * n)]; exact hq) =
      if hb : j.toNat * n ≤ q ∧ q < j.toNat * n + n then
        ((blockRead out (j * n.toUSize)
            (by rw [hout]; exact (USize.toNat_mul_toUSize_block j n nInner hj (by have := hfit.2.2.2.2.1; omega)).2)
            (by rw [hout]; exact hfit.2.2.2.2.1) : SmallTensor R h(n)) +
          (SmallTensor.transpose (blockRead vals (k * (m * n).toUSize)
            (by
              rw [hvals]
              exact (USize.toNat_mul_toUSize_block k (m * n) nnz hk (by have := hfit.2.2.2.2.2; omega)).2)
            (by rw [hvals]; exact hfit.2.2.2.2.2) : SmallTensor R h(m, n))).matVecMul xo)[
            (⟨q - j.toNat * n, by omega⟩ : Fin n)]
      else ArrayType.get out q (by rw [hout]; exact hq) := by
  have hbe := (USize.toNat_mul_toUSize_block j n nInner hj (by have := hfit.2.2.2.2.1; omega)).1
  simp only [blockScatterStep]
  rw [get_blockWrites _ _ _ _ _ q (by rw [hout]; exact hq)]
  by_cases hb : j.toNat * n ≤ q ∧ q < j.toNat * n + n
  · rw [dite_eq_left (by rw [hbe]; exact hb), dite_eq_left hb]
    congr 1
    exact Fin.ext (by simp only [hbe])
  · rw [dite_eq_right (by rw [hbe]; exact hb), dite_eq_right hb]

end Steps

end CompressedLayout.Internal

end NumLean
