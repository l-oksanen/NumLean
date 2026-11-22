module

public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.IR.IndexLemmas
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.IR.MatrixLemmas
public import NumLean.Kernel.Lib.GemmTile
public import NumLean.Kernel.Lib.Internal.Update
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.ElemKernelLemmas

/-!
# The matrix product by tiles: the proofs

The theorems about the kernels and the launches of `Lib/GemmTile.lean`; `Lib/GemmTileLemmas.lean` lists the ones
to use.

* `Gemm.Lemmas.forLoop_mat`: a loop that adds one fused term to every entry of a matrix of sums;
* `Gemm.Lemmas.axisIndex_pair`: the indices of a work item of a launch over two axes;
* `gemmEntryA.Lemmas.evalAt_eq`: what a work item of `gemmEntryA` computes;
* `Gemm.Lemmas.tileStart_eq`, `Gemm.Lemmas.tile_of`: the start of a tile as a natural number, and the tile of an
  index;
* `Gemm.Lemmas.getElem_entries`: the entries of the product entry by entry, in every model.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A loop that adds one fused term to every entry of a matrix of sums: every entry is its fused fold. -/
theorem Gemm.Lemmas.forLoop_mat {tm tn : Nat} (f h : Fin tm → Fin tn → Int → R) (N : Nat) (m : Fin tm)
    (n : Fin tn) :
    (forLoop 0 N (fun i (acc : SmallTensor R h(tm, tn)) =>
        SmallTensor.ofFn2 fun a b => ROps.fma (f a b i) (h a b i) acc[(a, b)])
      (SmallTensor.ofFn2 fun _ _ => (0 : R)))[(m, n)]
      = Update.fmaSum (fun k => f m n (k : Int)) (fun k => h m n (k : Int)) N := by
  induction N with
  | zero =>
    show (SmallTensor.ofFn2 fun _ _ => (0 : R))[(m, n)] = 0
    exact SmallTensor.Lemmas.getElem_ofFn2 _ m.val n.val m.isLt n.isLt
  | succ N ih =>
    rw [NumLean.KernelLang.Lemmas.forLoop_succ, Int.zero_add]
    refine (SmallTensor.Lemmas.getElem_ofFn2 _ m.val n.val m.isLt n.isLt).trans ?_
    show ROps.fma _ _ _ = ROps.fma _ _ _
    rw [← ih]

/-- The indices of the work item `i J + j` of a launch over `I x J`. -/
theorem Gemm.Lemmas.axisIndex_pair (I J i j : Nat) (hj : j < J) :
    axisIndex [I, J] (i * J + j) 2 0 = i ∧ axisIndex [I, J] (i * J + j) 2 1 = j := by
  have hJ : 0 < J := by omega
  have h0 : axisStride [I, J] 2 0 = J := by simp [axisStride]
  have h1 : axisStride [I, J] 2 1 = 1 := by simp [axisStride]
  unfold axisIndex
  rw [h0, h1]
  constructor
  · simp only [↓reduceIte]
    rw [Nat.mul_comm, Nat.mul_add_div hJ, Nat.div_eq_of_lt hj, Nat.add_zero]
  · simp only [Nat.one_ne_zero, ↓reduceIte, Nat.div_one]
    show (i * J + j) % J = j
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- **What a work item of `gemmEntryA` computes**: for the entry `(i, j)` of an `I x J` launch, `alpha` times the
fused fold over `k`. -/
theorem gemmEntryA.Lemmas.evalAt_eq (K : Nat) (alpha : R) (A B : BufView R .real) (I J i j : Nat) (hj : j < J) :
    gemmEntryA.evalAt (R := R) ((K : Int), (alpha, ())) (A, (B, ())) (i * J + j) [I, J]
      = alpha * Update.fmaSum (fun k => A.read (((i * K + k : Nat) : Int)))
          (fun k => B.read (((k * J + j : Nat) : Int))) K := by
  simp only [gemmEntryA, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get, RBin.eval,
    IBin.eval, Expr.loadN, Prim.Lemmas.eval_call, EArgs.eval, Lib.fma]
  simp only [(Gemm.Lemmas.axisIndex_pair I J i j hj).1, (Gemm.Lemmas.axisIndex_pair I J i j hj).2,
    List.getD_cons_zero, List.getD_cons_succ]
  have key := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 ((K : Int) - 0).toNat
    (fun (ρ : Int × Int × Int × Unit) k (acc : R) =>
      ROps.fma (A.read (ρ.2.1 * (K : Int) + k)) (B.read (k * ρ.2.2.1 + ρ.1)) acc)
    (litNatVal 0, (j : Int), (i : Int), (J : Int), ())
  refine congrArg (alpha * ·) ((congrArg Prod.fst key).trans ?_)
  rw [Int.sub_zero, Int.toNat_natCast]
  refine (Update.Lemmas.forLoop_fmaSum _ _ K).trans ?_
  congr 1

omit [ROps R] [SmallTensorOps R Rt] in
/-- The start of a tile as a natural number, for tiles that fit the axis. -/
theorem Gemm.Lemmas.tileStart_eq (ext t a : Nat) (h : t ≤ ext) :
    Gemm.tileStart ext t a = ((min (a * t) (ext - t) : Nat) : Int) := by
  unfold Gemm.tileStart
  rw [← Nat.cast_mul, ← Nat.cast_sub h]
  generalize a * t = p
  split <;> omega

omit [ROps R] [SmallTensorOps R Rt] in
/-- The tile of an index and the position of the index in it: the tile `i / t` starts at or before `i`, less
than `t` before it, and is one of the `(ext + t - 1) / t` tiles. -/
theorem Gemm.Lemmas.tile_of (ext t i : Nat) (ht : 0 < t) (h : t ≤ ext) (hi : i < ext) :
    min (i / t * t) (ext - t) ≤ i ∧ i - min (i / t * t) (ext - t) < t ∧ i / t < (ext + t - 1) / t := by
  have h1 : i / t * t ≤ i := Nat.div_mul_le_self i t
  have h2 : i < i / t * t + t := by
    have := Nat.div_add_mod i t
    have := Nat.mod_lt i ht
    rw [Nat.mul_comm] at h1 ⊢
    omega
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.div_lt_iff_lt_mul ht]
  have e1 := Nat.div_add_mod (ext + t - 1) t
  have e2 := Nat.mod_lt (ext + t - 1) ht
  rw [Nat.mul_comm] at e1
  omega

section

variable {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

/-- **The entries of the product entry by entry, in every model**: `alpha` times the fused fold over `k` of the
products of the entries of the two row-major operands. -/
theorem Gemm.Lemmas.getElem_entries (I J K : Nat) (alpha : R) (A B : AnyBuf R .real) (i : Fin I)
    (j : Fin J) :
    (Gemm.entries I J K alpha A B)[(i, j)]
      = alpha * Update.fmaSum (fun k => A.view.read (((i.val * K + k : Nat) : Int)))
          (fun k => B.view.read (((k * J + j.val : Nat) : Int))) K := by
  unfold Gemm.entries
  refine (ElemKernel.Lemmas.getElem_run gemmEntryA _ _ (Fin I × Fin J) (i, j)).trans ?_
  have hg : (IndexType.toFin (i, j)).val = i.val * J + j.val := IndexType.val_toFin_pair i j
  show gemmEntryA.evalAt ((K : Int), (alpha, ())) (A.view, (B.view, ()))
    (IndexType.toFin (i, j)).val [I, J] = _
  rw [hg, gemmEntryA.Lemmas.evalAt_eq K alpha _ _ I J i.val j.val j.isLt]

end

end NumLean.KernelLang
