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

* `gemmTile.Lemmas.forLoop_mat`: a loop that adds one fused term to every entry of a matrix of sums;
* `gemmTile.Lemmas.evalAt_get`: the entry `(m, n)` of the tile of a work item of `gemmTile`;
* `gemmTile.Lemmas.axisIndex_pair`: the indices of a work item of a launch over two axes;
* `untile.Lemmas.evalAt_eq`, `untileA.Lemmas.evalAt_eq`, `gemmEntry.Lemmas.evalAt_eq`,
  `gemmEntryA.Lemmas.evalAt_eq`: what a work item of the other kernels computes;
* `gemmTile.Lemmas.start_eq`, `gemmTile.Lemmas.tile_of`: the start of a tile as a natural number, and the tile of
  an index;
* `Gemm.Lemmas.getElem_tiles`: the scalars of the launch of the tiles;
* `Gemm.Lemmas.getElem_tiled`, `Gemm.Lemmas.getElem_entries`: the entries of the two products, in every model.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A loop that adds one fused term to every entry of a matrix of sums: every entry is its fused fold. -/
theorem gemmTile.Lemmas.forLoop_mat {tm tn : Nat} (f h : Fin tm → Fin tn → Int → R) (N : Nat) (m : Fin tm)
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

/-- **What a work item of `gemmTile` computes**: the entry `(m, n)` of its tile is the fused fold of the `K` terms
`A[row0 + m, k] * B[k, col0 + n]` in the order of `k`, where the tile starts at the row `row0` and the column
`col0` (`gemmTile.start`) of the tile the work item is on the two axes of the launch. -/
theorem gemmTile.Lemmas.evalAt_get (tm tn : Nat) (I J K : Nat) (A B : BufView R .real) (g : Nat) (odims : List Nat)
    (m : Fin tm) (n : Fin tn) :
    ((gemmTile tm tn).evalAt (R := R) ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ())) g odims)[(m, n)]
      = Update.fmaSum
          (fun k => A.read ((gemmTile.start I tm (axisIndex odims g 2 0) + (m.val : Int)) * (K : Int) + (k : Int)))
          (fun k => B.read ((k : Int) * (J : Int) + (gemmTile.start J tn (axisIndex odims g 2 1) + (n.val : Int))))
          K := by
  simp only [gemmTile, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get, IBin.eval,
    Expr.loadN, Prim.Lemmas.eval_call, EArgs.eval, Lib.fma, NumLean.KernelLang.Expr.Lemmas.eval_ofFn2,
    NumLean.KernelLang.Expr.Lemmas.eval_matGet]
  have key := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 ((K : Int) - 0).toNat
    (fun (ρ : Int × Int × Int × Int × Unit) i (acc : SmallTensor R h(tm, tn)) =>
      SmallTensor.ofFn2 fun (a : Fin tm) (b : Fin tn) =>
        ROps.fma (A.read ((ρ.2.1 + (a.val : Int)) * (K : Int) + i)) (B.read (i * (J : Int) + (ρ.1 + (b.val : Int))))
          acc[(a, b)])
    (SmallTensor.ofFn2 fun _ _ => (litNatVal 0 : R), gemmTile.start J tn (axisIndex odims g 2 1),
      gemmTile.start I tm (axisIndex odims g 2 0), ((axisIndex odims g 2 1 : Nat) : Int),
      ((axisIndex odims g 2 0 : Nat) : Int), ())
  refine (congrArg (fun t : SmallTensor R h(tm, tn) × _ => t.1[(m, n)]) key).trans ?_
  rw [Int.sub_zero, Int.toNat_natCast]
  exact gemmTile.Lemmas.forLoop_mat _ _ K m n

/-- The indices of the work item `i J + j` of a launch over `I x J`. -/
theorem gemmTile.Lemmas.axisIndex_pair (I J i j : Nat) (hj : j < J) :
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

/-- **What a work item of `untileA` computes**: for the entry `(i, j)` of an `I x J` matrix, `alpha` times the scalar
of the tile `(i / tm, j / tn)` at the position of `(i, j)` in that tile. -/
theorem untileA.Lemmas.evalAt_eq (tm tn : Nat) (GX : Nat) (alpha : R) (T : BufView R .real) (I J i j : Nat)
    (hj : j < J) :
    (untileA tm tn).evalAt (R := R) ((GX : Int), (alpha, ())) (T, ()) (i * J + j) [I, J]
      = alpha * T.read (((((i / tm : Nat) : Int) * (GX : Int) + ((j / tn : Nat) : Int)) * (tm : Int)
          + ((i : Int) - gemmTile.start I tm (i / tm))) * (tn : Int) + ((j : Int) - gemmTile.start J tn (j / tn))) := by
  simp only [untileA, ElemKernel.evalAt, Body.eval, Expr.eval, Env.get, Bufs.get, IBin.eval, RBin.eval, Expr.loadN]
  simp only [(gemmTile.Lemmas.axisIndex_pair I J i j hj).1, (gemmTile.Lemmas.axisIndex_pair I J i j hj).2,
    gemmTile.start, Int.ofNat_tdiv, List.getD_cons_zero, List.getD_cons_succ]

/-- **What a work item of `untile` computes**: for the entry `(i, j)` of an `I x J` matrix, the scalar of the tile
`(i / tm, j / tn)` at the position of `(i, j)` in that tile. -/
theorem untile.Lemmas.evalAt_eq (tm tn : Nat) (GX : Nat) (T : BufView R .real) (I J i j : Nat) (hj : j < J) :
    (untile tm tn).evalAt (R := R) ((GX : Int), ()) (T, ()) (i * J + j) [I, J]
      = T.read (((((i / tm : Nat) : Int) * (GX : Int) + ((j / tn : Nat) : Int)) * (tm : Int)
          + ((i : Int) - gemmTile.start I tm (i / tm))) * (tn : Int) + ((j : Int) - gemmTile.start J tn (j / tn))) := by
  simp only [untile, ElemKernel.evalAt, Body.eval, Expr.eval, Env.get, Bufs.get, IBin.eval, Expr.loadN]
  simp only [(gemmTile.Lemmas.axisIndex_pair I J i j hj).1, (gemmTile.Lemmas.axisIndex_pair I J i j hj).2,
    gemmTile.start, Int.ofNat_tdiv, List.getD_cons_zero, List.getD_cons_succ]

/-- **What a work item of `gemmEntryA` computes**: for the entry `(i, j)` of an `I x J` launch, `alpha` times the
fused fold over `k`. -/
theorem gemmEntryA.Lemmas.evalAt_eq (K : Nat) (alpha : R) (A B : BufView R .real) (I J i j : Nat) (hj : j < J) :
    gemmEntryA.evalAt (R := R) ((K : Int), (alpha, ())) (A, (B, ())) (i * J + j) [I, J]
      = alpha * Update.fmaSum (fun k => A.read (((i * K + k : Nat) : Int)))
          (fun k => B.read (((k * J + j : Nat) : Int))) K := by
  simp only [gemmEntryA, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get, RBin.eval,
    IBin.eval, Expr.loadN, Prim.Lemmas.eval_call, EArgs.eval, Lib.fma]
  simp only [(gemmTile.Lemmas.axisIndex_pair I J i j hj).1, (gemmTile.Lemmas.axisIndex_pair I J i j hj).2,
    List.getD_cons_zero, List.getD_cons_succ]
  have key := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 ((K : Int) - 0).toNat
    (fun (ρ : Int × Int × Int × Unit) k (acc : R) =>
      ROps.fma (A.read (ρ.2.1 * (K : Int) + k)) (B.read (k * ρ.2.2.1 + ρ.1)) acc)
    (litNatVal 0, (j : Int), (i : Int), (J : Int), ())
  refine congrArg (alpha * ·) ((congrArg Prod.fst key).trans ?_)
  rw [Int.sub_zero, Int.toNat_natCast]
  refine (Update.Lemmas.forLoop_fmaSum _ _ K).trans ?_
  congr 1

/-- **What a work item of `gemmEntry` computes**: for the entry `(i, j)` of an `I x J` launch, the fused fold over
`k`. -/
theorem gemmEntry.Lemmas.evalAt_eq (K : Nat) (A B : BufView R .real) (I J i j : Nat) (hj : j < J) :
    gemmEntry.evalAt (R := R) ((K : Int), ()) (A, (B, ())) (i * J + j) [I, J]
      = Update.fmaSum (fun k => A.read (((i * K + k : Nat) : Int)))
          (fun k => B.read (((k * J + j : Nat) : Int))) K := by
  simp only [gemmEntry, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get,
    IBin.eval, Expr.loadN, Prim.Lemmas.eval_call, EArgs.eval, Lib.fma]
  simp only [(gemmTile.Lemmas.axisIndex_pair I J i j hj).1, (gemmTile.Lemmas.axisIndex_pair I J i j hj).2,
    List.getD_cons_zero, List.getD_cons_succ]
  have key := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 ((K : Int) - 0).toNat
    (fun (ρ : Int × Int × Int × Unit) k (acc : R) =>
      ROps.fma (A.read (ρ.2.1 * (K : Int) + k)) (B.read (k * ρ.2.2.1 + ρ.1)) acc)
    (litNatVal 0, (j : Int), (i : Int), (J : Int), ())
  refine (congrArg Prod.fst key).trans ?_
  rw [Int.sub_zero, Int.toNat_natCast]
  refine (Update.Lemmas.forLoop_fmaSum _ _ K).trans ?_
  congr 1

omit [ROps R] [SmallTensorOps R Rt] in
/-- The start of a tile as a natural number, for tiles that fit the axis. -/
theorem gemmTile.Lemmas.start_eq (ext t a : Nat) (h : t ≤ ext) :
    gemmTile.start ext t a = ((min (a * t) (ext - t) : Nat) : Int) := by
  unfold gemmTile.start
  rw [← Nat.cast_mul, ← Nat.cast_sub h]
  generalize a * t = p
  split <;> omega

omit [ROps R] [SmallTensorOps R Rt] in
/-- The tile of an index and the position of the index in it: the tile `i / t` starts at or before `i`, less
than `t` before it, and is one of the `(ext + t - 1) / t` tiles. -/
theorem gemmTile.Lemmas.tile_of (ext t i : Nat) (ht : 0 < t) (h : t ≤ ext) (hi : i < ext) :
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

/-- **The scalars of the launch of the tiles**: the scalar `(m, n)` of the tile `(gy, gx)` of `Gemm.tiles`, at the
position `tm tn (gy GX + gx) + (m tn + n)` with `GX = ⌈J / tn⌉` columns of tiles, is the fused fold over `k` of
the products of the entries of the row `start + m` of `A` and the column `start + n` of `B`. For every extent. -/
theorem Gemm.Lemmas.getElem_tiles (tm tn I J K : Nat) {an bn : Nat} (A : Tensor R (Fin an)) (B : Tensor R (Fin bn))
    (gy gx : Nat) (hgy : gy < (I + tm - 1) / tm) (hgx : gx < (J + tn - 1) / tn) (m : Fin tm) (n : Fin tn)
    (hp : tm * tn * (gy * ((J + tn - 1) / tn) + gx) + (m.val * tn + n.val)
      < axesSize [(I + tm - 1) / tm, (J + tn - 1) / tn] * (tm * tn)) :
    (Gemm.tiles tm tn I J K A B)[(⟨tm * tn * (gy * ((J + tn - 1) / tn) + gx) + (m.val * tn + n.val), hp⟩ : Fin _)]
      = Update.fmaSum
          (fun k => (AnyBuf.ofTensor A).view.read ((gemmTile.start I tm gy + (m.val : Int)) * (K : Int) + (k : Int)))
          (fun k => (AnyBuf.ofTensor B).view.read ((k : Int) * (J : Int) + (gemmTile.start J tn gx + (n.val : Int))))
          K := by
  have hg : gy * ((J + tn - 1) / tn) + gx < axesSize [(I + tm - 1) / tm, (J + tn - 1) / tn] := by
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right hgy hgx
  have hc : m.val * tn + n.val < (Ty.mat tm tn).outWidth := Nat.mul_add_lt_mul_of_lt_of_lt_right m.isLt n.isLt
  have h := ElemKernel.Lemmas.getElem_runFlat (gemmTile tm tn) ((I : Int), ((J : Int), ((K : Int), ())))
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor B, ())) [(I + tm - 1) / tm, (J + tn - 1) / tn] _ _ hg hc
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · have hs : ∀ v : SmallTensor R h(tm, tn), Ty.scalar (R := R) (.mat tm tn) v (m.val * tn + n.val) = v[(m, n)] := by
      intro v
      show (if h : m.val * tn + n.val < tm * tn then SmallTensor.getFlat v ⟨m.val * tn + n.val, h⟩ else 0) = _
      have hlt : m.val * tn + n.val < tm * tn := Nat.mul_add_lt_mul_of_lt_of_lt_right m.isLt n.isLt
      simp only [hlt, ↓reduceDIte]
      show v.get (SmallTensor.unflatten (SmallTensor.flatIndex (FinHTuple.ix2 m n))) = _
      rw [SmallTensor.Lemmas.unflatten_flatIndex]
      rfl
    rw [hs]
    show ((gemmTile tm tn).evalAt ((I : Int), ((J : Int), ((K : Int), ())))
      ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor B).view, ())) (gy * ((J + tn - 1) / tn) + gx)
      [(I + tm - 1) / tm, (J + tn - 1) / tn])[(m, n)] = _
    rw [gemmTile.Lemmas.evalAt_get, (gemmTile.Lemmas.axisIndex_pair _ _ gy gx hgx).1,
      (gemmTile.Lemmas.axisIndex_pair _ _ gy gx hgx).2]

/-- **The entries of the product by tiles, in every model**: `alpha` times the fused fold over `k` of the products
of the entries of the two row-major operands. -/
theorem Gemm.Lemmas.getElem_tiled (tm tn I J K : Nat) (htm : 0 < tm) (htn : 0 < tn) (hI : tm ≤ I) (hJ : tn ≤ J)
    (alpha : R) {an bn : Nat} (A : Tensor R (Fin an)) (B : Tensor R (Fin bn)) (i : Fin I) (j : Fin J) :
    (Gemm.tiled tm tn I J K alpha A B)[(i, j)]
      = alpha * Update.fmaSum (fun k => (AnyBuf.ofTensor A).view.read (((i.val * K + k : Nat) : Int)))
          (fun k => (AnyBuf.ofTensor B).view.read (((k * J + j.val : Nat) : Int))) K := by
  unfold Gemm.tiled
  refine (ElemKernel.Lemmas.getElem_run (untileA tm tn) _ _ (Fin I × Fin J) (i, j)).trans ?_
  obtain ⟨hr1, hr2, hr3⟩ := gemmTile.Lemmas.tile_of I tm i.val htm hI i.isLt
  obtain ⟨hc1, hc2, hc3⟩ := gemmTile.Lemmas.tile_of J tn j.val htn hJ j.isLt
  let m : Fin tm := ⟨i.val - min (i.val / tm * tm) (I - tm), hr2⟩
  let n : Fin tn := ⟨j.val - min (j.val / tn * tn) (J - tn), hc2⟩
  have hg : (IndexType.toFin (i, j)).val = i.val * J + j.val := IndexType.val_toFin_pair i j
  show (untileA tm tn).evalAt ((((J + tn - 1) / tn : Nat) : Int), (alpha, ()))
    ((AnyBuf.ofTensor (Gemm.tiles tm tn I J K A B)).view, ()) (IndexType.toFin (i, j)).val [I, J] = _
  rw [hg, untileA.Lemmas.evalAt_eq tm tn _ alpha _ I J i.val j.val j.isLt,
    gemmTile.Lemmas.start_eq I tm _ hI, gemmTile.Lemmas.start_eq J tn _ hJ]
  congr 1
  have hlt : tm * tn * (i.val / tm * ((J + tn - 1) / tn) + j.val / tn) + (m.val * tn + n.val)
      < axesSize [(I + tm - 1) / tm, (J + tn - 1) / tn] * (tm * tn) := by
    have hg' : i.val / tm * ((J + tn - 1) / tn) + j.val / tn < axesSize [(I + tm - 1) / tm, (J + tn - 1) / tn] := by
      exact Nat.mul_add_lt_mul_of_lt_of_lt_right hr3 hc3
    exact ElemKernel.Lemmas.scalar_lt hg' (Nat.mul_add_lt_mul_of_lt_of_lt_right m.isLt n.isLt)
  -- the position read is the scalar `(m, n)` of the tile `(i / tm, j / tn)`
  have hpos : ((((i.val / tm : Nat) : Int) * (((J + tn - 1) / tn : Nat) : Int) + ((j.val / tn : Nat) : Int)) * (tm : Int)
        + ((i.val : Int) - ((min (i.val / tm * tm) (I - tm) : Nat) : Int))) * (tn : Int)
        + ((j.val : Int) - ((min (j.val / tn * tn) (J - tn) : Nat) : Int))
      = ((tm * tn * (i.val / tm * ((J + tn - 1) / tn) + j.val / tn) + (m.val * tn + n.val) : Nat) : Int) := by
    show _ = ((tm * tn * (i.val / tm * ((J + tn - 1) / tn) + j.val / tn)
      + ((i.val - min (i.val / tm * tm) (I - tm)) * tn + (j.val - min (j.val / tn * tn) (J - tn))) : Nat) : Int)
    push_cast [Nat.cast_sub hr1, Nat.cast_sub hc1]
    ring
  rw [hpos]
  refine (AnyBuf.Lemmas.read_ofTensor (Gemm.tiles tm tn I J K A B) ⟨_, hlt⟩).trans ?_
  rw [Gemm.Lemmas.getElem_tiles tm tn I J K A B _ _ hr3 hc3 m n hlt, gemmTile.Lemmas.start_eq I tm _ hI,
    gemmTile.Lemmas.start_eq J tn _ hJ]
  have ei : ((min (i.val / tm * tm) (I - tm) : Nat) : Int) + ((m.val : Nat) : Int) = (i.val : Int) := by
    show ((min (i.val / tm * tm) (I - tm) : Nat) : Int) + ((i.val - min (i.val / tm * tm) (I - tm) : Nat) : Int) = _
    omega
  have ej : ((min (j.val / tn * tn) (J - tn) : Nat) : Int) + ((n.val : Nat) : Int) = (j.val : Int) := by
    show ((min (j.val / tn * tn) (J - tn) : Nat) : Int) + ((j.val - min (j.val / tn * tn) (J - tn) : Nat) : Int) = _
    omega
  rw [ei, ej]
  congr 1

/-- **The entries of the product entry by entry, in every model**: as `Gemm.Lemmas.getElem_tiled`. -/
theorem Gemm.Lemmas.getElem_entries (I J K : Nat) (alpha : R) {an bn : Nat} (A : Tensor R (Fin an))
    (B : Tensor R (Fin bn)) (i : Fin I) (j : Fin J) :
    (Gemm.entries I J K alpha A B)[(i, j)]
      = alpha * Update.fmaSum (fun k => (AnyBuf.ofTensor A).view.read (((i.val * K + k : Nat) : Int)))
          (fun k => (AnyBuf.ofTensor B).view.read (((k * J + j.val : Nat) : Int))) K := by
  unfold Gemm.entries
  refine (ElemKernel.Lemmas.getElem_run gemmEntryA _ _ (Fin I × Fin J) (i, j)).trans ?_
  have hg : (IndexType.toFin (i, j)).val = i.val * J + j.val := IndexType.val_toFin_pair i j
  show gemmEntryA.evalAt ((K : Int), (alpha, ())) ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor B).view, ()))
    (IndexType.toFin (i, j)).val [I, J] = _
  rw [hg, gemmEntryA.Lemmas.evalAt_eq K alpha _ _ I J i.val j.val j.isLt]

end

end NumLean.KernelLang
