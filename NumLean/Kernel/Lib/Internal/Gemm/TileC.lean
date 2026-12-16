/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.IR.IndexLemmas
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.IR.MatrixLemmas
public import NumLean.Kernel.Lib.Gemm.TileC
public import NumLean.Kernel.Lib.Internal.Update
public import NumLean.Kernel.Run.Internal.GroupState
public import NumLean.Kernel.Run.StoresLemmas
public import NumLean.Kernel.Run.LaunchLemmas

/-!
# The tiles stored into the product: the proofs

The theorems about `gemmTileC` (`Lib/Gemm/TileC.lean`), in the namespace `Gemm.Internal`;
`Lib/Gemm/TileCLemmas.lean` lists the ones to use.

The step of the kernel is one statement: the starts of the tile, the sums from zero, the loop over `k`, the
stores. Its parts have names here (`Gemm.tileCLoop`, `Gemm.tileCPut`, with `tileCDest`, `tileCVal`, `tileCFull`,
`tileCOwn`; `Internal.tileC_step0_eq` is `rfl`), so each has its own lemma:

* `writes_forRange_assign`, `tileCLoop_eval`: the loop issues no store and adds one fused term to every sum;
* `tileCPut_writes`: the stores, from the sums: the entries that no tile before this one has;
* `tileC_step_writes`, `evalGroup_tileC`: what the step and a group store (`Gemm.tileCStores`);
* `outStores_tileC`: the stores of a launch;
* `start_le`, `tile_unique`, `pos_inj_int`, `axisIndex_tileC`: the arithmetic of the tiles;
* `tileC_stepsSafe`, `tileC_independent`: the launch is independent;
* `tileC_store_mem`: every entry of the product is stored;
* `forLoop_mat`, `axisIndex_pair`, `tileStart_eq`, `tile_of`: a loop that adds one fused term to every entry of a
  matrix of sums, the indices of a work item of a launch over two axes, the start of a tile as a natural number
  and the tile of an index (also used by the complex strips, `Complex/Internal/Strip.lean`);
* `axisIndex_triple`, `axisIndex_of_triple`, `axisIndex_triple_inj`, `div_mod_mul_add`: the indices of a group of
  a launch over three axes (the batch, the columns and the rows of tiles);
* `batch_pos_split`, `batch_pos_lt`, `pos_inj_batch`: the positions of a row-major batch of matrices.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor
open NumLean.KernelLang.Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-! ### The arithmetic of the tiles -/

/-- A loop that adds one fused term to every entry of a matrix of sums: every entry is its fused fold. -/
theorem Gemm.Internal.forLoop_mat {tm tn : Nat} (f h : Fin tm → Fin tn → Int → R) (N : Nat) (m : Fin tm)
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
theorem Gemm.Internal.axisIndex_pair (I J i j : Nat) (hj : j < J) :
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

omit [ROps R] [SmallTensorOps R Rt] in
/-- The start of a tile as a natural number, for tiles that fit the axis. -/
theorem Gemm.Internal.tileStart_eq (ext t a : Nat) (h : t ≤ ext) :
    Gemm.tileStart ext t a = ((min (a * t) (ext - t) : Nat) : Int) := by
  unfold Gemm.tileStart
  rw [← Nat.cast_mul, ← Nat.cast_sub h]
  generalize a * t = p
  split <;> omega

omit [ROps R] [SmallTensorOps R Rt] in
/-- The tile of an index and the position of the index in it: the tile `i / t` starts at or before `i`, less
than `t` before it, and is one of the `(ext + t - 1) / t` tiles. -/
theorem Gemm.Internal.tile_of (ext t i : Nat) (ht : 0 < t) (h : t ≤ ext) (hi : i < ext) :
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

omit [ROps R] [SmallTensorOps R Rt] in
/-- The two indices of the group `g` of a grid of `GX x GY` groups. -/
theorem Gemm.Internal.axisIndex_tileC (GX GY g : Nat) :
    axisIndex [GX, GY] g 2 0 = g / GY ∧ axisIndex [GX, GY] g 2 1 = g % GY := by
  refine ⟨?_, ?_⟩ <;> simp [axisIndex, axisStride]

omit [ROps R] [SmallTensorOps R Rt] in
/-- The indices of the group `g` of a launch over three axes. -/
theorem Gemm.Internal.axisIndex_triple (N GX GY g : Nat) :
    axisIndex [N, GX, GY] g 3 0 = g / (GX * GY) ∧ axisIndex [N, GX, GY] g 3 1 = g / GY % GX
      ∧ axisIndex [N, GX, GY] g 3 2 = g % GY := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [axisIndex, axisStride, List.range']

omit [ROps R] [SmallTensorOps R Rt] in
/-- The quotient and the remainder of `q M + r` for `r < M`. -/
theorem Gemm.Internal.div_mod_mul_add (q r M : Nat) (h : r < M) : (q * M + r) / M = q ∧ (q * M + r) % M = r :=
  have hM : 0 < M := by omega
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt h, Nat.zero_add],
   by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]⟩

omit [ROps R] [SmallTensorOps R Rt] in
/-- The indices of the work item `(b GX + x) GY + y` of a launch over `N x GX x GY`. -/
theorem Gemm.Internal.axisIndex_of_triple (N GX GY b x y : Nat) (hx : x < GX) (hy : y < GY) :
    axisIndex [N, GX, GY] ((b * GX + x) * GY + y) 3 0 = b ∧ axisIndex [N, GX, GY] ((b * GX + x) * GY + y) 3 1 = x
      ∧ axisIndex [N, GX, GY] ((b * GX + x) * GY + y) 3 2 = y := by
  obtain ⟨h0, h1, h2⟩ := Gemm.Internal.axisIndex_triple N GX GY ((b * GX + x) * GY + y)
  obtain ⟨e1, e2⟩ := Gemm.Internal.div_mod_mul_add (b * GX + x) y GY hy
  obtain ⟨e3, e4⟩ := Gemm.Internal.div_mod_mul_add b x GX hx
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, Nat.mul_comm GX GY, ← Nat.div_div_eq_div_mul, e1, e3]
  · rw [h1, e1, e4]
  · rw [h2, e2]

omit [ROps R] [SmallTensorOps R Rt] in
/-- Two groups of a launch over three axes with the same three indices are the same group. -/
theorem Gemm.Internal.axisIndex_triple_inj (N GX GY g g' : Nat)
    (h0 : axisIndex [N, GX, GY] g 3 0 = axisIndex [N, GX, GY] g' 3 0)
    (h1 : axisIndex [N, GX, GY] g 3 1 = axisIndex [N, GX, GY] g' 3 1)
    (h2 : axisIndex [N, GX, GY] g 3 2 = axisIndex [N, GX, GY] g' 3 2) : g = g' := by
  obtain ⟨a0, a1, a2⟩ := Gemm.Internal.axisIndex_triple N GX GY g
  obtain ⟨b0, b1, b2⟩ := Gemm.Internal.axisIndex_triple N GX GY g'
  rw [a0, b0] at h0
  rw [a1, b1] at h1
  rw [a2, b2] at h2
  have hd : ∀ x : Nat, x / GY = x / (GX * GY) * GX + x / GY % GX := fun x => by
    rw [Nat.mul_comm GX GY, ← Nat.div_div_eq_div_mul]
    exact (Nat.div_add_mod' (x / GY) GX).symm
  rw [← Nat.div_add_mod' g GY, ← Nat.div_add_mod' g' GY, hd g, hd g', h0, h1, h2]

omit [ROps R] [SmallTensorOps R Rt] in
/-- A position of a row-major batch of `N` matrices `I x J` is the entry `(i, j)` of a matrix `b`. -/
theorem Gemm.Internal.batch_pos_split (N I J d : Nat) (h : d < N * (I * J)) :
    ∃ b i j, b < N ∧ i < I ∧ j < J ∧ b * (I * J) + (i * J + j) = d := by
  have hIJ : 0 < I * J := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at h; omega
  have hJ : 0 < J := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hIJ; omega
  refine ⟨d / (I * J), d % (I * J) / J, d % (I * J) % J, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h),
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm J I]; exact Nat.mod_lt _ hIJ), Nat.mod_lt _ hJ, ?_⟩
  rw [Nat.div_add_mod' (d % (I * J)) J, Nat.div_add_mod' d (I * J)]

omit [ROps R] [SmallTensorOps R Rt] in
/-- The entry `(i, j)` of the matrix `b` of a row-major batch of `N` matrices `I x J` is inside the batch. -/
theorem Gemm.Internal.batch_pos_lt {N I J b i j : Nat} (hb : b < N) (hi : i < I) (hj : j < J) :
    b * (I * J) + (i * J + j) < N * (I * J) :=
  Nat.mul_add_lt_mul_of_lt_of_lt_right hb (Nat.mul_add_lt_mul_of_lt_of_lt_right hi hj)

namespace Gemm

/-! ### The statements of the step, by name -/

/-- The private variables of the work item of `gemmTileC`: `(acc, col0, row0, tb, ty, tx)`. -/
abbrev TileCPriv (tm tn : Nat) : List Ty := Ty.mat tm tn :: Ty.int :: Ty.int :: counters 3

/-- The signature of the step of `gemmTileC`. -/
abbrev TileCStep : Sig := stepSig tileCSig [] 0

/-- The loop over `k` of `gemmTileC`: every sum takes its term. -/
def tileCLoop (tm tn : Nat) : Stmt TileCStep (TileCPriv tm tn) :=
  Stmt.forRange (Expr.litInt 0) (Expr.param Var.here.there.there.there)
    (Stmt.assign Var.here.there
      (Expr.ofFn2 fun m n =>
        Lib.fma.call
          (Expr.loadN Var.here
              [Expr.ibin IBin.add
                  (Expr.ibin IBin.add
                    (Expr.ibin IBin.add (Expr.param Var.here.there.there.there.there.there) (Expr.ibin IBin.mul (Expr.gaxis 3 0) (Expr.param Var.here.there.there.there.there.there.there)))
                    (Expr.ibin IBin.mul
                      (Expr.ibin IBin.add (Expr.var Var.here.there.there.there) (Expr.litInt ((m.val : Nat) : Int)))
                      (Expr.param Var.here.there.there.there.there.there.there.there)))
                  (Expr.ibin IBin.mul (Expr.var Var.here) (Expr.param Var.here.there.there.there.there.there.there.there.there))],
            Expr.loadN Var.here.there
              [Expr.ibin IBin.add
                  (Expr.ibin IBin.add
                    (Expr.ibin IBin.add
                      (Expr.ibin IBin.add
                        (Expr.ibin IBin.add (Expr.param Var.here.there.there.there.there.there.there.there.there.there) (Expr.ibin IBin.mul (Expr.gaxis 3 0) (Expr.param Var.here.there.there.there.there.there.there.there.there.there.there)))
                        (Expr.ibin IBin.mul (Expr.gaxis 3 1) (Expr.param Var.here.there.there.there.there.there.there.there.there.there.there.there)))
                      (Expr.ibin IBin.mul (Expr.var Var.here) (Expr.param Var.here.there.there.there.there.there.there.there.there.there.there.there.there)))
                    (Expr.ibin IBin.mul (Expr.var Var.here.there.there) (Expr.param Var.here.there.there.there.there.there.there.there.there.there.there.there.there.there)))
                  (Expr.litInt ((n.val : Nat) : Int))],
            (Expr.var Var.here.there).matGet m.val n.val, PUnit.unit)))

/-- The position of the entry `(m, n)` of the tile in the product. -/
def tileCDest (tm tn : Nat) (m : Fin tm) (n : Fin tn) : Expr TileCStep (TileCPriv tm tn) .int :=
  Expr.ibin IBin.add
    (Expr.ibin IBin.add
      (Expr.ibin IBin.mul (Expr.gaxis 3 0) (Expr.ibin IBin.mul (Expr.param Var.here.there) (Expr.param Var.here.there.there)))
      (Expr.ibin IBin.mul (Expr.ibin IBin.add (Expr.var Var.here.there.there) (Expr.litInt ((m.val : Nat) : Int)))
        (Expr.param Var.here.there.there)))
    (Expr.ibin IBin.add (Expr.var Var.here.there) (Expr.litInt ((n.val : Nat) : Int)))

/-- The value stored for the entry `(m, n)` of the tile. -/
def tileCVal (tm tn : Nat) (m : Fin tm) (n : Fin tn) : Expr TileCStep (TileCPriv tm tn) .real :=
  Expr.rbin RBin.mul (Expr.param Var.here.there.there.there.there) ((Expr.var Var.here).matGet m.val n.val)

/-- The tile is not moved inward. -/
def tileCFull (tm tn : Nat) : Expr TileCStep (TileCPriv tm tn) .bool :=
  (Expr.icmp Cmp.le (Expr.ibin IBin.mul (Expr.gaxis 3 2) (Expr.litInt (tm : Int)))
      (Expr.ibin IBin.sub (Expr.param Var.here.there) (Expr.litInt (tm : Int)))).and
    (Expr.icmp Cmp.le (Expr.ibin IBin.mul (Expr.gaxis 3 1) (Expr.litInt (tn : Int)))
      (Expr.ibin IBin.sub (Expr.param Var.here.there.there) (Expr.litInt (tn : Int))))

/-- No tile before this one has the entry `(m, n)`. -/
def tileCOwn (tm tn : Nat) (m : Fin tm) (n : Fin tn) : Expr TileCStep (TileCPriv tm tn) .bool :=
  (Expr.icmp Cmp.le (Expr.ibin IBin.mul (Expr.gaxis 3 2) (Expr.litInt (tm : Int)))
      (Expr.ibin IBin.add (Expr.var Var.here.there.there) (Expr.litInt ((m.val : Nat) : Int)))).and
    (Expr.icmp Cmp.le (Expr.ibin IBin.mul (Expr.gaxis 3 1) (Expr.litInt (tn : Int)))
      (Expr.ibin IBin.add (Expr.var Var.here.there) (Expr.litInt ((n.val : Nat) : Int))))

/-- The stores of `gemmTileC`. -/
def tileCPut (tm tn : Nat) : Stmt TileCStep (TileCPriv tm tn) :=
  Stmt.ite (tileCFull tm tn)
    (Stmt.seqOf (List.ofFn fun m => Stmt.seqOf (List.ofFn fun n =>
      Stmt.store Var.here (tileCDest tm tn m n) (tileCVal tm tn m n))))
    (Stmt.seqOf (List.ofFn fun m => Stmt.seqOf (List.ofFn fun n =>
      Stmt.ite (tileCOwn tm tn m n) (Stmt.store Var.here (tileCDest tm tn m n) (tileCVal tm tn m n)) Stmt.skip)))

/-- The step of `gemmTileC` is the start of the tile, the sums from zero, the loop and the stores. -/
theorem Internal.tileC_step0_eq (tm tn : Nat) :
    gemmTileC.step0 tm tn
      = (Stmt.assign Var.here.there.there
          (Expr.ibin IBin.min (Expr.ibin IBin.sub (Expr.param Var.here.there) (Expr.litInt (tm : Int)))
            (Expr.ibin IBin.mul (Expr.gaxis 3 2) (Expr.litInt (tm : Int))))).seq
        ((Stmt.assign Var.here.there
            (Expr.ibin IBin.min (Expr.ibin IBin.sub (Expr.param Var.here.there.there) (Expr.litInt (tn : Int)))
              (Expr.ibin IBin.mul (Expr.gaxis 3 1) (Expr.litInt (tn : Int))))).seq
          ((Stmt.assign Var.here (Expr.ofFn2 fun _m _n => Expr.litNat 0)).seq
            ((tileCLoop tm tn).seq (tileCPut tm tn)))) := rfl

/-! ### What the statements compute -/

/-- A loop of one assignment issues no store. -/
theorem Internal.writes_forRange_assign {S : Sig} {Γ : List Ty} {τ : Ty} (lo hi : Expr S Γ .int)
    (v : Var (Ty.int :: Γ) τ) (e : Expr S (Ty.int :: Γ) τ) (c : Ctx R S) (ρ : Env R Γ) :
    (Stmt.forRange lo hi (Stmt.assign v e)).writes c ρ = [] :=
  congrArg Prod.snd
    (NumLean.KernelLang.Lemmas.forLoop_writes_nil _ _ (fun i ρ => ((Stmt.assign v e).eval c (i, ρ)).2) ρ)

/-- **The loop of `gemmTileC`** adds, for every `k` below `K` in order, one fused term to every sum; the starts of
the tile are not changed. The operands are read through their strides, in the matrix of the batch of the group
(`B` also in the column of tiles of the group). -/
theorem Internal.tileCLoop_eval (tm tn I J K NB GX GY g : Nat) (alpha : R) (ao ab ar ac bo bb bg br bq : Int)
    (A B : BufView R .real) (sh : Bufs R []) (lid : Nat) (acc0 : SmallTensor R h(tm, tn)) (c0 r0 : Int)
    (tl : Env R (counters 3)) :
    (tileCLoop tm tn).eval (stepCtx [NB, GX, GY] ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ())) g () sh lid) (acc0, (c0, (r0, tl)))
      = (forLoop 0 K (fun i (acc : SmallTensor R h(tm, tn)) =>
            SmallTensor.ofFn2 fun (a : Fin tm) (b : Fin tn) =>
              ROps.fma (A.read (ao + ((axisIndex [NB, GX, GY] g 3 0 : Nat) : Int) * ab + (r0 + (a.val : Int)) * ar + i * ac))
                (B.read (bo + ((axisIndex [NB, GX, GY] g 3 0 : Nat) : Int) * bb + ((axisIndex [NB, GX, GY] g 3 1 : Nat) : Int) * bg + i * br + c0 * bq + (b.val : Int)))
                acc[(a, b)]) acc0, (c0, (r0, tl))) := by
  simp only [tileCLoop, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get, IBin.eval, Expr.loadN,
    Prim.Lemmas.eval_call, EArgs.eval, Lib.fma, NumLean.KernelLang.Expr.Lemmas.eval_ofFn2,
    NumLean.KernelLang.Expr.Lemmas.eval_matGet, stepCtx, Env.append, Bufs.append]
  have key := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 ((K : Int) - 0).toNat
    (fun (ρ : Int × Int × Env R (counters 3)) i (acc : SmallTensor R h(tm, tn)) =>
      SmallTensor.ofFn2 fun (a : Fin tm) (b : Fin tn) =>
        ROps.fma (A.read (ao + ((axisIndex [NB, GX, GY] g 3 0 : Nat) : Int) * ab + (ρ.2.1 + (a.val : Int)) * ar + i * ac))
          (B.read (bo + ((axisIndex [NB, GX, GY] g 3 0 : Nat) : Int) * bb + ((axisIndex [NB, GX, GY] g 3 1 : Nat) : Int) * bg + i * br + ρ.1 * bq + (b.val : Int)))
          acc[(a, b)])
    (acc0, (c0, (r0, tl)))
  refine key.trans ?_
  rw [Int.sub_zero, Int.toNat_natCast]

/-- **The stores of `gemmTileC`**, from the sums `acc` of the tile of the group `g`, which starts at the row `r0`
and the column `c0` of `Gemm.tileStart`: `alpha` times the sum of every entry that no tile before this one has, at
its position of the product of the batch. A tile that is not moved inward has all its entries. -/
theorem Internal.tileCPut_writes (tm tn I J K NB GX GY g : Nat) (alpha : R) (ao ab ar ac bo bb bg br bq : Int)
    (A B : BufView R .real) (sh : Bufs R []) (lid : Nat) (acc : SmallTensor R h(tm, tn))
    (tl : Env R (counters 3)) :
    Write.toOuts (S := tileCSig)
        ((tileCPut tm tn).writes (stepCtx [NB, GX, GY] ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ())) g () sh lid)
          (acc, (Gemm.tileStart J tn (axisIndex [NB, GX, GY] g 3 1), (Gemm.tileStart I tm (axisIndex [NB, GX, GY] g 3 2), tl))))
      = (List.finRange tm).flatMap fun (m : Fin tm) => (List.finRange tn).flatMap fun (n : Fin tn) =>
          if ((axisIndex [NB, GX, GY] g 3 2 : Nat) : Int) * (tm : Int) ≤ Gemm.tileStart I tm (axisIndex [NB, GX, GY] g 3 2) + (m.val : Int)
              ∧ ((axisIndex [NB, GX, GY] g 3 1 : Nat) : Int) * (tn : Int) ≤ Gemm.tileStart J tn (axisIndex [NB, GX, GY] g 3 1) + (n.val : Int) then
            [({ τ := .real, target := .here,
                idx := ((axisIndex [NB, GX, GY] g 3 0 : Nat) : Int) * ((I : Int) * (J : Int)) + (Gemm.tileStart I tm (axisIndex [NB, GX, GY] g 3 2) + (m.val : Int)) * (J : Int)
                  + (Gemm.tileStart J tn (axisIndex [NB, GX, GY] g 3 1) + (n.val : Int)),
                val := alpha * acc[(m, n)] } : Write R [.real])]
          else [] := by
  generalize hr0 : Gemm.tileStart I tm (axisIndex [NB, GX, GY] g 3 2) = r0
  generalize hc0 : Gemm.tileStart J tn (axisIndex [NB, GX, GY] g 3 1) = c0
  unfold tileCPut
  simp only [Stmt.writes]
  cases hfull : (tileCFull tm tn).eval (stepCtx [NB, GX, GY] ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ())) g () sh lid) (acc, (c0, (r0, tl)))
  · simp only [Bool.cond_false]
    rw [Stmt.Lemmas.writes_seqOf_ofFn _ _ _ (fun _ => by stmt_noassign)]
    simp only [Write.toOuts, List.filterMap_flatMap]
    refine List.flatMap_congr fun m _ => ?_
    rw [Stmt.Lemmas.writes_seqOf_ofFn _ _ _ (fun _ => by stmt_noassign)]
    simp only [List.filterMap_flatMap]
    refine List.flatMap_congr fun n _ => ?_
    simp [tileCOwn, tileCDest, tileCVal, Stmt.writes, Expr.eval, Env.get, Cmp.evalInt, IBin.eval, RBin.eval, stepCtx,
      Env.append]
    split
    · rename_i h
      simp [Var.split, Expr.Lemmas.eval_matGet, Expr.eval, Env.get]
      exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
    · rename_i h
      simp [Var.split]
      intro h1
      exact Int.not_le.mp fun h2 => h ⟨decide_eq_true h1, decide_eq_true h2⟩
  · simp [tileCFull, Expr.eval, Env.get, Cmp.evalInt, IBin.eval, stepCtx, Env.append] at hfull
    have hf : ((axisIndex [NB, GX, GY] g 3 2 : Nat) : Int) * (tm : Int) ≤ (I : Int) - (tm : Int)
        ∧ ((axisIndex [NB, GX, GY] g 3 1 : Nat) : Int) * (tn : Int) ≤ (J : Int) - (tn : Int) :=
      ⟨of_decide_eq_true hfull.1, of_decide_eq_true hfull.2⟩
    -- the tile is not moved inward: it starts at its own row and column
    have hr : r0 = ((axisIndex [NB, GX, GY] g 3 2 : Nat) : Int) * (tm : Int) := by
      rw [← hr0]
      unfold Gemm.tileStart
      split <;> omega
    have hc : c0 = ((axisIndex [NB, GX, GY] g 3 1 : Nat) : Int) * (tn : Int) := by
      rw [← hc0]
      unfold Gemm.tileStart
      split <;> omega
    simp only [Bool.cond_true]
    rw [Stmt.Lemmas.writes_seqOf_ofFn _ _ _ (fun _ => by stmt_noassign)]
    simp only [Write.toOuts, List.filterMap_flatMap]
    refine List.flatMap_congr fun m _ => ?_
    rw [Stmt.Lemmas.writes_seqOf_ofFn _ _ _ (fun _ => by stmt_noassign)]
    simp only [List.filterMap_flatMap]
    refine List.flatMap_congr fun n _ => ?_
    split
    · simp [tileCDest, tileCVal, Stmt.writes, Expr.eval, Env.get, IBin.eval, RBin.eval, stepCtx, Env.append, Var.split,
        Expr.Lemmas.eval_matGet]
    · rename_i h
      exact absurd ⟨by omega, by omega⟩ h

omit [ROps R] [SmallTensorOps R Rt] in
/-- The start of a tile as the kernel `gemmTileC` writes it, the bound by the extent first. -/
theorem Internal.start_swap (ext t a : Nat) :
    (if (a : Int) * (t : Int) < (ext : Int) - (t : Int) then (a : Int) * (t : Int) else (ext : Int) - (t : Int))
      = Gemm.tileStart ext t a := by
  unfold Gemm.tileStart
  generalize (a : Int) * (t : Int) = p
  split <;> split <;> omega

omit [ROps R] [SmallTensorOps R Rt] in
/-- A group of one work item: the stores of the work item. -/
theorem Internal.flatMap_finRange_one {β : Type} (f : Fin 1 → List β) : (List.finRange 1).flatMap f = f 0 := by
  simp [List.finRange_succ]

/-- **The stores of the step of `gemmTileC`**, for the work item of the group `g` of a grid of `NB x GX x GY`
groups: the stores of its tile (`Gemm.tileCStores`), whatever its private variables hold before. -/
theorem Internal.tileC_step_writes (tm tn I J K NB GX GY g : Nat) (alpha : R) (ao ab ar ac bo bb bg br bq : Int)
    (A B : BufView R .real) (sh : Bufs R []) (lid : Nat) (ρ : Env R (TileCPriv tm tn)) :
    Write.toOuts (S := tileCSig) ((gemmTileC.step0 tm tn).writes (stepCtx [NB, GX, GY] ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ())) g () sh lid) ρ)
      = (tileCStores tm tn I J K alpha ao ab ar ac bo bb bg br bq A B (axisIndex [NB, GX, GY] g 3 0) (axisIndex [NB, GX, GY] g 3 2) (axisIndex [NB, GX, GY] g 3 1)).map fun p =>
          ({ τ := .real, target := .here, idx := p.1, val := p.2 } : Write R [.real]) := by
  rw [Internal.tileC_step0_eq]
  have hw : ∀ ρ' : Env R (TileCPriv tm tn), (tileCLoop tm tn).writes (stepCtx [NB, GX, GY] ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ())) g () sh lid) ρ' = [] :=
    fun ρ' => Internal.writes_forRange_assign _ _ _ _ _ ρ'
  simp only [Stmt.writes, Stmt.eval, hw, List.nil_append, NumLean.KernelLang.Expr.Lemmas.eval_ofFn2]
  show Write.toOuts (S := tileCSig) ((tileCPut tm tn).writes (stepCtx [NB, GX, GY] ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ())) g () sh lid)
    ((tileCLoop tm tn).eval (stepCtx [NB, GX, GY] ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ())) g () sh lid)
      (SmallTensor.ofFn2 (fun _ _ => (litNatVal 0 : R)),
        ((if ((axisIndex [NB, GX, GY] g 3 1 : Nat) : Int) * (tn : Int) < (J : Int) - (tn : Int)
            then ((axisIndex [NB, GX, GY] g 3 1 : Nat) : Int) * (tn : Int) else (J : Int) - (tn : Int)),
        ((if ((axisIndex [NB, GX, GY] g 3 2 : Nat) : Int) * (tm : Int) < (I : Int) - (tm : Int)
            then ((axisIndex [NB, GX, GY] g 3 2 : Nat) : Int) * (tm : Int) else (I : Int) - (tm : Int)), ρ.2.2.2))))) = _
  rw [Internal.start_swap, Internal.start_swap, Internal.tileCLoop_eval, Internal.tileCPut_writes]
  unfold tileCStores
  rw [List.map_flatMap]
  refine List.flatMap_congr fun m _ => ?_
  rw [List.map_flatMap]
  refine List.flatMap_congr fun n _ => ?_
  split
  · exact congrArg (fun x => [(⟨Var.here, _, alpha * x⟩ : Write R [.real])])
      (Gemm.Internal.forLoop_mat
        (fun a _ i => A.read (ao + ((axisIndex [NB, GX, GY] g 3 0 : Nat) : Int) * ab + (Gemm.tileStart I tm (axisIndex [NB, GX, GY] g 3 2) + (a.val : Int)) * ar + i * ac))
        (fun _ b i => B.read (bo + ((axisIndex [NB, GX, GY] g 3 0 : Nat) : Int) * bb + ((axisIndex [NB, GX, GY] g 3 1 : Nat) : Int) * bg + i * br + Gemm.tileStart J tn (axisIndex [NB, GX, GY] g 3 1) * bq
          + (b.val : Int)))
        K m n)
  · rfl

/-- **What a group of `gemmTileC` stores**, in every model and for every grid of `NB x GX x GY` groups: the stores
of its tile, `Gemm.tileCStores` for the matrix `g / (GX GY)` of the batch, the row `g mod GY` and the column
`g / GY mod GX` of tiles. -/
theorem Internal.evalGroup_tileC (tm tn I J K NB GX GY : Nat) (alpha : R) (ao ab ar ac bo bb bg br bq : Int)
    (A B : BufView R .real) (g : Nat) :
    (gemmTileC tm tn).evalGroup (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ())) [NB, GX, GY] g
      = (tileCStores tm tn I J K alpha ao ab ar ac bo bb bg br bq A B (axisIndex [NB, GX, GY] g 3 0) (axisIndex [NB, GX, GY] g 3 2) (axisIndex [NB, GX, GY] g 3 1)).map fun p =>
          ({ τ := .real, target := .here, idx := p.1, val := p.2 } : Write R [.real]) := by
  unfold Kernel.evalGroup Kernel.initState Kernel.groupSize
  simp only [gemmTileC, out_eval_letMut, eval_seq, eval_skip]
  rw [out_eval_step]
  refine (List.nil_append _).trans ?_
  exact (Internal.flatMap_finRange_one _).trans
    (Internal.tileC_step_writes tm tn I J K NB GX GY g alpha ao ab ar ac bo bb bg br bq A B _ 0 _)

/-! ### The launch: its stores, independence, every entry is stored -/

omit [ROps R] [SmallTensorOps R Rt] in
/-- The start of a tile is at most the start of the tile that is not moved, and leaves room for the tile. -/
theorem Internal.start_le (ext t a : Nat) :
    Gemm.tileStart ext t a ≤ (a : Int) * (t : Int) ∧ Gemm.tileStart ext t a ≤ (ext : Int) - (t : Int) := by
  unfold Gemm.tileStart
  generalize (a : Int) * (t : Int) = p
  split <;> omega

omit [ROps R] [SmallTensorOps R Rt] in
/-- A position is in one tile of an axis at most: tiles of `t` that start at `a t` and at `a' t` and both hold
the position `r` are the same tile. -/
theorem Internal.tile_unique {t a a' : Nat} {r : Int} (h1 : (a : Int) * (t : Int) ≤ r)
    (h2 : r < (a : Int) * (t : Int) + (t : Int)) (h1' : (a' : Int) * (t : Int) ≤ r)
    (h2' : r < (a' : Int) * (t : Int) + (t : Int)) : a = a' := by
  have key : ∀ {b b' : Nat}, b < b' → (b : Int) * (t : Int) + (t : Int) ≤ (b' : Int) * (t : Int) := by
    intro b b' hb
    have h := Int.mul_le_mul_of_nonneg_right (show ((b : Int) + 1) ≤ (b' : Int) by omega) (Int.natCast_nonneg t)
    rw [Int.add_mul, Int.one_mul] at h
    exact h
  rcases Nat.lt_trichotomy a a' with h | h | h
  · have := key h; omega
  · exact h
  · have := key h; omega

omit [ROps R] [SmallTensorOps R Rt] in
/-- A position of a row-major matrix with rows of `J` determines the row and the column. -/
theorem Internal.pos_inj_int {J : Nat} {r r' c c' : Int} (hc : 0 ≤ c) (hcJ : c < (J : Int)) (hc' : 0 ≤ c')
    (hc'J : c' < (J : Int)) (h : r * (J : Int) + c = r' * (J : Int) + c') : r = r' ∧ c = c' := by
  have e : c = c' := by
    have h1 := congrArg (fun x : Int => x % (J : Int)) h
    simp only [Int.add_comm (_ * (J : Int)), Int.add_mul_emod_self_right] at h1
    rwa [Int.emod_eq_of_lt hc hcJ, Int.emod_eq_of_lt hc' hc'J] at h1
  subst e
  have hJ : (J : Int) ≠ 0 := by omega
  exact ⟨Int.eq_of_mul_eq_mul_right hJ (by omega), rfl⟩

omit [ROps R] [SmallTensorOps R Rt] in
/-- A position of a row-major batch of matrices `I x J` determines the matrix, the row and the column. -/
theorem Internal.pos_inj_batch {I J : Nat} {b b' r r' c c' : Int} (hr : 0 ≤ r) (hrI : r < (I : Int))
    (hr' : 0 ≤ r') (hr'I : r' < (I : Int)) (hc : 0 ≤ c) (hcJ : c < (J : Int)) (hc' : 0 ≤ c')
    (hc'J : c' < (J : Int))
    (h : b * ((I : Int) * (J : Int)) + r * (J : Int) + c = b' * ((I : Int) * (J : Int)) + r' * (J : Int) + c') :
    b = b' ∧ r = r' ∧ c = c' := by
  have e : ∀ x y : Int, x * ((I : Int) * (J : Int)) + y * (J : Int) = (x * (I : Int) + y) * (J : Int) := fun x y => by
    rw [Int.add_mul, Int.mul_assoc]
  rw [e, e] at h
  obtain ⟨h1, h2⟩ := Internal.pos_inj_int hc hcJ hc' hc'J h
  obtain ⟨h3, h4⟩ := Internal.pos_inj_int hr hrI hr' hr'I h1
  exact ⟨h3, h4, h2⟩

/-- **The stores of a launch of `gemmTileC`** to the product, over a grid of `NB x GX x GY` groups: the stores of
the tiles, the group `g` being the tile in the row `g mod GY` and the column `g / GY mod GX` of tiles of the matrix
`g / (GX GY)` of the batch. -/
theorem Internal.outStores_tileC (tm tn I J K NB GX GY : Nat) (alpha : R) (ao ab ar ac bo bb bg br bq : Int)
    (A B : BufView R .real) :
    (gemmTileC tm tn).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ())) [NB, GX, GY] 0
      = (List.range (NB * (GX * GY))).flatMap fun g =>
          tileCStores tm tn I J K alpha ao ab ar ac bo bb bg br bq A B (axisIndex [NB, GX, GY] g 3 0) (axisIndex [NB, GX, GY] g 3 2) (axisIndex [NB, GX, GY] g 3 1) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  show List.flatMap _ (List.range (NB * (GX * GY))) = _
  refine List.flatMap_congr fun g _ => ?_
  rw [Internal.evalGroup_tileC]
  show List.flatMap (Write.scalarsAt (R := R) (outs := [Ty.real]) 0) (List.map _ _) = _
  rw [List.flatMap_map]
  simp [Write.scalarsAt, Var.idx]

/-- The step of `gemmTileC` is safe: it stores to no shared array (there is none). -/
theorem Internal.tileC_stepsSafe (tm tn I J K NB GX GY : Nat) (alpha : R) (ao ab ar ac bo bb bg br bq : Int)
    (A B : BufView R .real) (g : Nat) :
    (gemmTileC tm tn).body.AllSteps
      (fun s => Stmt.StepSafe (R := R) 1 [NB, GX, GY] ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ())) g s) := by
  rw [gemmTileC.body_eq]
  simp only [Prog.AllSteps]
  exact ⟨stepSafe_of_noShared _ _ _ _ _ _
    (sharedStores_eq_nil _ (List.all_eq_true.mpr fun x _ => by show (!decide (x < 0)) = true; simp)), trivial⟩

/-- **The launch of `gemmTileC` is independent**, for every size of tile, extents, strides, inputs, grid of groups
and output size: the proposition that `Kernel.run` demands. A position of the product is stored by the one tile
of its matrix that has it and no tile before it. -/
theorem Internal.tileC_independent (tm tn I J K NB GX GY : Nat) (alpha : R) (ao ab ar ac bo bb bg br bq : Int)
    (A B : BufView R .real) (m : Nat) :
    (gemmTileC tm tn).Independent (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ())) [NB, GX, GY] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => raceFree_of_allSteps _ _ _ _ _ _
    (Internal.tileC_stepsSafe tm tn I J K NB GX GY alpha ao ab ar ac bo bb bg br bq A B g) () _) ?_
  · rw [Internal.outStores_tileC]
    unfold tileCStores
    rw [Lemmas.flatMap_flatMap_product, Lemmas.flatMap_flatMap_product]
    refine Stores.Lemmas.independent_flatMap_ite _
      ((List.nodup_range.product (List.nodup_finRange _)).product (List.nodup_finRange _)) _ _ _ ?_
    intro p _ q _ hcp hcq hd
    obtain ⟨⟨g, a⟩, b⟩ := p
    obtain ⟨⟨g', a'⟩, b'⟩ := q
    simp only at hcp hcq hd
    -- the starts of the tiles
    obtain ⟨hr1, hr2⟩ := Internal.start_le I tm (axisIndex [NB, GX, GY] g 3 2)
    obtain ⟨hr1', hr2'⟩ := Internal.start_le I tm (axisIndex [NB, GX, GY] g' 3 2)
    obtain ⟨hc1, hc2⟩ := Internal.start_le J tn (axisIndex [NB, GX, GY] g 3 1)
    obtain ⟨hc1', hc2'⟩ := Internal.start_le J tn (axisIndex [NB, GX, GY] g' 3 1)
    have ha := a.isLt
    have ha' := a'.isLt
    have hb := b.isLt
    have hb' := b'.isLt
    have n1 := Int.mul_nonneg (Int.natCast_nonneg (axisIndex [NB, GX, GY] g 3 2)) (Int.natCast_nonneg tm)
    have n1' := Int.mul_nonneg (Int.natCast_nonneg (axisIndex [NB, GX, GY] g' 3 2)) (Int.natCast_nonneg tm)
    have n2 := Int.mul_nonneg (Int.natCast_nonneg (axisIndex [NB, GX, GY] g 3 1)) (Int.natCast_nonneg tn)
    have n2' := Int.mul_nonneg (Int.natCast_nonneg (axisIndex [NB, GX, GY] g' 3 1)) (Int.natCast_nonneg tn)
    -- the destination gives the matrix, the row and the column
    obtain ⟨hbat, hrow, hcol⟩ := Internal.pos_inj_batch (I := I) (J := J)
      (r := Gemm.tileStart I tm (axisIndex [NB, GX, GY] g 3 2) + (a.val : Int))
      (r' := Gemm.tileStart I tm (axisIndex [NB, GX, GY] g' 3 2) + (a'.val : Int))
      (c := Gemm.tileStart J tn (axisIndex [NB, GX, GY] g 3 1) + (b.val : Int))
      (c' := Gemm.tileStart J tn (axisIndex [NB, GX, GY] g' 3 1) + (b'.val : Int))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd
    -- which give the tile on each axis, and the entry in it
    have hgy : axisIndex [NB, GX, GY] g 3 2 = axisIndex [NB, GX, GY] g' 3 2 :=
      Internal.tile_unique (t := tm) hcp.1 (by omega) (hrow ▸ hcq.1) (by omega)
    have hgx : axisIndex [NB, GX, GY] g 3 1 = axisIndex [NB, GX, GY] g' 3 1 :=
      Internal.tile_unique (t := tn) hcp.2 (by omega) (hcol ▸ hcq.2) (by omega)
    have hgb : axisIndex [NB, GX, GY] g 3 0 = axisIndex [NB, GX, GY] g' 3 0 := Int.ofNat.inj hbat
    rw [hgy] at hrow
    rw [hgx] at hcol
    have hgg : g = g' := Gemm.Internal.axisIndex_triple_inj NB GX GY g g' hgb hgx hgy
    subst hgg
    have haa : a = a' := Fin.ext (by omega)
    have hbb : b = b' := Fin.ext (by omega)
    rw [haa, hbb]

/-- **The launch of `gemmTileC` stores every entry of the products**: for `0 < tm ≤ I`, `0 < tn ≤ J` and the grid
of `NB x ⌈J / tn⌉ x ⌈I / tm⌉` groups, the store of `alpha` times the fused fold of the terms of the entry `(i, j)`
of the matrix `b` (`B` read at `Gemm.readB`), at `b * (I * J) + (i * J + j)`, is one of the stores of the launch. -/
theorem Internal.tileC_store_mem (tm tn I J K NB : Nat) (htm : 0 < tm) (htn : 0 < tn) (hI : tm ≤ I) (hJ : tn ≤ J)
    (alpha : R) (ao ab ar ac bo bb bg br bq : Int) (A B : BufView R .real) (b i j : Nat) (hb : b < NB) (hi : i < I)
    (hj : j < J) :
    ((((b * (I * J) + (i * J + j) : Nat)) : Int),
        alpha * Update.fmaSum (fun k => A.read (ao + (b : Int) * ab + (i : Int) * ar + (k : Int) * ac))
          (fun k => B.read (Gemm.readB tn J bo bb bg br bq b k j)) K)
      ∈ (gemmTileC tm tn).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ()))
          [NB, (J + tn - 1) / tn, (I + tm - 1) / tm] 0 := by
  obtain ⟨hr1, hr2, hr3⟩ := Gemm.Internal.tile_of I tm i htm hI hi
  obtain ⟨hc1, hc2, hc3⟩ := Gemm.Internal.tile_of J tn j htn hJ hj
  rw [Internal.outStores_tileC]
  refine List.mem_flatMap.mpr ⟨(b * ((J + tn - 1) / tn) + j / tn) * ((I + tm - 1) / tm) + i / tm,
    List.mem_range.mpr (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_add_lt_mul_of_lt_of_lt_right (Nat.mul_add_lt_mul_of_lt_of_lt_right hb hc3) hr3), ?_⟩
  obtain ⟨x0, x1, x2⟩ := Gemm.Internal.axisIndex_of_triple NB _ _ b (j / tn) (i / tm) hc3 hr3
  rw [x0, x1, x2]
  unfold tileCStores Gemm.readB
  refine List.mem_flatMap.mpr ⟨⟨i - min (i / tm * tm) (I - tm), hr2⟩, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨⟨j - min (j / tn * tn) (J - tn), hc2⟩, List.mem_finRange _, ?_⟩
  rw [Gemm.Internal.tileStart_eq I tm _ hI, Gemm.Internal.tileStart_eq J tn _ hJ]
  have ei : ((min (i / tm * tm) (I - tm) : Nat) : Int) + ((i - min (i / tm * tm) (I - tm) : Nat) : Int) = (i : Int) := by
    omega
  have ej : ((min (j / tn * tn) (J - tn) : Nat) : Int) + ((j - min (j / tn * tn) (J - tn) : Nat) : Int) = (j : Int) := by
    omega
  have hgi : ((i / tm : Nat) : Int) * (tm : Int) ≤ (i : Int) := by exact_mod_cast Nat.div_mul_le_self i tm
  have hgj : ((j / tn : Nat) : Int) * (tn : Int) ≤ (j : Int) := by exact_mod_cast Nat.div_mul_le_self j tn
  have ej' : ((j - min (j / tn * tn) (J - tn) : Nat) : Int) = (j : Int) - ((min (j / tn * tn) (J - tn) : Nat) : Int) := by
    omega
  dsimp only
  rw [ei, ej, ej']
  simp only [hgi, hgj, and_self, ↓reduceIte, List.mem_singleton, Nat.cast_add, Nat.cast_mul, Int.add_assoc]

/-- **The launch of `gemmTileC` stores to every position of the products** (`NB` matrices `I x J`, for tiles that
fit them): the position `d` is the entry `(d mod (I J) / J, d mod J)` of the matrix `d / (I J)`
(`tileC_store_mem`). The hypothesis of a launch into a fresh output that is not filled (`Kernel.runNewCovered`). -/
theorem Internal.tileC_covers (tm tn I J K NB : Nat) (htm : 0 < tm) (htn : 0 < tn) (hI : tm ≤ I) (hJ : tn ≤ J)
    (alpha : R) (ao ab ar ac bo bb bg br bq : Int) (A B : BufView R .real) (d : Fin (NB * (I * J))) :
    ∃ x : R, ((d.val : Int), x) ∈ (gemmTileC tm tn).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ()))
      [NB, (J + tn - 1) / tn, (I + tm - 1) / tm] 0 := by
  obtain ⟨b, i, j, hb, hi, hj, hd⟩ := Gemm.Internal.batch_pos_split NB I J d.val d.isLt
  have h := Internal.tileC_store_mem tm tn I J K NB htm htn hI hJ alpha ao ab ar ac bo bb bg br bq A B b i j hb hi hj
  rw [hd] at h
  exact ⟨_, h⟩

end Gemm

end NumLean.KernelLang
