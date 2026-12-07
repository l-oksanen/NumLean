/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Gemm.Pipe
public import NumLean.Kernel.Lib.Internal.Gemm.RegB

/-!
# The pipelined register-blocked product computes `alpha` times the fold over `k`, in every model

The proofs about `gemmPipe` (`Lib/Gemm/Pipe.lean`), listed in `Lib/Gemm/PipeLemmas.lean`, in the namespace
`Gemm.Internal`. They reuse the specification side and the arithmetic of `gemmRegB` (`RegAcc`, `regLocals`,
`padRead`, `rrow`, `rcol`, `Internal.regB_add_term`, `Internal.tileB_val_ex`, `Internal.regB_dest_inj`, …):
what a group of `gemmPipe` stores is what a group of `gemmRegB … false true` stores.

**The statements of the steps by name.** The three steps that load a tile are one statement, `Gemm.pipeLoads`, with
the shared arrays it stores to, the variables of `I`, `J`, `K` and the expression of the first `k` of the tile as
arguments; the terms of a tile are `Gemm.pipeTerms` with the two shared arrays it reads; the stores of the product
are `Gemm.pipeStores`. The steps of the kernel are these by definition (`Internal.pipe_step1_eq`, …, `rfl`), so a
lemma is proved once per statement:

* `Internal.pipeLoads_mem`: the stores of the loads of the tile `T` in the group are `pTileA`, `pTileB` (one per
  component of every vector, the value `padRead`), with the exact loads (`ExactOK`, `(T + 1) bk ≤ K`);
  `Internal.pipe_valueA`, `pipe_valueB`: so the shared array holds the tile after the step;
* `Internal.pipeTerms_eval`, `pipeTerms_pv`: the terms of a tile take the sums from `T bk` terms to `(T + 1) bk`
  (`Internal.regB_add_term`); `pipeTerms_writes`: they store nothing;
* `Internal.pipeStores_writes`: the stores of the last step.

**The invariant.** `Gemm.PipeInv t2` after `t2` iterations of the loop (`As0`, `Bs0` hold the tile `2 t2`, the
sums have `2 t2 bk` terms) and `Gemm.PipeMid t2` between its two steps (`As1`, `Bs1` hold the tile `2 t2 + 1`, the
sums `(2 t2 + 1) bk` terms): `Internal.pipe_step1_inv` (the first tile), `pipe_step2_inv`, `pipe_step3_inv` (an
iteration), `pipe_step4_out` (the last tile of an odd number of tiles and the stores). `Internal.evalGroup_pipe`:
what a group stores. `Internal.pipe_independent`, `pipe_store_mem`, `pipe_covers`: as for `gemmRegB`; the steps
that load a tile store to different slots for every state (`Internal.pipeLoads_nodup`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor
open NumLean.KernelLang.Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Gemm

/-- The shared arrays of `gemmPipe`: `As0`, `Bs0`, `As1`, `Bs1`. -/
abbrev pipeShared : List Ty := [Ty.real, Ty.real, Ty.real, Ty.real]

/-- The signature of a step of `gemmPipe` inside `d` loops. -/
abbrev PS (d : Nat) : Sig := stepSig regSig pipeShared d

/-- The terms of one tile of `k`, read from the shared arrays `va` (of `A`) and `vb` (of `B`): the statement of
`gemmPipe` that adds them, wherever it stands. -/
def pipeTerms (wy wx gm gn kv v : Nat) {d : Nat} (va vb : Var (PS d).bufs .real) :
    Stmt (PS d) (RegPriv gm gn v) :=
  Stmt.seqOf (List.ofFn fun (kk : Fin (kv * v)) =>
    Stmt.letMut
      (Expr.ofFn1 fun (m : Fin (gm * v)) =>
        (Expr.loadv va v
          (Expr.ibin IBin.add
            (Expr.ibin IBin.add (Expr.ibin IBin.mul (Expr.litInt ↑↑kk) (Expr.litInt (↑wy * ↑gm)))
              (Expr.var Var.here.there.there.there.there))
            (Expr.litInt (↑↑m / ↑v * ↑wy)))).comp
          (Expr.litInt (↑↑m % ↑v)))
      (Stmt.letMut
        (Expr.ofFn1 fun (n : Fin (gn * v)) =>
          (Expr.loadv vb v
            (Expr.ibin IBin.add
              (Expr.ibin IBin.add (Expr.ibin IBin.mul (Expr.litInt ↑↑kk) (Expr.litInt (↑wx * ↑gn)))
                (Expr.var Var.here.there.there.there.there.there.there))
              (Expr.litInt (↑↑n / ↑v * ↑wx)))).comp
            (Expr.litInt (↑↑n % ↑v)))
        (Stmt.assign Var.here.there.there
          (Expr.ofFn2 fun m n =>
            Lib.fma.call
              ((Expr.var Var.here.there).vecGet ↑m, (Expr.var Var.here).vecGet ↑n,
                (Expr.var Var.here.there.there).matGet ↑m ↑n, PUnit.unit)))))

/-- The loads of the tile `tl` of `k` into the shared arrays `dA` (of `A`) and `dB` (of `B`), with the parameters
`I`, `J`, `K` at `vI`, `vJ`, `vK`: the statement of `gemmPipe` that loads a tile, wherever it stands. -/
def pipeLoads (wy wx gm gn kv v : Nat) {d : Nat} (vI vJ vK : Var (PS d).params .int)
    (dA dB : Var (PS d).outs .real) (tl : Expr (PS d) (Ty.int :: RegPriv gm gn v) .int) :
    Stmt (PS d) (RegPriv gm gn v) :=
  (Stmt.groupFor (Expr.param Var.here) (axesSize [wy, wx]) (wy * (gm * v) * kv)
      (Stmt.letMut
        (Expr.loadv Var.here.there.there.there.there v
          (Expr.ibin IBin.add
            (Expr.ibin IBin.add
              (Expr.ibin IBin.add
                (Expr.ibin IBin.mul (Expr.var Var.here.there.there.there.there)
                  (Expr.ibin IBin.mul (Expr.param vI)
                    (Expr.ibin IBin.div (Expr.param vK) (Expr.litInt ↑v))))
                (Expr.ibin IBin.mul
                  (Expr.ibin IBin.add (Expr.var Var.here.there.there.there)
                    (Expr.ibin IBin.div (Expr.var Var.here) (Expr.litInt ↑kv)))
                  (Expr.ibin IBin.div (Expr.param vK) (Expr.litInt ↑v))))
              (Expr.ibin IBin.div tl (Expr.litInt ↑v)))
            (Expr.ibin IBin.mod (Expr.var Var.here) (Expr.litInt ↑kv))))
        (Stmt.seqOf
          (List.ofFn fun (c : Fin v) =>
            Stmt.store dA
              (Expr.ibin IBin.add
                (Expr.ibin IBin.mul
                  (Expr.ibin IBin.add
                    (Expr.ibin IBin.mul (Expr.ibin IBin.mod (Expr.var Var.here.there) (Expr.litInt ↑kv))
                      (Expr.litInt ↑v))
                    (Expr.litInt ↑↑c))
                  (Expr.litInt ↑(wy * (gm * v))))
                (Expr.ibin IBin.div (Expr.var Var.here.there) (Expr.litInt ↑kv)))
              ((Expr.var Var.here).vecGet ↑c))))).seq
    (Stmt.groupFor (Expr.param Var.here) (axesSize [wy, wx]) (kv * v * (wx * gn))
      (Stmt.letMut
        (Expr.loadv Var.here.there.there.there.there.there v
          (Expr.ibin IBin.add
            (Expr.ibin IBin.add
              (Expr.ibin IBin.add
                (Expr.ibin IBin.mul (Expr.var Var.here.there.there.there.there)
                  (Expr.ibin IBin.mul (Expr.param vK)
                    (Expr.ibin IBin.div (Expr.param vJ) (Expr.litInt ↑v))))
                (Expr.ibin IBin.mul
                  (Expr.ibin IBin.add tl
                    (Expr.ibin IBin.div (Expr.var Var.here) (Expr.litInt (↑wx * ↑gn))))
                  (Expr.ibin IBin.div (Expr.param vJ) (Expr.litInt ↑v))))
              (Expr.ibin IBin.mul (Expr.gaxis 2 1) (Expr.litInt (↑wx * ↑gn))))
            (Expr.ibin IBin.mod (Expr.var Var.here) (Expr.litInt (↑wx * ↑gn)))))
        (Stmt.seqOf
          (List.ofFn fun (c : Fin v) =>
            Stmt.store dB
              (Expr.ibin IBin.add (Expr.ibin IBin.mul (Expr.var Var.here.there) (Expr.litInt ↑v))
                (Expr.litInt ↑↑c))
              ((Expr.var Var.here).vecGet ↑c)))))

theorem Internal.pipe_step1_eq (wy wx gm gn kv v : Nat) :
    gemmPipe.step1 wy wx gm gn kv v
      = pipeLoads wy wx gm gn kv v (d := 0) Var.here.there Var.here.there.there Var.here.there.there.there
          Var.here Var.here.there (Expr.litInt 0) := rfl

theorem Internal.pipe_step2_eq (wy wx gm gn kv v : Nat) :
    gemmPipe.step2 wy wx gm gn kv v
      = (pipeTerms wy wx gm gn kv v (d := 1) Var.here Var.here.there).seq
          (pipeLoads wy wx gm gn kv v (d := 1) Var.here.there.there Var.here.there.there.there
            Var.here.there.there.there.there Var.here.there.there Var.here.there.there.there
            (Expr.ibin IBin.add (Expr.ibin IBin.mul (Expr.param Var.here.there) (Expr.litInt (2 * ↑(kv * v))))
              (Expr.litInt ↑(kv * v)))) := rfl

theorem Internal.pipe_step3_eq (wy wx gm gn kv v : Nat) :
    gemmPipe.step3 wy wx gm gn kv v
      = (pipeTerms wy wx gm gn kv v (d := 1) Var.here.there.there Var.here.there.there.there).seq
          (Stmt.ite
            (Expr.icmp Cmp.le
              (Expr.ibin IBin.add (Expr.ibin IBin.mul (Expr.param Var.here.there) (Expr.litInt (2 * ↑(kv * v))))
                (Expr.litInt (3 * ↑(kv * v))))
              (Expr.param Var.here.there.there.there.there))
            (pipeLoads wy wx gm gn kv v (d := 1) Var.here.there.there Var.here.there.there.there
              Var.here.there.there.there.there Var.here Var.here.there
              (Expr.ibin IBin.sub
                (Expr.ibin IBin.add (Expr.ibin IBin.mul (Expr.param Var.here.there) (Expr.litInt (2 * ↑(kv * v))))
                  (Expr.litInt (3 * ↑(kv * v))))
                (Expr.litInt ↑(kv * v))))
            Stmt.skip) := rfl

/-- The stores of `gemmPipe`: `alpha` times every sum of the work item, at its place in the output. -/
def pipeStores (wy wx gm gn v : Nat) : Stmt (PS 0) (RegPriv gm gn v) :=
  Stmt.seqOf
    (List.ofFn fun (m : Fin (gm * v)) =>
      Stmt.seqOf
        (List.ofFn fun (n : Fin (gn * v)) =>
          Stmt.store Var.here.there.there.there.there
            (Expr.ibin IBin.add
              (Expr.ibin IBin.add
                (Expr.ibin IBin.mul (Expr.var Var.here.there.there.there)
                  (Expr.ibin IBin.mul (Expr.param Var.here.there) (Expr.param Var.here.there.there)))
                (Expr.ibin IBin.mul
                  (Expr.ibin IBin.add
                    (Expr.ibin IBin.add (Expr.var Var.here.there.there)
                      (Expr.ibin IBin.mul (Expr.var Var.here.there.there.there.there) (Expr.litInt ↑v)))
                    (Expr.litInt (↑↑m / ↑v * (↑v * ↑wy) + ↑↑m % ↑v)))
                  (Expr.param Var.here.there.there)))
              (Expr.ibin IBin.add
                (Expr.ibin IBin.add (Expr.var Var.here.there)
                  (Expr.ibin IBin.mul (Expr.var Var.here.there.there.there.there.there) (Expr.litInt ↑v)))
                (Expr.litInt (↑↑n / ↑v * (↑v * ↑wx) + ↑↑n % ↑v))))
            (Expr.rbin RBin.mul (Expr.param Var.here.there.there.there.there.there)
              ((Expr.var Var.here).matGet ↑m ↑n))))

theorem Internal.pipe_step4_eq (wy wx gm gn kv v : Nat) :
    gemmPipe.step4 wy wx gm gn kv v
      = (Stmt.ite
          (Expr.icmp Cmp.eq
            (Expr.ibin IBin.mod (Expr.ibin IBin.div (Expr.param Var.here.there.there.there) (Expr.litInt ↑(kv * v)))
              (Expr.litInt 2))
            (Expr.litInt 1))
          (pipeTerms wy wx gm gn kv v (d := 0) Var.here Var.here.there) Stmt.skip).seq
        (pipeStores wy wx gm gn v) := rfl

/-! ### The terms of a tile -/

/-- The terms of a tile store to no buffer. -/
theorem Internal.pipeTerms_storesTo (wy wx gm gn kv v : Nat) {d : Nat} (va vb : Var (PS d).bufs .real) :
    (pipeTerms wy wx gm gn kv v va vb).storesTo = [] := by
  have hall : (pipeTerms wy wx gm gn kv v va vb).storesTo.all (fun _ => false) = true := by
    unfold pipeTerms; stmt_stores
  refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
  simpa using List.all_eq_true.mp hall x hx

/-- The terms of a tile store nothing. -/
theorem Internal.pipeTerms_writes (wy wx gm gn kv v : Nat) {d : Nat} (va vb : Var (PS d).bufs .real)
    (c : Ctx R (PS d)) (ρ : Env R (RegPriv gm gn v)) : (pipeTerms wy wx gm gn kv v va vb).writes c ρ = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun w hw => ?_
  have := Stmt.Lemmas.writes_target_mem c _ ρ w hw
  rw [Internal.pipeTerms_storesTo] at this
  exact List.not_mem_nil this

/-- **The terms of a tile, for one work item**: with the tile `T` of `k` in the shared arrays `va`, `vb` of the
context, the sums go from `T bk` terms to `(T + 1) bk`; the other locals do not change. -/
theorem Internal.pipeTerms_eval (wy wx gm gn kv v : Nat) (hv : 0 < v) {d : Nat} (va vb : Var (PS d).bufs .real)
    (I J K GY gyn gxn g : Nat) (A B : BufView R .real) (c : Ctx R (PS d)) (T : Nat)
    (hA : (Bufs.get va c.bufs).size = kv * v * (wy * (gm * v)))
    (hB : (Bufs.get vb c.bufs).size = kv * v * (wx * (gn * v)))
    (hAs : ∀ (k r : Nat), k < kv * v → r < wy * (gm * v) →
      (Bufs.get va c.bufs).get (k * (wy * (gm * v)) + r)
        = padRead (batA GY I K gyn gxn g A) I K (gyr GY gyn gxn g * (wy * (gm * v)) + r) (T * (kv * v) + k))
    (hBs : ∀ (k j : Nat), k < kv * v → j < wx * (gn * v) →
      (Bufs.get vb c.bufs).get (k * (wx * (gn * v)) + j)
        = padRead (batB GY J K gyn gxn g B) K J (T * (kv * v) + k) (gx gxn g * (wx * (gn * v)) + j))
    (lid : Nat) (hlid : lid < wy * wx) (hT : (T + 1) * (kv * v) ≤ K) (acc : SmallTensor R h(gm * v, gn * v))
    (hacc : RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid (T * (kv * v)) acc) :
    ∃ acc', (pipeTerms wy wx gm gn kv v va vb).eval c (regLocals wy wx gm gn v GY gyn gxn g lid acc)
        = regLocals wy wx gm gn v GY gyn gxn g lid acc' ∧
      RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid ((T + 1) * (kv * v)) acc' := by
  unfold pipeTerms
  rw [Stmt.Lemmas.eval_seqOf_ofFn, Nat.succ_mul]
  refine Lemmas.Fin.foldl_inv
    (fun (j : Nat) (ρ : Env R (RegPriv gm gn v)) => ∃ a, ρ = regLocals wy wx gm gn v GY gyn gxn g lid a ∧
      RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid (T * (kv * v) + j) a)
    (kv * v) _ _ ⟨acc, rfl, hacc⟩ ?_
  intro kk ρ hP
  obtain ⟨a, rfl, hfa⟩ := hP
  simp only [Prim.Lemmas.eval_call, EArgs.eval, Lib.fma, regLocals, Stmt.eval, Env.set, Env.get, Expr.eval,
    Expr.Lemmas.eval_ofFn2, Expr.Lemmas.eval_ofFn1, Expr.Lemmas.eval_matGet, Expr.Lemmas.eval_vecGet, IBin.eval]
  refine ⟨_, rfl, fun m n h1 h2 => ?_⟩
  simp only [SmallTensor.Lemmas.getElem_fin₂, SmallTensor.Lemmas.getElem_fin, SmallTensor.Lemmas.getElem_ofFn1,
    Fin.is_lt, SmallTensor.Lemmas.getElem_ofFn2]
  rw [Internal.vcomp_tile _ v hv, Internal.vcomp_tile _ v hv]
  have eiA : ((v : Int) * (↑↑kk * (↑wy * ↑gm) + ↑(wty wy wx lid) + ↑↑m / ↑v * ↑wy) + ((m.val % v : Nat) : Int))
      = ((kk.val * (wy * (gm * v)) + regRow wy v (wty wy wx lid) m.val : Nat) : Int) := by
    unfold regRow; push_cast; ring
  have eiB : ((v : Int) * (↑↑kk * (↑wx * ↑gn) + ↑(wtx wx lid) + ↑↑n / ↑v * ↑wx) + ((n.val % v : Nat) : Int))
      = ((kk.val * (wx * (gn * v)) + regCol wx v (wtx wx lid) n.val : Nat) : Int) := by
    unfold regCol; push_cast; ring
  rw [eiA, eiB]
  have := Internal.regB_add_term wy wx gm gn kv v hv I J K GY gyn gxn g T A B
    (Bufs.get va c.bufs, (Bufs.get vb c.bufs, ())) hA hB hAs hBs lid hlid kk.val kk.isLt
    (by have := kk.isLt; rw [Nat.succ_mul] at hT; omega) a hfa m n h1 h2
  simpa only [SmallTensor.Lemmas.getElem_fin₂] using this

/-! ### The loads of a tile -/

/-- The store of the component `c` of the vector `e` of the tile `t` of `A` into the shared array `dA`. -/
def pTileA (wy gm kv v GY I K gyn gxn g : Nat) (A : BufView R .real) (dA : Var (pipeShared ++ [Ty.real]) .real)
    (t e c : Nat) : Write R (pipeShared ++ [Ty.real]) :=
  { τ := .real, target := dA, idx := (((e % kv * v + c) * (wy * (gm * v)) + e / kv : Nat) : Int),
    val := padRead (batA GY I K gyn gxn g A) I K (gyr GY gyn gxn g * (wy * (gm * v)) + e / kv)
      (t * (kv * v) + (e % kv * v + c)) }

/-- The store of the component `c` of the vector `e` of the tile `t` of `B` into the shared array `dB`. -/
def pTileB (wx gn kv v GY J K gyn gxn g : Nat) (B : BufView R .real) (dB : Var (pipeShared ++ [Ty.real]) .real)
    (t e c : Nat) : Write R (pipeShared ++ [Ty.real]) :=
  { τ := .real, target := dB, idx := ((e * v + c : Nat) : Int),
    val := padRead (batB GY J K gyn gxn g B) K J (t * (kv * v) + e / (wx * gn))
      (gx gxn g * (wx * (gn * v)) + (e % (wx * gn) * v + c)) }

/-- The context of the work item `lid` of the group `g` of `gemmPipe` inside `d` loops (`δ`), with the shared
arrays `sh`. -/
abbrev pipeCtx {d : Nat} (I J K GY : Nat) (alpha : R) (gyn gxn g : Nat) (A B : BufView R .real)
    (δ : Env R (counters d)) (sh : Bufs R pipeShared) (lid : Nat) : Ctx R (PS d) :=
  stepCtx [gyn, gxn] ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) g δ sh lid

/-- **The stores of the loads of the tile `T`**, for the whole group: one per component of every vector of the
two tiles, of the value `padRead` of the matrices of the batch element of the group, when the tile is inside the
matrices (`Gemm.ExactOK`, `(T + 1) bk ≤ K`). -/
theorem Internal.pipeLoads_mem (wy wx gm gn kv v : Nat) (hv : 0 < v) {d : Nat} (vI vJ vK : Var (PS d).params .int)
    (dA dB : Var (PS d).outs .real) (tl : Expr (PS d) (Ty.int :: RegPriv gm gn v) .int)
    (I J K GY : Nat) (alpha : R) (gyn gxn g T : Nat) (A B : BufView R .real) (δ : Env R (counters d))
    (sh : Bufs R pipeShared)
    (hI : ∀ l, (pipeCtx I J K GY alpha gyn gxn g A B δ sh l).params.get vI = (I : Int))
    (hJ : ∀ l, (pipeCtx I J K GY alpha gyn gxn g A B δ sh l).params.get vJ = (J : Int))
    (hK : ∀ l, (pipeCtx I J K GY alpha gyn gxn g A B δ sh l).params.get vK = (K : Int))
    (htl : ∀ l (x : Int) (ρ : Env R (RegPriv gm gn v)), tl.eval (pipeCtx I J K GY alpha gyn gxn g A B δ sh l) (x, ρ)
      = ((T * (kv * v) : Nat) : Int))
    (hex : ExactOK wy wx gm gn kv v I J K GY gxn) (hT : (T + 1) * (kv * v) ≤ K)
    (ρ : Fin (wy * wx) → Env R (RegPriv gm gn v))
    (hpv : ∀ (lid : Fin (wy * wx)), ∃ acc, ρ lid = regLocals wy wx gm gn v GY gyn gxn g lid.val acc)
    (w : Write R (pipeShared ++ [Ty.real])) :
    (w ∈ (List.finRange (wy * wx)).flatMap fun lid =>
        (pipeLoads wy wx gm gn kv v vI vJ vK dA dB tl).writes (pipeCtx I J K GY alpha gyn gxn g A B δ sh lid.val)
          (ρ lid)) ↔
      (∃ (e : Nat) (_ : e < wy * (gm * v) * kv) (_ : 0 < wy * wx) (c : Fin v),
          w = pTileA wy gm kv v GY I K gyn gxn g A dA T e c.val) ∨
      (∃ (e : Nat) (_ : e < kv * v * (wx * gn)) (_ : 0 < wy * wx) (c : Fin v),
          w = pTileB wx gn kv v GY J K gyn gxn g B dB T e c.val) := by
  obtain ⟨hKb, hJv, hGY, hGI, hgx, hgJ⟩ := hex
  have hKv : K % v = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Dvd.intro_left kv rfl) (Nat.dvd_of_mod_eq_zero hKb))
  obtain ⟨Kq, hKq⟩ : ∃ q, K = v * q := ⟨K / v, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hKv)).symm⟩
  obtain ⟨Jq, hJq⟩ : ∃ q, J = v * q := ⟨J / v, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hJv)).symm⟩
  have hKdiv : ((K : Int) / (v : Int) : Int) = (Kq : Int) := by
    rw [hKq]; push_cast; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hv.ne')
  have hJdiv : ((J : Int) / (v : Int) : Int) = (Jq : Int) := by
    rw [hJq]; push_cast; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hv.ne')
  unfold pipeLoads
  rw [show axesSize [wy, wx] = wy * wx from rfl]
  refine (Stmt.Lemmas.mem_flatMap_writes_seq _
    (fun (l : Fin (wy * wx)) => pipeCtx I J K GY alpha gyn gxn g A B δ sh l.val)
    ρ _ _ (by stmt_noassign) w).trans (or_congr ?_ ?_)
  · refine (Stmt.Lemmas.mem_writes_groupFor' (wy * wx) _
      (fun (l : Fin (wy * wx)) => pipeCtx I J K GY alpha gyn gxn g A B δ sh l.val)
      ρ _ _ (fun l => rfl) (by stmt_noassign) w).trans ?_
    refine exists_congr fun e => exists_congr fun he => exists_congr fun hL => ?_
    simp only [Stmt.writes]
    rw [Stmt.Lemmas.mem_writes_seqOf_ofFn _ _ _ (fun _ => rfl)]
    refine exists_congr fun c => ?_
    simp only [Stmt.writes, List.mem_singleton]
    refine Gemm.Lemmas.eq_iff_of_eq ?_
    obtain ⟨acc, hρ⟩ := hpv ⟨e % (wy * wx), Nat.mod_lt _ hL⟩
    simp only [hρ]
    unfold pTileA
    congr 1
    have hekv : e % kv < kv := Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at he)
    have hgyr : gyr GY gyn gxn g < GY := Nat.mod_lt _ hGY
    have her : e / kv < wy * (gm * v) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
    have hrow : gyr GY gyn gxn g * (wy * (gm * v)) + e / kv < I :=
      calc gyr GY gyn gxn g * (wy * (gm * v)) + e / kv < (gyr GY gyn gxn g + 1) * (wy * (gm * v)) := by
            rw [Nat.succ_mul]; omega
        _ ≤ GY * (wy * (gm * v)) := Nat.mul_le_mul_right _ hgyr
        _ ≤ I := hGI
    have hkin : T * (kv * v) + e % kv * v + v ≤ K := by
      have : e % kv * v + v ≤ kv * v := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hekv
      rw [Nat.succ_mul] at hT
      omega
    have hval := Internal.tileB_val_ex A v hv (gyb GY gyn gxn g) (gyr GY gyn gxn g * (wy * (gm * v)) + e / kv) I K
      (T * (kv * v) + e % kv * v) ⟨T * kv + e % kv, by ring⟩ hKv hrow hkin c
    rw [← Nat.add_assoc]
    refine Eq.trans ?_ hval
    simp only [Expr.eval, Expr.Lemmas.eval_vecGet, hI, hK, htl]
    simp only [Env.get, stepCtx, Bufs.get, Bufs.append, IBin.eval]
    simp only [← Int.ofNat_tdiv, ← Int.ofNat_tmod, ← Nat.cast_mul, ← Nat.cast_add]
    have hd : (T * (kv * v) + e % kv * v) / v = T * (kv * v) / v + e % kv := by
      rw [show T * (kv * v) + e % kv * v = (T * kv + e % kv) * v by ring, Nat.mul_div_cancel _ hv,
        show T * (kv * v) = T * kv * v by ring, Nat.mul_div_cancel _ hv]
    simp only [hd, Nat.add_assoc]
    rfl
  · refine (Stmt.Lemmas.mem_writes_groupFor' (wy * wx) _
      (fun (l : Fin (wy * wx)) => pipeCtx I J K GY alpha gyn gxn g A B δ sh l.val)
      ρ _ _ (fun l => rfl) (by stmt_noassign) w).trans ?_
    refine exists_congr fun e => exists_congr fun he => exists_congr fun hL => ?_
    simp only [Stmt.writes]
    rw [Stmt.Lemmas.mem_writes_seqOf_ofFn _ _ _ (fun _ => rfl)]
    refine exists_congr fun c => ?_
    simp only [Stmt.writes, List.mem_singleton]
    refine Gemm.Lemmas.eq_iff_of_eq ?_
    obtain ⟨acc, hρ⟩ := hpv ⟨e % (wy * wx), Nat.mod_lt _ hL⟩
    simp only [hρ]
    unfold pTileB
    congr 1
    have hwg : 0 < wx * gn := Nat.pos_of_ne_zero fun h0 => by simp [h0] at he
    have hem : e % (wx * gn) < wx * gn := Nat.mod_lt _ hwg
    have hgxl : gx gxn g < gxn := by unfold gx; exact Nat.mod_lt _ hgx
    have hek : e / (wx * gn) < kv * v := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
    have hrow : T * (kv * v) + e / (wx * gn) < K := by rw [Nat.succ_mul] at hT; omega
    have hcol : gx gxn g * (wx * (gn * v)) + e % (wx * gn) * v + v ≤ J := by
      have h1 : e % (wx * gn) * v + v ≤ wx * (gn * v) := by
        rw [← Nat.succ_mul, show wx * (gn * v) = wx * gn * v by ring]; exact Nat.mul_le_mul_right _ hem
      have h2 : (gx gxn g + 1) * (wx * (gn * v)) ≤ gxn * (wx * (gn * v)) := Nat.mul_le_mul_right _ hgxl
      rw [Nat.succ_mul] at h2
      omega
    have hval := Internal.tileB_val_ex B v hv (gyb GY gyn gxn g) (T * (kv * v) + e / (wx * gn)) K J
      (gx gxn g * (wx * (gn * v)) + e % (wx * gn) * v) ⟨gx gxn g * (wx * gn) + e % (wx * gn), by ring⟩ hJv hrow hcol c
    rw [← Nat.add_assoc]
    refine Eq.trans ?_ hval
    simp only [Expr.eval, Expr.Lemmas.eval_vecGet, hJ, hK, htl]
    simp only [Env.get, stepCtx, Bufs.get, Bufs.append, IBin.eval]
    simp only [← Int.ofNat_tdiv, ← Int.ofNat_tmod, ← Nat.cast_mul, ← Nat.cast_add]
    have hgx' : axisIndex [gyn, gxn] g 2 1 = gx gxn g := by
      simp [axisIndex, axisStride, gx]
    have hd : (gx gxn g * (wx * (gn * v)) + e % (wx * gn) * v) / v = gx gxn g * (wx * gn) + e % (wx * gn) := by
      rw [show gx gxn g * (wx * (gn * v)) + e % (wx * gn) * v = (gx gxn g * (wx * gn) + e % (wx * gn)) * v by ring,
        Nat.mul_div_cancel _ hv]
    simp only [hd, hgx', Nat.add_assoc]
    rfl

/-- The loads of a tile assign no private variable. -/
theorem Internal.pipeLoads_noAssign (wy wx gm gn kv v : Nat) {d : Nat} (vI vJ vK : Var (PS d).params .int)
    (dA dB : Var (PS d).outs .real) (tl : Expr (PS d) (Ty.int :: RegPriv gm gn v) .int) :
    (pipeLoads wy wx gm gn kv v vI vJ vK dA dB tl).noAssign = true := by
  unfold pipeLoads; stmt_noassign

/-! ### What a shared array holds after the loads of a tile -/

/-- **The tile of `A` after a step whose stores are those of the loads of the tile `T`** into `dA` (the shared
array `u`) and `dB` (another one): the slot `(k, r)` holds `A[row0 + r, T bk + k]`. -/
theorem Internal.pipe_valueA (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (I J K GY gyn gxn g T : Nat)
    (A B : BufView R .real) (u u' : Var pipeShared .real) (dA dB : Var (pipeShared ++ [Ty.real]) .real)
    (hA : Var.split pipeShared dA = .inl u) (hB : Var.split pipeShared dB = .inl u') (hne : u'.idx ≠ u.idx)
    (ws : List (Write R (pipeShared ++ [Ty.real])))
    (hmem : ∀ w, w ∈ ws ↔
      (∃ (e : Nat) (_ : e < wy * (gm * v) * kv) (_ : 0 < wy * wx) (c : Fin v),
          w = pTileA wy gm kv v GY I K gyn gxn g A dA T e c.val) ∨
      (∃ (e : Nat) (_ : e < kv * v * (wx * gn)) (_ : 0 < wy * wx) (c : Fin v),
          w = pTileB wx gn kv v GY J K gyn gxn g B dB T e c.val))
    (k r : Nat) (hk : k < kv * v) (hr : r < wy * (gm * v)) (hL : 0 < wy * wx) (old : R) :
    Write.valueAt (S := regSig) u (k * (wy * (gm * v)) + r) old ws
      = padRead (batA GY I K gyn gxn g A) I K (gyr GY gyn gxn g * (wy * (gm * v)) + r) (T * (kv * v) + k) := by
  refine valueAt_of_forall _ _ _ _ ?hall ?hex _
  case hall =>
    intro w hw y hy
    rcases (hmem w).mp hw with ⟨e, he, _, c, rfl⟩ | ⟨e, he, _, c, rfl⟩
    · simp only [Write.at?, pTileA, hA, Nat.cast_inj, Var.Lemmas.castTo?_self] at hy
      by_cases hidx : (e % kv * v + c.val) * (wy * (gm * v)) + e / kv = k * (wy * (gm * v)) + r
      · simp only [hidx, ↓reduceIte, Option.some.injEq] at hy
        subst hy
        have her : e / kv < wy * (gm * v) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
        obtain ⟨hk', hr'⟩ := Internal.pos_inj her hr hidx
        rw [hk', hr']
      · simp only [hidx, ↓reduceIte, reduceCtorEq] at hy
    · simp only [Write.at?, pTileB, hB, Var.Lemmas.castTo?_ne _ _ _ hne, ite_self, reduceCtorEq] at hy
  case hex =>
    have hkv' : k / v < kv := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
    have he : r * kv + k / v < wy * (gm * v) * kv := Internal.slot_lt hr hkv'
    refine ⟨pTileA wy gm kv v GY I K gyn gxn g A dA T (r * kv + k / v) (k % v),
      (hmem _).mpr (Or.inl ⟨_, he, hL, ⟨k % v, Nat.mod_lt _ hv⟩, rfl⟩), ?_⟩
    have hdiv : (r * kv + k / v) / kv = r := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hkv, Nat.div_eq_of_lt hkv', Nat.zero_add]
    have hkk : k / v * v + k % v = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k v
    have hidx : ((r * kv + k / v) % kv * v + k % v) * (wy * (gm * v)) + (r * kv + k / v) / kv
        = k * (wy * (gm * v)) + r := by
      rw [Nat.add_comm (r * kv), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hkv', Nat.add_comm (k / v), hdiv, hkk]
    simp only [Write.at?, pTileA, hA, Var.Lemmas.castTo?_self, hidx, ↓reduceIte, Option.isSome_some]

/-- **The tile of `B` after a step whose stores are those of the loads of the tile `T`** into `dB` (the shared
array `u`) and `dA` (another one): the slot `(kk, j)` holds `B[T bk + kk, col0 + j]`. -/
theorem Internal.pipe_valueB (wy wx gm gn kv v : Nat) (hv : 0 < v) (I J K GY gyn gxn g T : Nat)
    (A B : BufView R .real) (u u' : Var pipeShared .real) (dA dB : Var (pipeShared ++ [Ty.real]) .real)
    (hB : Var.split pipeShared dB = .inl u) (hA : Var.split pipeShared dA = .inl u') (hne : u'.idx ≠ u.idx)
    (ws : List (Write R (pipeShared ++ [Ty.real])))
    (hmem : ∀ w, w ∈ ws ↔
      (∃ (e : Nat) (_ : e < wy * (gm * v) * kv) (_ : 0 < wy * wx) (c : Fin v),
          w = pTileA wy gm kv v GY I K gyn gxn g A dA T e c.val) ∨
      (∃ (e : Nat) (_ : e < kv * v * (wx * gn)) (_ : 0 < wy * wx) (c : Fin v),
          w = pTileB wx gn kv v GY J K gyn gxn g B dB T e c.val))
    (kk j : Nat) (hk : kk < kv * v) (hj : j < wx * (gn * v)) (hL : 0 < wy * wx) (old : R) :
    Write.valueAt (S := regSig) u (kk * (wx * (gn * v)) + j) old ws
      = padRead (batB GY J K gyn gxn g B) K J (T * (kv * v) + kk) (gx gxn g * (wx * (gn * v)) + j) := by
  have hjv : j / v * v + j % v = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j v
  have hjq : j / v < wx * gn :=
    Nat.div_lt_of_lt_mul (by rw [show v * (wx * gn) = wx * (gn * v) by ring]; exact hj)
  have hpos : 0 < wx * gn := Nat.lt_of_le_of_lt (Nat.zero_le _) hjq
  have hslot : (kk * (wx * gn) + j / v) * v + j % v = kk * (wx * (gn * v)) + j := by
    calc (kk * (wx * gn) + j / v) * v + j % v = kk * (wx * (gn * v)) + (j / v * v + j % v) := by ring
      _ = kk * (wx * (gn * v)) + j := by rw [hjv]
  refine valueAt_of_forall _ _ _ _ ?hall ?hex _
  case hall =>
    intro w hw y hy
    rcases (hmem w).mp hw with ⟨e, he, _, c, rfl⟩ | ⟨e, he, _, c, rfl⟩
    · simp only [Write.at?, pTileA, hA, Var.Lemmas.castTo?_ne _ _ _ hne, ite_self, reduceCtorEq] at hy
    · simp only [Write.at?, pTileB, hB, Nat.cast_inj, Var.Lemmas.castTo?_self] at hy
      by_cases hidx : e * v + c.val = kk * (wx * (gn * v)) + j
      · simp only [hidx, ↓reduceIte, Option.some.injEq] at hy
        subst hy
        obtain ⟨he', hc'⟩ := Internal.pos_inj c.isLt (Nat.mod_lt _ hv)
          (show e * v + c.val = (kk * (wx * gn) + j / v) * v + j % v by rw [hslot]; exact hidx)
        have hediv : e / (wx * gn) = kk := by
          rw [he', Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hjq, Nat.zero_add]
        have hemod : e % (wx * gn) = j / v := by
          rw [he', Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjq]
        rw [hediv, hemod, hc', hjv]
      · simp only [hidx, ↓reduceIte, reduceCtorEq] at hy
  case hex =>
    refine ⟨pTileB wx gn kv v GY J K gyn gxn g B dB T (kk * (wx * gn) + j / v) (j % v),
      (hmem _).mpr (Or.inr ⟨_, Internal.slot_lt hk hjq, hL, ⟨j % v, Nat.mod_lt _ hv⟩, rfl⟩), ?_⟩
    simp only [Write.at?, pTileB, hB, Var.Lemmas.castTo?_self, hslot, ↓reduceIte, Option.isSome_some]

/-! ### The stores -/

/-- **The stores of the last step**, for one work item: every entry, at its position in the output, `alpha` times
its sum. -/
theorem Internal.pipeStores_writes (wy wx gm gn v : Nat) (I J K GY : Nat) (alpha : R)
    (gyn gxn g : Nat) (A B : BufView R .real) (sh : Bufs R pipeShared) (lid : Nat)
    (acc : SmallTensor R h(gm * v, gn * v)) :
    Write.toOuts (S := regSig)
        ((pipeStores wy wx gm gn v).writes (pipeCtx (d := 0) I J K GY alpha gyn gxn g A B () sh lid)
          (regLocals wy wx gm gn v GY gyn gxn g lid acc))
      = (List.finRange (gm * v)).flatMap fun (m : Fin (gm * v)) =>
          (List.finRange (gn * v)).flatMap fun (n : Fin (gn * v)) =>
            [({ τ := .real, target := .here,
                idx := ((gyb GY gyn gxn g * (I * J) + rrow wy wx gm v GY gyn gxn g lid m.val * J
                  + rcol wx gn v gxn g lid n.val : Nat) : Int),
                val := alpha * acc[(m, n)] } : Write R [.real])] := by
  unfold pipeStores
  rw [Stmt.Lemmas.writes_seqOf_ofFn _ _ _ (fun _ => by stmt_noassign)]
  simp only [Write.toOuts, List.filterMap_flatMap]
  refine List.flatMap_congr fun m _ => ?_
  rw [Stmt.Lemmas.writes_seqOf_ofFn _ _ _ (fun _ => by stmt_noassign)]
  simp only [List.filterMap_flatMap]
  refine List.flatMap_congr fun n _ => ?_
  simp [regLocals, Stmt.writes, Expr.eval, Env.get, IBin.eval, RBin.eval, stepCtx, Env.append]
  have er : ((gyr GY gyn gxn g : Int) * (↑wy * (↑gm * ↑v)) + ↑(wty wy wx lid) * ↑v
        + (↑↑m / ↑v * (↑v * ↑wy) + ↑↑m % ↑v))
      = ((rrow wy wx gm v GY gyn gxn g lid m.val : Nat) : Int) := by
    unfold rrow regRow; push_cast; ring
  have ec : ((gx gxn g : Int) * (↑wx * (↑gn * ↑v)) + ↑(wtx wx lid) * ↑v
        + (↑↑n / ↑v * (↑v * ↑wx) + ↑↑n % ↑v))
      = ((rcol wx gn v gxn g lid n.val : Nat) : Int) := by
    unfold rcol regCol; push_cast; ring
  rw [er, ec]
  simp [Var.split, Expr.Lemmas.eval_matGet, Expr.eval, Env.get]

/-! ### What a group stores -/

/-- The shared arrays `u` (of `A`) and `u'` (of `B`) hold the tile `T` of `k`. -/
def PipeTile (wy wx gm gn kv v I J K GY : Nat) (A B : BufView R .real) (gyn gxn g T : Nat)
    (u u' : Var pipeShared .real) (sh : Bufs R pipeShared) : Prop :=
  (∀ (k r : Nat), k < kv * v → r < wy * (gm * v) →
    (Bufs.get u sh).get (k * (wy * (gm * v)) + r)
      = padRead (batA GY I K gyn gxn g A) I K (gyr GY gyn gxn g * (wy * (gm * v)) + r) (T * (kv * v) + k)) ∧
  (∀ (k j : Nat), k < kv * v → j < wx * (gn * v) →
    (Bufs.get u' sh).get (k * (wx * (gn * v)) + j)
      = padRead (batB GY J K gyn gxn g B) K J (T * (kv * v) + k) (gx gxn g * (wx * (gn * v)) + j))

/-- The state of a group of `gemmPipe` after `t2` iterations of its loop: nothing stored to the output, the shared
tiles have their sizes, `As0`, `Bs0` hold the tile `2 t2` when there is one, and every work item holds its position
and the folds of the first `2 t2 bk` terms. -/
def PipeInv (wy wx gm gn kv v I J K GY : Nat) (A B : BufView R .real) (gyn gxn g : Nat) (t2 : Nat)
    (st : GroupState R pipeShared [.real] (wy * wx) (RegPriv gm gn v)) : Prop :=
  st.out = [] ∧
  (Bufs.get (Var.here : Var pipeShared .real) st.sh).size = kv * v * (wy * (gm * v)) ∧
  (Bufs.get (Var.here.there : Var pipeShared .real) st.sh).size = kv * v * (wx * (gn * v)) ∧
  (Bufs.get (Var.here.there.there : Var pipeShared .real) st.sh).size = kv * v * (wy * (gm * v)) ∧
  (Bufs.get (Var.here.there.there.there : Var pipeShared .real) st.sh).size = kv * v * (wx * (gn * v)) ∧
  ((2 * t2 + 1) * (kv * v) ≤ K →
    PipeTile wy wx gm gn kv v I J K GY A B gyn gxn g (2 * t2) Var.here Var.here.there st.sh) ∧
  ∀ (lid : Nat) (h : lid < wy * wx), ∃ acc, st.pv[lid] = regLocals wy wx gm gn v GY gyn gxn g lid acc ∧
    RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid (2 * t2 * (kv * v)) acc

/-- The terms of a tile, for a work item of the group: the locals stay of the form `regLocals`, the sums go from
`T bk` terms to `(T + 1) bk`. -/
theorem Internal.pipeTerms_pv (wy wx gm gn kv v : Nat) (hv : 0 < v) {d : Nat} (va vb : Var (PS d).bufs .real)
    (u u' : Var pipeShared .real) (hva : va = Var.inl u) (hvb : vb = Var.inl u')
    (I J K GY : Nat) (alpha : R) (gyn gxn g : Nat) (A B : BufView R .real) (δ : Env R (counters d))
    (sh : Bufs R pipeShared) (T : Nat) (hT : (T + 1) * (kv * v) ≤ K)
    (hAsz : (Bufs.get u sh).size = kv * v * (wy * (gm * v))) (hBsz : (Bufs.get u' sh).size = kv * v * (wx * (gn * v)))
    (htile : PipeTile wy wx gm gn kv v I J K GY A B gyn gxn g T u u' sh)
    (lid : Nat) (hlid : lid < wy * wx) (acc : SmallTensor R h(gm * v, gn * v))
    (hacc : RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid (T * (kv * v)) acc) :
    ∃ acc', (pipeTerms wy wx gm gn kv v va vb).eval (pipeCtx I J K GY alpha gyn gxn g A B δ sh lid)
        (regLocals wy wx gm gn v GY gyn gxn g lid acc) = regLocals wy wx gm gn v GY gyn gxn g lid acc' ∧
      RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid ((T + 1) * (kv * v)) acc' := by
  subst hva hvb
  have ga : Bufs.get (Var.inl u : Var (PS d).bufs .real) (pipeCtx I J K GY alpha gyn gxn g A B δ sh lid).bufs
      = Bufs.get u sh := Bufs.Lemmas.get_append_inl u sh _
  have gb : Bufs.get (Var.inl u' : Var (PS d).bufs .real) (pipeCtx I J K GY alpha gyn gxn g A B δ sh lid).bufs
      = Bufs.get u' sh := Bufs.Lemmas.get_append_inl u' sh _
  exact Internal.pipeTerms_eval wy wx gm gn kv v hv _ _ I J K GY gyn gxn g A B _ T (by rw [ga]; exact hAsz)
    (by rw [gb]; exact hBsz) (fun k r hk hr => by rw [ga]; exact htile.1 k r hk hr)
    (fun k j hk hj => by rw [gb]; exact htile.2 k j hk hj) lid hlid hT acc hacc

/-- The parameters of `gemmPipe` inside its loop. -/
abbrev pipeParams (I J K GY : Nat) (alpha : R) : Env R regSig.params :=
  ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ())))))

/-- **The stores of the first step of an iteration**: those of the loads of the tile `2 t2 + 1` into `As1`, `Bs1`. -/
theorem Internal.pipe_step2_mem (wy wx gm gn kv v : Nat) (hv : 0 < v) (I J K GY : Nat) (alpha : R) (gyn gxn g : Nat)
    (hex : ExactOK wy wx gm gn kv v I J K GY gxn) (A B : BufView R .real) (t2 : Nat)
    (ht : (2 * t2 + 2) * (kv * v) ≤ K) (st : GroupState R pipeShared [.real] (wy * wx) (RegPriv gm gn v))
    (hinv : PipeInv wy wx gm gn kv v I J K GY A B gyn gxn g t2 st) (w : Write R (pipeShared ++ [Ty.real])) :
    (w ∈ (List.finRange (wy * wx)).flatMap fun lid => (gemmPipe.step2 wy wx gm gn kv v).writes
        (pipeCtx (d := 1) I J K GY alpha gyn gxn g A B ((t2 : Int), ()) st.sh lid.val) st.pv[lid]) ↔
      (∃ (e : Nat) (_ : e < wy * (gm * v) * kv) (_ : 0 < wy * wx) (c : Fin v),
          w = pTileA wy gm kv v GY I K gyn gxn g A Var.here.there.there (2 * t2 + 1) e c.val) ∨
      (∃ (e : Nat) (_ : e < kv * v * (wx * gn)) (_ : 0 < wy * wx) (c : Fin v),
          w = pTileB wx gn kv v GY J K gyn gxn g B Var.here.there.there.there (2 * t2 + 1) e c.val) := by
  obtain ⟨_, hA0, hB0, _, _, htile, hpv⟩ := hinv
  have ht1 : (2 * t2 + 1) * (kv * v) ≤ K := le_trans (Nat.mul_le_mul_right _ (by omega)) ht
  rw [Internal.pipe_step2_eq]
  simp only [Stmt.writes, Internal.pipeTerms_writes, List.nil_append]
  refine Internal.pipeLoads_mem wy wx gm gn kv v hv _ _ _ _ _ _ I J K GY alpha gyn gxn g (2 * t2 + 1) A B _ st.sh
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun l x ρ => ?_) hex (by rw [show 2 * t2 + 1 + 1 = 2 * t2 + 2 by ring]; exact ht)
    _ (fun l => ?_) w
  · simp only [Expr.eval, IBin.eval, Env.get, stepCtx, Env.append]; push_cast; ring
  · obtain ⟨acc, he, hacc⟩ := hpv l.val l.isLt
    simp only [Fin.getElem_fin, he]
    obtain ⟨acc', h1, _⟩ := Internal.pipeTerms_pv wy wx gm gn kv v hv _ _ Var.here Var.here.there rfl rfl
      I J K GY alpha gyn gxn g A B _ st.sh (2 * t2) (by rw [show 2 * t2 + 1 = 2 * t2 + 1 by rfl]; exact ht1)
      hA0 hB0 (htile ht1) l.val l.isLt acc (by rw [Nat.mul_assoc] at hacc ⊢; exact hacc)
    exact ⟨acc', h1⟩

/-- The steps of `gemmPipe` store to no output except the last one. -/
theorem Internal.pipe_step1_noOut (wy wx gm gn kv v : Nat) :
    (Prog.step (S := regSig) (shared := pipeShared) (gemmPipe.step1 wy wx gm gn kv v)).noOut = true := by
  simp only [Prog.noOut]; unfold gemmPipe.step1; stmt_stores
theorem Internal.pipe_step2_noOut (wy wx gm gn kv v : Nat) :
    (Prog.step (S := regSig) (shared := pipeShared) (gemmPipe.step2 wy wx gm gn kv v)).noOut = true := by
  simp only [Prog.noOut]
  rw [Internal.pipe_step2_eq]
  simp only [Stmt.storesTo, Internal.pipeTerms_storesTo, List.nil_append]
  unfold pipeLoads; stmt_stores
theorem Internal.pipe_step3_noOut (wy wx gm gn kv v : Nat) :
    (Prog.step (S := regSig) (shared := pipeShared) (gemmPipe.step3 wy wx gm gn kv v)).noOut = true := by
  simp only [Prog.noOut]
  rw [Internal.pipe_step3_eq]
  simp only [Stmt.storesTo, Internal.pipeTerms_storesTo, List.nil_append, List.append_nil]
  unfold pipeLoads; stmt_stores
theorem Internal.pipe_step0_noOut (wy wx gm gn kv v : Nat) :
    (Prog.step (S := regSig) (shared := pipeShared) (gemmPipe.step0 wy wx gm gn kv v)).noOut = true := by
  simp only [Prog.noOut]; unfold gemmPipe.step0; rfl

/-- The state of a group of `gemmPipe` in the middle of the iteration `t2`: `As1`, `Bs1` hold the tile `2 t2 + 1`,
and every work item the folds of the first `(2 t2 + 1) bk` terms. -/
def PipeMid (wy wx gm gn kv v I J K GY : Nat) (A B : BufView R .real) (gyn gxn g : Nat) (t2 : Nat)
    (st : GroupState R pipeShared [.real] (wy * wx) (RegPriv gm gn v)) : Prop :=
  st.out = [] ∧
  (Bufs.get (Var.here : Var pipeShared .real) st.sh).size = kv * v * (wy * (gm * v)) ∧
  (Bufs.get (Var.here.there : Var pipeShared .real) st.sh).size = kv * v * (wx * (gn * v)) ∧
  (Bufs.get (Var.here.there.there : Var pipeShared .real) st.sh).size = kv * v * (wy * (gm * v)) ∧
  (Bufs.get (Var.here.there.there.there : Var pipeShared .real) st.sh).size = kv * v * (wx * (gn * v)) ∧
  PipeTile wy wx gm gn kv v I J K GY A B gyn gxn g (2 * t2 + 1) Var.here.there.there Var.here.there.there.there
    st.sh ∧
  ∀ (lid : Nat) (h : lid < wy * wx), ∃ acc, st.pv[lid] = regLocals wy wx gm gn v GY gyn gxn g lid acc ∧
    RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid ((2 * t2 + 1) * (kv * v)) acc

/-- **The first step of an iteration**: the terms of the tile `2 t2`, and the tile `2 t2 + 1` into `As1`, `Bs1`. -/
theorem Internal.pipe_step2_inv (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (I J K GY : Nat) (alpha : R)
    (gyn gxn g : Nat) (hex : ExactOK wy wx gm gn kv v I J K GY gxn) (A B : BufView R .real) (t2 : Nat)
    (hL : 0 < wy * wx) (ht : (2 * t2 + 2) * (kv * v) ≤ K)
    (st : GroupState R pipeShared [.real] (wy * wx) (RegPriv gm gn v))
    (hinv : PipeInv wy wx gm gn kv v I J K GY A B gyn gxn g t2 st) :
    PipeMid wy wx gm gn kv v I J K GY A B gyn gxn g t2
      ((Prog.step (gemmPipe.step2 wy wx gm gn kv v)).eval (wy * wx) [gyn, gxn] (pipeParams I J K GY alpha)
        (A, (B, ())) g ((t2 : Int), ()) st) := by
  have hmem := Internal.pipe_step2_mem wy wx gm gn kv v hv I J K GY alpha gyn gxn g hex A B t2 ht st hinv
  obtain ⟨hout, hA0, hB0, hA1, hB1, htile, hpv⟩ := hinv
  have ht1 : (2 * t2 + 1) * (kv * v) ≤ K := le_trans (Nat.mul_le_mul_right _ (by omega)) ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨fun k r hk hr => ?_, fun k j hk hj => ?_⟩, fun lid h => ?_⟩
  · rw [out_eval_of_noOut _ _ _ _ _ _ (Internal.pipe_step2_noOut ..)]
    exact hout
  · rw [size_sh_eval]; exact hA0
  · rw [size_sh_eval]; exact hB0
  · rw [size_sh_eval]; exact hA1
  · rw [size_sh_eval]; exact hB1
  · rw [(get_sh_step _ _ _ _ _ _ _ _ Var.here.there.there _ (by rw [hA1]; exact Internal.slot_lt hk hr)).2]
    exact Internal.pipe_valueA wy wx gm gn kv v hv hkv I J K GY gyn gxn g (2 * t2 + 1) A B _ Var.here.there.there.there
      _ _ rfl rfl (by decide) _ hmem k r hk hr hL _
  · rw [(get_sh_step _ _ _ _ _ _ _ _ Var.here.there.there.there _ (by rw [hB1]; exact Internal.slot_lt hk hj)).2]
    exact Internal.pipe_valueB wy wx gm gn kv v hv I J K GY gyn gxn g (2 * t2 + 1) A B _ Var.here.there.there
      _ _ rfl rfl (by decide) _ hmem k j hk hj hL _
  · obtain ⟨acc, he, hacc⟩ := hpv lid h
    rw [pv_eval_step _ _ _ _ _ _ _ _ lid h, he, Internal.pipe_step2_eq]
    simp only [Stmt.eval]
    rw [Stmt.Lemmas.eval_of_noAssign _ _ (Internal.pipeLoads_noAssign ..)]
    exact Internal.pipeTerms_pv wy wx gm gn kv v hv _ _ Var.here Var.here.there rfl rfl
      I J K GY alpha gyn gxn g A B _ st.sh (2 * t2) ht1 hA0 hB0 (htile ht1) lid h acc
      (by rw [Nat.mul_assoc] at hacc ⊢; exact hacc)

/-- **The stores of the second step of an iteration**, when there is a tile `2 t2 + 2`: those of its loads into
`As0`, `Bs0`. -/
theorem Internal.pipe_step3_mem (wy wx gm gn kv v : Nat) (hv : 0 < v) (I J K GY : Nat) (alpha : R) (gyn gxn g : Nat)
    (hex : ExactOK wy wx gm gn kv v I J K GY gxn) (A B : BufView R .real) (t2 : Nat)
    (ht : (2 * t2 + 3) * (kv * v) ≤ K) (st : GroupState R pipeShared [.real] (wy * wx) (RegPriv gm gn v))
    (hmid : PipeMid wy wx gm gn kv v I J K GY A B gyn gxn g t2 st) (w : Write R (pipeShared ++ [Ty.real])) :
    (w ∈ (List.finRange (wy * wx)).flatMap fun lid => (gemmPipe.step3 wy wx gm gn kv v).writes
        (pipeCtx (d := 1) I J K GY alpha gyn gxn g A B ((t2 : Int), ()) st.sh lid.val) st.pv[lid]) ↔
      (∃ (e : Nat) (_ : e < wy * (gm * v) * kv) (_ : 0 < wy * wx) (c : Fin v),
          w = pTileA wy gm kv v GY I K gyn gxn g A Var.here (2 * t2 + 2) e c.val) ∨
      (∃ (e : Nat) (_ : e < kv * v * (wx * gn)) (_ : 0 < wy * wx) (c : Fin v),
          w = pTileB wx gn kv v GY J K gyn gxn g B Var.here.there (2 * t2 + 2) e c.val) := by
  obtain ⟨_, _, _, hA1, hB1, htile, hpv⟩ := hmid
  have ht2 : (2 * t2 + 2) * (kv * v) ≤ K := le_trans (Nat.mul_le_mul_right _ (by omega)) ht
  rw [Internal.pipe_step3_eq]
  simp only [Stmt.writes, Internal.pipeTerms_writes, List.nil_append]
  have hc : ∀ (l : Nat) (ρ : Env R (RegPriv gm gn v)),
      (Expr.icmp (S := PS 1) (Γ := RegPriv gm gn v) Cmp.le
        (Expr.ibin IBin.add (Expr.ibin IBin.mul (Expr.param Var.here.there) (Expr.litInt (2 * ↑(kv * v))))
          (Expr.litInt (3 * ↑(kv * v))))
        (Expr.param Var.here.there.there.there.there)).eval
        (pipeCtx (d := 1) I J K GY alpha gyn gxn g A B ((t2 : Int), ()) st.sh l) ρ = true := by
    intro l ρ
    simp only [Expr.eval, IBin.eval, Cmp.evalInt, Env.get, stepCtx, Env.append, decide_eq_true_eq]
    have : ((t2 * (2 * (kv * v)) + 3 * (kv * v) : Nat) : Int) ≤ (K : Int) := by
      exact_mod_cast (show t2 * (2 * (kv * v)) + 3 * (kv * v) ≤ K by nlinarith)
    push_cast at this
    exact this
  simp only [hc, Bool.cond_true]
  refine Internal.pipeLoads_mem wy wx gm gn kv v hv _ _ _ _ _ _ I J K GY alpha gyn gxn g (2 * t2 + 2) A B _ st.sh
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun l x ρ => ?_) hex
    (by rw [show 2 * t2 + 2 + 1 = 2 * t2 + 3 by ring]; exact ht) _ (fun l => ?_) w
  · simp only [Expr.eval, IBin.eval, Env.get, stepCtx, Env.append]; push_cast; ring
  · obtain ⟨acc, he, hacc⟩ := hpv l.val l.isLt
    simp only [Fin.getElem_fin, he]
    obtain ⟨acc', h1, _⟩ := Internal.pipeTerms_pv wy wx gm gn kv v hv _ _ Var.here.there.there
      Var.here.there.there.there rfl rfl I J K GY alpha gyn gxn g A B _ st.sh (2 * t2 + 1) ht2
      hA1 hB1 htile l.val l.isLt acc hacc
    exact ⟨acc', h1⟩

/-- **The second step of an iteration**: the terms of the tile `2 t2 + 1`, and the tile `2 t2 + 2`, if any, into
`As0`, `Bs0`. -/
theorem Internal.pipe_step3_inv (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (I J K GY : Nat) (alpha : R)
    (gyn gxn g : Nat) (hex : ExactOK wy wx gm gn kv v I J K GY gxn) (A B : BufView R .real) (t2 : Nat)
    (hL : 0 < wy * wx) (ht : (2 * t2 + 2) * (kv * v) ≤ K)
    (st : GroupState R pipeShared [.real] (wy * wx) (RegPriv gm gn v))
    (hmid : PipeMid wy wx gm gn kv v I J K GY A B gyn gxn g t2 st) :
    PipeInv wy wx gm gn kv v I J K GY A B gyn gxn g (t2 + 1)
      ((Prog.step (gemmPipe.step3 wy wx gm gn kv v)).eval (wy * wx) [gyn, gxn] (pipeParams I J K GY alpha)
        (A, (B, ())) g ((t2 : Int), ()) st) := by
  have hmem := fun (ht3 : (2 * t2 + 3) * (kv * v) ≤ K) =>
    Internal.pipe_step3_mem wy wx gm gn kv v hv I J K GY alpha gyn gxn g hex A B t2 ht3 st hmid
  obtain ⟨hout, hA0, hB0, hA1, hB1, htile, hpv⟩ := hmid
  refine ⟨?_, ?_, ?_, ?_, ?_, fun ht3 => ⟨fun k r hk hr => ?_, fun k j hk hj => ?_⟩, fun lid h => ?_⟩
  · rw [out_eval_of_noOut _ _ _ _ _ _ (Internal.pipe_step3_noOut ..)]
    exact hout
  · rw [size_sh_eval]; exact hA0
  · rw [size_sh_eval]; exact hB0
  · rw [size_sh_eval]; exact hA1
  · rw [size_sh_eval]; exact hB1
  · rw [show 2 * (t2 + 1) + 1 = 2 * t2 + 3 by ring] at ht3
    rw [(get_sh_step _ _ _ _ _ _ _ _ Var.here _ (by rw [hA0]; exact Internal.slot_lt hk hr)).2,
      show 2 * (t2 + 1) = 2 * t2 + 2 by ring]
    exact Internal.pipe_valueA wy wx gm gn kv v hv hkv I J K GY gyn gxn g (2 * t2 + 2) A B _ Var.here.there
      _ _ rfl rfl (by decide) _ (hmem ht3) k r hk hr hL _
  · rw [show 2 * (t2 + 1) + 1 = 2 * t2 + 3 by ring] at ht3
    rw [(get_sh_step _ _ _ _ _ _ _ _ Var.here.there _ (by rw [hB0]; exact Internal.slot_lt hk hj)).2,
      show 2 * (t2 + 1) = 2 * t2 + 2 by ring]
    exact Internal.pipe_valueB wy wx gm gn kv v hv I J K GY gyn gxn g (2 * t2 + 2) A B _ Var.here
      _ _ rfl rfl (by decide) _ (hmem ht3) k j hk hj hL _
  · obtain ⟨acc, he, hacc⟩ := hpv lid h
    rw [pv_eval_step _ _ _ _ _ _ _ _ lid h, he, Internal.pipe_step3_eq]
    simp only [Stmt.eval]
    rw [Stmt.Lemmas.eval_of_noAssign _ _ (Internal.pipeLoads_noAssign ..), Bool.cond_self]
    obtain ⟨acc', h1, h2⟩ := Internal.pipeTerms_pv wy wx gm gn kv v hv _ _ Var.here.there.there
      Var.here.there.there.there rfl rfl I J K GY alpha gyn gxn g A B _ st.sh (2 * t2 + 1) ht hA1 hB1 htile lid h acc hacc
    refine ⟨acc', ?_, ?_⟩
    · exact h1
    · rw [show 2 * (t2 + 1) * (kv * v) = (2 * t2 + 1 + 1) * (kv * v) by ring]; exact h2

/-- **The step that loads the first tile** into `As0`, `Bs0`. -/
theorem Internal.pipe_step1_inv (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (I J K GY : Nat) (alpha : R)
    (gyn gxn g : Nat) (hex : ExactOK wy wx gm gn kv v I J K GY gxn) (A B : BufView R .real) (hL : 0 < wy * wx)
    (st : GroupState R pipeShared [.real] (wy * wx) (RegPriv gm gn v)) (hout : st.out = [])
    (hA0 : (Bufs.get (Var.here : Var pipeShared .real) st.sh).size = kv * v * (wy * (gm * v)))
    (hB0 : (Bufs.get (Var.here.there : Var pipeShared .real) st.sh).size = kv * v * (wx * (gn * v)))
    (hA1 : (Bufs.get (Var.here.there.there : Var pipeShared .real) st.sh).size = kv * v * (wy * (gm * v)))
    (hB1 : (Bufs.get (Var.here.there.there.there : Var pipeShared .real) st.sh).size = kv * v * (wx * (gn * v)))
    (hpv : ∀ (lid : Nat) (h : lid < wy * wx), ∃ acc, st.pv[lid] = regLocals wy wx gm gn v GY gyn gxn g lid acc ∧
      RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid 0 acc) :
    PipeInv wy wx gm gn kv v I J K GY A B gyn gxn g 0
      ((Prog.step (gemmPipe.step1 wy wx gm gn kv v)).eval (wy * wx) [gyn, gxn] (pipeParams I J K GY alpha)
        (A, (B, ())) g () st) := by
  have hmem := fun (ht : (0 + 1) * (kv * v) ≤ K) => Internal.pipeLoads_mem wy wx gm gn kv v hv (d := 0)
    Var.here.there Var.here.there.there Var.here.there.there.there Var.here Var.here.there (Expr.litInt 0)
    I J K GY alpha gyn gxn g 0 A B () st.sh (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => by simp [Expr.eval]) hex ht
    (fun l => st.pv[l]) (fun l => (hpv l.val l.isLt).imp fun _ h => h.1)
  refine ⟨?_, ?_, ?_, ?_, ?_, fun ht => ⟨fun k r hk hr => ?_, fun k j hk hj => ?_⟩, fun lid h => ?_⟩
  · rw [out_eval_of_noOut _ _ _ _ _ _ (Internal.pipe_step1_noOut ..)]
    exact hout
  · rw [size_sh_eval]; exact hA0
  · rw [size_sh_eval]; exact hB0
  · rw [size_sh_eval]; exact hA1
  · rw [size_sh_eval]; exact hB1
  · rw [(get_sh_step _ _ _ _ _ _ _ _ Var.here _ (by rw [hA0]; exact Internal.slot_lt hk hr)).2]
    exact Internal.pipe_valueA wy wx gm gn kv v hv hkv I J K GY gyn gxn g (2 * 0) A B _ Var.here.there
      _ _ rfl rfl (by decide) _ (fun w => by rw [Internal.pipe_step1_eq]; exact hmem (by simpa using ht) w)
      k r hk hr hL _
  · rw [(get_sh_step _ _ _ _ _ _ _ _ Var.here.there _ (by rw [hB0]; exact Internal.slot_lt hk hj)).2]
    exact Internal.pipe_valueB wy wx gm gn kv v hv I J K GY gyn gxn g (2 * 0) A B _ Var.here
      _ _ rfl rfl (by decide) _ (fun w => by rw [Internal.pipe_step1_eq]; exact hmem (by simpa using ht) w)
      k j hk hj hL _
  · obtain ⟨acc, he, hacc⟩ := hpv lid h
    rw [pv_eval_step _ _ _ _ _ _ _ _ lid h, he, Internal.pipe_step1_eq,
      Stmt.Lemmas.eval_of_noAssign _ _ (Internal.pipeLoads_noAssign ..)]
    exact ⟨acc, rfl, by simpa using hacc⟩

/-- With the exact loads every entry of a work item is inside the product of its batch element. -/
theorem Internal.pipe_inside (wy wx gm gn kv v I J K GY gyn gxn g lid : Nat) (hv : 0 < v)
    (hex : ExactOK wy wx gm gn kv v I J K GY gxn) (hlid : lid < wy * wx) (m : Fin (gm * v)) (n : Fin (gn * v)) :
    rrow wy wx gm v GY gyn gxn g lid m.val < I ∧ rcol wx gn v gxn g lid n.val < J := by
  obtain ⟨_, _, hGY, hGI, hgx, hgJ⟩ := hex
  have hwy : 0 < wy := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hlid)
  have hwx : 0 < wx := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hlid)
  have hr := Internal.regRow_lt wy v gm _ _ (Nat.mod_lt (lid / wx) hwy) m.isLt hv
  have hc := Internal.regCol_lt wx v gn _ _ (Nat.mod_lt (lid / 1) hwx) n.isLt hv
  have hgyr : gyr GY gyn gxn g < GY := Nat.mod_lt _ hGY
  have hgxl : gx gxn g < gxn := by unfold gx; exact Nat.mod_lt _ hgx
  constructor
  · unfold rrow
    calc gyr GY gyn gxn g * (wy * (gm * v)) + regRow wy v (wty wy wx lid) m.val
        < (gyr GY gyn gxn g + 1) * (wy * (gm * v)) := by rw [Nat.succ_mul]; unfold wty; omega
      _ ≤ GY * (wy * (gm * v)) := Nat.mul_le_mul_right _ hgyr
      _ ≤ I := hGI
  · unfold rcol
    calc gx gxn g * (wx * (gn * v)) + regCol wx v (wtx wx lid) n.val
        < (gx gxn g + 1) * (wx * (gn * v)) := by rw [Nat.succ_mul]; unfold wtx; omega
      _ ≤ gxn * (wx * (gn * v)) := Nat.mul_le_mul_right _ hgxl
      _ ≤ J := hgJ

/-- **The last step**, for one work item: the terms of the last tile when the number of tiles is odd, then `alpha`
times every sum, which now has its `K` terms, at its place in the output. -/
theorem Internal.pipe_step4_out (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (I J K GY : Nat) (alpha : R)
    (gyn gxn g : Nat) (hex : ExactOK wy wx gm gn kv v I J K GY gxn) (A B : BufView R .real)
    (st : GroupState R pipeShared [.real] (wy * wx) (RegPriv gm gn v))
    (hinv : PipeInv wy wx gm gn kv v I J K GY A B gyn gxn g (K / (2 * (kv * v))) st)
    (lid : Fin (wy * wx)) :
    Write.toOuts (S := regSig) ((gemmPipe.step4 wy wx gm gn kv v).writes
        (pipeCtx (d := 0) I J K GY alpha gyn gxn g A B () st.sh lid.val) (st.pv[lid.val]'lid.isLt))
      = (List.finRange (gm * v)).flatMap fun (m : Fin (gm * v)) =>
          (List.finRange (gn * v)).flatMap fun (n : Fin (gn * v)) =>
            let row := rrow wy wx gm v GY gyn gxn g lid.val m.val
            let col := rcol wx gn v gxn g lid.val n.val
            if row < I ∧ col < J then
              [({ τ := .real, target := .here, idx := ((gyb GY gyn gxn g * (I * J) + row * J + col : Nat) : Int),
                  val := alpha * entry (batA GY I K gyn gxn g A) (batB GY J K gyn gxn g B) J K row col K } :
                Write R [.real])]
            else [] := by
  have hb : 0 < kv * v := Nat.mul_pos hkv hv
  obtain ⟨_, hA0, hB0, _, _, htile, hpv⟩ := hinv
  obtain ⟨acc, he, hacc⟩ := hpv lid.val lid.isLt
  set N := K / (2 * (kv * v)) with hN
  have hKb := hex.1
  obtain ⟨q, hq⟩ : ∃ q, K = kv * v * q := ⟨K / (kv * v), (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hKb)).symm⟩
  have hNq : N = q / 2 := by
    rw [hN, hq, show 2 * (kv * v) = kv * v * 2 by ring, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ hb]
  have hKq : K / (kv * v) = q := by rw [hq, Nat.mul_div_cancel_left _ hb]
  -- the sums after the last step, with their `K` terms
  obtain ⟨accF, hF, haccF⟩ : ∃ accF,
      (Stmt.ite (S := PS 0) (Γ := RegPriv gm gn v)
          (Expr.icmp Cmp.eq
            (Expr.ibin IBin.mod (Expr.ibin IBin.div (Expr.param Var.here.there.there.there) (Expr.litInt ↑(kv * v)))
              (Expr.litInt 2))
            (Expr.litInt 1))
          (pipeTerms wy wx gm gn kv v (d := 0) Var.here Var.here.there) Stmt.skip).eval
        (pipeCtx (d := 0) I J K GY alpha gyn gxn g A B () st.sh lid.val) (regLocals wy wx gm gn v GY gyn gxn g lid.val acc)
        = regLocals wy wx gm gn v GY gyn gxn g lid.val accF ∧
      RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid.val K accF := by
    simp only [Stmt.eval, Expr.eval, IBin.eval, Cmp.evalInt, Env.get, stepCtx, Env.append]
    have hK' : ((K : Int).tdiv ((kv * v : Nat) : Int)) = (q : Int) := by
      rw [← Int.ofNat_tdiv, hKq]
    rw [hK', show ((q : Int).tmod 2) = ((q % 2 : Nat) : Int) from (Int.ofNat_tmod q 2).symm]
    rcases Nat.mod_two_eq_zero_or_one q with h2 | h2
    · simp only [h2, Nat.cast_zero]
      refine ⟨acc, rfl, ?_⟩
      have : 2 * N * (kv * v) = K := by
        rw [hNq, hq, Nat.mul_comm (kv * v) q, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)]
      rw [this] at hacc; exact hacc
    · simp only [h2, Nat.cast_one]
      have h2N : (2 * N + 1) * (kv * v) = K := by
        have := Nat.div_add_mod q 2
        rw [h2] at this
        rw [hNq, hq, Nat.mul_comm (kv * v) q]
        congr 1
      obtain ⟨acc', h1, h3⟩ := Internal.pipeTerms_pv wy wx gm gn kv v hv (d := 0) _ _ Var.here Var.here.there rfl rfl
        I J K GY alpha gyn gxn g A B () st.sh (2 * N) (le_of_eq h2N) hA0 hB0 (htile (le_of_eq h2N)) lid.val lid.isLt
        acc hacc
      refine ⟨acc', ?_, ?_⟩
      · exact h1
      · rw [h2N] at h3; exact h3
  rw [Internal.pipe_step4_eq]
  simp only [Stmt.writes, he]
  rw [Internal.pipeTerms_writes, Bool.cond_self, List.nil_append, hF,
    Internal.pipeStores_writes wy wx gm gn v I J K GY alpha gyn gxn g A B st.sh lid.val accF]
  refine List.flatMap_congr fun m _ => List.flatMap_congr fun n _ => ?_
  have hin := Internal.pipe_inside wy wx gm gn kv v I J K GY gyn gxn g lid.val hv hex lid.isLt m n
  simp only [hin, and_self, ↓reduceIte, haccF m n hin.1 hin.2]

/-- **What a group of `gemmPipe` stores**: the stores of `gemmRegB … false true` (`Internal.evalGroup_regB`), for
the launches of `Gemm.ExactOK`. -/
theorem Internal.evalGroup_pipe (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (hL : 0 < wy * wx)
    (I J K GY : Nat) (alpha : R) (gyn gxn : Nat) (hex : ExactOK wy wx gm gn kv v I J K GY gxn)
    (A B : BufView R .real) (g : Nat) :
    (gemmPipe wy wx gm gn kv v).evalGroup (R := R) ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ())))))
        (A, (B, ())) [gyn, gxn] g
      = (List.finRange (wy * wx)).flatMap fun (lid : Fin (wy * wx)) =>
          (List.finRange (gm * v)).flatMap fun (m : Fin (gm * v)) =>
            (List.finRange (gn * v)).flatMap fun (n : Fin (gn * v)) =>
              let row := rrow wy wx gm v GY gyn gxn g lid.val m.val
              let col := rcol wx gn v gxn g lid.val n.val
              if row < I ∧ col < J then
                [({ τ := .real, target := .here, idx := ((gyb GY gyn gxn g * (I * J) + row * J + col : Nat) : Int),
                    val := alpha * entry (batA GY I K gyn gxn g A) (batB GY J K gyn gxn g B) J K row col K } :
                  Write R [.real])]
              else [] := by
  have hb : 0 < kv * v := Nat.mul_pos hkv hv
  unfold Kernel.evalGroup Kernel.initState Kernel.groupSize
  rw [gemmPipe.body_eq]
  dsimp only [gemmPipe]
  simp only [out_eval_letMut, eval_seq, eval_skip]
  rw [out_eval_step]
  rw [show axesSize [wy, wx] = wy * wx from rfl]
  generalize hst0 : Prog.eval (R := R) _ _ _ _ _ (Prog.step (gemmPipe.step0 wy wx gm gn kv v)) _ _ = st0
  have h0 : st0.out = [] ∧
      (Bufs.get (Var.here : Var pipeShared .real) st0.sh).size = kv * v * (wy * (gm * v)) ∧
      (Bufs.get (Var.here.there : Var pipeShared .real) st0.sh).size = kv * v * (wx * (gn * v)) ∧
      (Bufs.get (Var.here.there.there : Var pipeShared .real) st0.sh).size = kv * v * (wy * (gm * v)) ∧
      (Bufs.get (Var.here.there.there.there : Var pipeShared .real) st0.sh).size = kv * v * (wx * (gn * v)) ∧
      ∀ (lid : Nat) (h : lid < wy * wx), ∃ acc, st0.pv[lid] = regLocals wy wx gm gn v GY gyn gxn g lid acc ∧
        RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid 0 acc := by
    subst hst0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [out_eval_of_noOut _ _ _ _ _ _ (Internal.pipe_step0_noOut ..)]
    · rw [size_sh_eval]; rfl
    · rw [size_sh_eval]; rfl
    · rw [size_sh_eval]; rfl
    · rw [size_sh_eval]; rfl
    · intro lid h
      refine ⟨SmallTensor.ofFn2 fun _ _ => litNatVal 0, ?_, fun m n _ _ => ?_⟩
      · rw [pv_eval_step _ _ _ _ _ _ _ _ lid h]
        unfold gemmPipe.step0
        have eg : ((g : Int) / (gxn : Int)).tmod (GY : Int) = ((gyr GY gyn gxn g : Nat) : Int) := by
          rw [gyr, Gemm.Internal.gy_eq]; norm_cast
        have eb : ((g : Int) / (gxn : Int)).tdiv (GY : Int) = ((gyb GY gyn gxn g : Nat) : Int) := by
          rw [gyb, Gemm.Internal.gy_eq]; norm_cast
        simp [Env.get, eg, eb, regLocals, Stmt.eval, Expr.Lemmas.eval_ofFn2, Expr.eval, Env.set, IBin.eval, stepCtx,
          Env.append, wty, wtx, gx, axisIndex, axisStride, axisEnv, axisEnvFrom, axesSize]
      · simp [entry, litNatVal]
  obtain ⟨h0o, h0A0, h0B0, h0A1, h0B1, h0pv⟩ := h0
  have h1 := Internal.pipe_step1_inv wy wx gm gn kv v hv hkv I J K GY alpha gyn gxn g hex A B hL st0 h0o h0A0 h0B0
    h0A1 h0B1 h0pv
  clear hst0
  generalize hst1 : Prog.eval (R := R) _ _ _ _ _ (Prog.step (gemmPipe.step1 wy wx gm gn kv v)) _ st0 = st1 at h1
  generalize hstL : Prog.eval (R := R) _ _ _ _ _ (Prog.forRange _ _ _) _ st1 = stL
  have hcount : (((K : Int).tdiv (2 * ((kv * v : Nat) : Int))) - 0).toNat = K / (2 * (kv * v)) := by
    rw [Int.sub_zero, show (2 * ((kv * v : Nat) : Int)) = ((2 * (kv * v) : Nat) : Int) by push_cast; ring,
      ← Int.ofNat_tdiv, Int.toNat_natCast]
  have hL' : PipeInv wy wx gm gn kv v I J K GY A B gyn gxn g
      ((((K : Int).tdiv (2 * ((kv * v : Nat) : Int))) - 0).toNat) stL := by
    subst hstL
    refine eval_forRange_inv (S := regSig) _ _ _ _ _ _ _ _ _ _ (PipeInv wy wx gm gn kv v I J K GY A B gyn gxn g) h1 ?_
    intro t st' ht hinv
    have ht' : t < K / (2 * (kv * v)) := by
      rw [← hcount]; simpa [Expr.eval, uniformCtx, Env.get, Env.append, IBin.eval] using ht
    have ht2 : (2 * t + 2) * (kv * v) ≤ K := by
      have := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hb)).mp ht'
      calc (2 * t + 2) * (kv * v) = (t + 1) * (2 * (kv * v)) := by ring
        _ ≤ K := this
    simp only [eval_seq, eval_skip, Expr.eval, Int.zero_add]
    exact Internal.pipe_step3_inv wy wx gm gn kv v hv hkv I J K GY alpha gyn gxn g hex A B t hL ht2 _
      (Internal.pipe_step2_inv wy wx gm gn kv v hv hkv I J K GY alpha gyn gxn g hex A B t hL ht2 st' hinv)
  rw [hcount] at hL'
  rw [hL'.1, List.nil_append]
  refine List.flatMap_congr fun lid _ => ?_
  rw [Fin.getElem_fin]
  exact Internal.pipe_step4_out wy wx gm gn kv v hv hkv I J K GY alpha gyn gxn g hex A B stL hL' lid

/-! ### Independence -/

theorem Internal.flatMap_sublist {ι β : Type} {l : List ι} {f h : ι → List β} (hs : ∀ i ∈ l, List.Sublist (f i) (h i)) :
    List.Sublist (l.flatMap f) (l.flatMap h) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons a t ih =>
    simp only [List.flatMap_cons]
    exact (hs a List.mem_cons_self).append (ih fun i hi => hs i (List.mem_cons_of_mem _ hi))

/-- **The loads of a tile store to different slots of the shared tiles**, whatever the state: the slot of a store
is given by its vector and its component. -/
theorem Internal.pipeLoads_nodup (wy wx gm gn kv v : Nat) {d : Nat} (vI vJ vK : Var (PS d).params .int)
    (dA dB : Var (PS d).outs .real) (tl : Expr (PS d) (Ty.int :: RegPriv gm gn v) .int)
    (uA uB : Var pipeShared .real) (hA : Var.split pipeShared dA = .inl uA)
    (hB : Var.split pipeShared dB = .inl uB) (hne : uA.idx ≠ uB.idx)
    (c : Fin (wy * wx) → Ctx R (PS d)) (ρ : Fin (wy * wx) → Env R (RegPriv gm gn v))
    (hl : ∀ l, (Expr.param (S := PS d) (Γ := RegPriv gm gn v) Var.here).eval (c l) (ρ l) = (l.val : Int)) :
    ((List.finRange (wy * wx)).flatMap fun l =>
      Write.sharedKeysAll (S := regSig) ((pipeLoads wy wx gm gn kv v vI vJ vK dA dB tl).writes (c l) (ρ l))).Nodup := by
  rcases Nat.eq_zero_or_pos (wy * wx) with h0 | hL
  · have hnil : List.finRange (wy * wx) = [] := List.eq_nil_of_length_eq_zero (by simp [h0])
    rw [hnil]
    exact List.nodup_nil
  unfold pipeLoads
  rw [show axesSize [wy, wx] = wy * wx from rfl]
  unfold Write.sharedKeysAll
  rw [← List.filterMap_flatMap]
  refine (List.Perm.nodup_iff (List.Perm.filterMap _
    ((Stmt.Lemmas.perm_flatMap_writes_seq _ c ρ _ _ (by stmt_noassign)).trans
      (List.Perm.append
        (Stmt.Lemmas.perm_writes_groupFor (wy * wx) _ hL c ρ _ _ hl (by stmt_noassign))
        (Stmt.Lemmas.perm_writes_groupFor (wy * wx) _ hL c ρ _ _ hl (by stmt_noassign)))))).mpr ?_
  rw [List.filterMap_append, List.filterMap_flatMap, List.filterMap_flatMap]
  simp only [Stmt.writes]
  simp only [Stmt.Lemmas.writes_seqOf_ofFn_store, List.filterMap_map]
  simp [hA, hB, Expr.eval, Env.get, IBin.eval]
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine Lemmas.nodup_flatMap_map _ _ _ List.nodup_range (List.nodup_finRange _) ?_
    intro a ha a' ha' c _ c' _ e
    have ha := List.mem_range.mp ha
    have ha' := List.mem_range.mp ha'
    have e' : (a % kv * v + c.val) * (wy * (gm * v)) + a / kv = (a' % kv * v + c'.val) * (wy * (gm * v)) + a' / kv := by
      have := (Prod.mk.inj e).2
      rw [← Int.ofNat_tmod, ← Int.ofNat_tmod] at this
      exact_mod_cast this
    obtain ⟨h1, h2⟩ := Internal.pos_inj (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha))
      (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha')) e'
    obtain ⟨h3, h4⟩ := Internal.pos_inj c.isLt c'.isLt h1
    exact ⟨by rw [← Nat.div_add_mod a kv, ← Nat.div_add_mod a' kv, h2, h3], Fin.ext h4⟩
  · refine Lemmas.nodup_flatMap_map _ _ _ List.nodup_range (List.nodup_finRange _) ?_
    intro a _ a' _ c _ c' _ e
    have e' : a * v + c.val = a' * v + c'.val := by exact_mod_cast (Prod.mk.inj e).2
    obtain ⟨h1, h2⟩ := Internal.pos_inj c.isLt c'.isLt e'
    exact ⟨h1, Fin.ext h2⟩
  · intro x hx y hy
    obtain ⟨a, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a', _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨c', _, rfl⟩ := List.mem_map.mp hy
    intro e
    exact hne (Prod.mk.inj e).1

/-- Every step of `gemmPipe` is safe: the steps that load a tile store to different slots, the others store to no
shared array. -/
theorem Internal.pipe_stepsSafe (wy wx gm gn kv v : Nat) (gdims : List Nat) (params : Env R regSig.params)
    (A B : BufView R .real) (g : Nat) :
    (gemmPipe wy wx gm gn kv v).body.AllSteps
      (fun s => Stmt.StepSafe (R := R) (wy * wx) gdims params (A, (B, ())) g s) := by
  rw [gemmPipe.body_eq]
  dsimp only [gemmPipe]
  simp only [Prog.AllSteps]
  refine ⟨stepSafe_of_noShared _ _ _ _ _ _ (sharedStores_eq_nil _ (by unfold gemmPipe.step0; rfl)), ?_, ⟨?_, ?_, trivial⟩,
    ?_, trivial⟩
  · intro δ sh pv
    rw [Internal.pipe_step1_eq]
    exact Internal.pipeLoads_nodup wy wx gm gn kv v _ _ _ _ _ _ Var.here Var.here.there rfl rfl (by decide)
      (fun l => stepCtx gdims params (A, (B, ())) g δ sh l.val) (fun l => pv[l]) (fun _ => rfl)
  · intro δ sh pv
    rw [Internal.pipe_step2_eq]
    simp only [Stmt.writes, Internal.pipeTerms_writes, List.nil_append]
    exact Internal.pipeLoads_nodup wy wx gm gn kv v _ _ _ _ _ _ Var.here.there.there Var.here.there.there.there rfl rfl
      (by decide) (fun l => stepCtx gdims params (A, (B, ())) g δ sh l.val)
      (fun l => (pipeTerms wy wx gm gn kv v (d := 1) Var.here Var.here.there).eval
        (stepCtx gdims params (A, (B, ())) g δ sh l.val) pv[l]) (fun _ => rfl)
  · intro δ sh pv
    rw [Internal.pipe_step3_eq]
    simp only [Stmt.writes, Internal.pipeTerms_writes, List.nil_append]
    refine List.Sublist.nodup ?_ (Internal.pipeLoads_nodup wy wx gm gn kv v (d := 1) Var.here.there.there
      Var.here.there.there.there Var.here.there.there.there.there Var.here Var.here.there
      (Expr.ibin IBin.sub
        (Expr.ibin IBin.add (Expr.ibin IBin.mul (Expr.param Var.here.there) (Expr.litInt (2 * ↑(kv * v))))
          (Expr.litInt (3 * ↑(kv * v))))
        (Expr.litInt ↑(kv * v)))
      Var.here Var.here.there rfl rfl (by decide) (fun l => stepCtx gdims params (A, (B, ())) g δ sh l.val)
      (fun l => (pipeTerms wy wx gm gn kv v (d := 1) Var.here.there.there Var.here.there.there.there).eval
        (stepCtx gdims params (A, (B, ())) g δ sh l.val) pv[l]) (fun _ => rfl))
    refine Internal.flatMap_sublist fun l _ => ?_
    have key : ∀ (b : Bool) (X : List (Write R (pipeShared ++ [Ty.real]))),
        List.Sublist (Write.sharedKeysAll (S := regSig) (bif b then X else [])) (Write.sharedKeysAll (S := regSig) X) := by
      intro b X; cases b
      · exact List.nil_sublist _
      · exact List.Sublist.refl _
    exact key _ _
  · refine stepSafe_of_noShared _ _ _ _ _ _ (sharedStores_eq_nil _ ?_)
    rw [Internal.pipe_step4_eq]
    simp only [Stmt.storesTo, Internal.pipeTerms_storesTo, List.nil_append, List.append_nil]
    unfold pipeStores; stmt_stores

/-- **The launch of `gemmPipe` is independent**, for the launches of `Gemm.ExactOK`: the proposition that
`Kernel.run` demands. -/
theorem Internal.pipe_independent (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (hL : 0 < wy * wx)
    (I J K GY : Nat) (alpha : R) (gyn gxn : Nat) (hex : ExactOK wy wx gm gn kv v I J K GY gxn)
    (A B : BufView R .real) (m : Nat) :
    (gemmPipe wy wx gm gn kv v).Independent (R := R)
      ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) [gyn, gxn] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => raceFree_of_allSteps _ _ _ _ _ _
    (Internal.pipe_stepsSafe wy wx gm gn kv v [gyn, gxn] _ A B g) () _) ?_
  · unfold Kernel.outStores Kernel.stores
    rw [List.flatMap_assoc]
    have hgrp : (fun g => ((gemmPipe wy wx gm gn kv v).evalGroup (R := R)
          ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ())))))
          (A, (B, ())) [gyn, gxn] g).flatMap (Write.scalarsAt 0))
        = fun g => (List.finRange (wy * wx)).flatMap fun (lid : Fin (wy * wx)) =>
            (List.finRange (gm * v)).flatMap fun (i : Fin (gm * v)) =>
              (List.finRange (gn * v)).flatMap fun (j : Fin (gn * v)) =>
                if rrow wy wx gm v GY gyn gxn g lid.val i.val < I ∧ rcol wx gn v gxn g lid.val j.val < J then
                  [(((gyb GY gyn gxn g * (I * J) + rrow wy wx gm v GY gyn gxn g lid.val i.val * J
                      + rcol wx gn v gxn g lid.val j.val : Nat) : Int),
                    alpha * entry (batA GY I K gyn gxn g A) (batB GY J K gyn gxn g B) J K
                      (rrow wy wx gm v GY gyn gxn g lid.val i.val) (rcol wx gn v gxn g lid.val j.val) K)]
                else [] := by
      funext g
      rw [Internal.evalGroup_pipe wy wx gm gn kv v hv hkv hL I J K GY alpha gyn gxn hex]
      show List.flatMap (Write.scalarsAt (R := R) (outs := [Ty.real]) 0) (List.flatMap _ _) = _
      simp only [List.flatMap_assoc]
      refine List.flatMap_congr fun lid _ => List.flatMap_congr fun i _ => List.flatMap_congr fun j _ => ?_
      split <;> simp [Write.scalarsAt, Var.idx]
    rw [hgrp, Lemmas.flatMap_flatMap_product, Lemmas.flatMap_flatMap_product, Lemmas.flatMap_flatMap_product]
    refine Stores.Lemmas.independent_flatMap_ite _
      (((List.nodup_range.product (List.nodup_finRange _)).product (List.nodup_finRange _)).product
        (List.nodup_finRange _)) _ _ _ ?_
    intro p _ q _ hcp hcq hd
    obtain ⟨h1, h2, h3, h4⟩ := Internal.regB_dest_inj wy wx gm gn v I J GY gyn gxn hv p.1.1.2.isLt q.1.1.2.isLt
      hcp.1 hcq.1 hcp.2 hcq.2 (Int.ofNat.inj hd)
    exact Prod.ext (Prod.ext (Prod.ext h1 (Fin.ext h2)) h3) h4

/-- **The launch of `gemmPipe` stores every entry of the product of every batch element** inside the grid. -/
theorem Internal.pipe_store_mem (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (hL : 0 < wy * wx)
    (I J K GY NB gxn : Nat) (hex : ExactOK wy wx gm gn kv v I J K GY gxn) (alpha : R)
    (A B : BufView R .real) (b i j : Nat) (hb : b < NB) (hi : i < I) (hj : j < J)
    (hgi : i < GY * (wy * (gm * v))) (hgj : j < gxn * (wx * (gn * v))) :
    ((((b * (I * J) + i * J + j : Nat)) : Int),
        alpha * entry (drop A (b * (I * K))) (drop B (b * (K * J))) J K i j K)
      ∈ (gemmPipe wy wx gm gn kv v).outStores (R := R)
          ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) [NB * GY, gxn] 0 := by
  obtain ⟨g, lid, m, n, hg, hl, hgb, hr, hc⟩ :=
    Internal.regB_dest_surj wy wx gm gn v GY NB gxn b i j hv hb hgi hgj
  unfold Kernel.outStores Kernel.stores
  refine List.mem_flatMap.mpr
    ⟨{ τ := .real, target := .here, idx := ((b * (I * J) + i * J + j : Nat) : Int),
       val := alpha * entry (drop A (b * (I * K))) (drop B (b * (K * J))) J K i j K }, ?_, ?_⟩
  rotate_left
  · simp [Write.scalarsAt, Var.idx]
  refine List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, ?_⟩
  rw [Internal.evalGroup_pipe wy wx gm gn kv v hv hkv hL I J K GY alpha (NB * GY) gxn hex]
  refine List.mem_flatMap.mpr ⟨⟨lid, hl⟩, List.mem_finRange _, List.mem_flatMap.mpr ⟨m, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨n, List.mem_finRange _, ?_⟩⟩⟩
  simp only [batA, batB, hgb, hr, hc, hi, hj, and_self, ↓reduceIte]
  exact List.mem_singleton.mpr rfl

/-- **The launch of `gemmPipe` stores to every position of its output** of `NB` batch elements of `I x J`, when the
groups cover the product: the hypothesis of `Kernel.runNewCovered`. -/
theorem Internal.pipe_covers (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (hL : 0 < wy * wx)
    (I J K GY NB gxn : Nat) (hex : ExactOK wy wx gm gn kv v I J K GY gxn) (alpha : R) (A B : BufView R .real)
    (hgI : I ≤ GY * (wy * (gm * v))) (hgJ : J ≤ gxn * (wx * (gn * v))) (d : Fin (NB * (I * J))) :
    ∃ x : R, ((d.val : Int), x) ∈ (gemmPipe wy wx gm gn kv v).outStores (R := R)
      ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) [NB * GY, gxn] 0 := by
  obtain ⟨d, hd⟩ := d
  show ∃ x : R, ((d : Int), x) ∈ _
  have hIJ : 0 < I * J := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hd; omega
  have hI : 0 < I := Nat.pos_of_mul_pos_right hIJ
  have hJ : 0 < J := Nat.pos_of_mul_pos_left hIJ
  have hb : d / (I * J) < NB := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hd (Nat.mul_comm _ _))
  have hi : d / J % I < I := Nat.mod_lt _ hI
  have hj : d % J < J := Nat.mod_lt _ hJ
  have hpos : d / (I * J) * (I * J) + d / J % I * J + d % J = d := by
    have h1 := Nat.div_add_mod d J
    have h2 := Nat.div_add_mod (d / J) I
    have h3 : d / (I * J) = d / J / I := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm J I]
    rw [h3]
    calc d / J / I * (I * J) + d / J % I * J + d % J
        = J * (I * (d / J / I) + d / J % I) + d % J := by ring
      _ = d := by rw [h2, h1]
  have := Internal.pipe_store_mem wy wx gm gn kv v hv hkv hL I J K GY NB gxn hex alpha A B _ _ _ hb hi hj
    (Nat.lt_of_lt_of_le hi hgI) (Nat.lt_of_lt_of_le hj hgJ)
  rw [hpos] at this
  exact ⟨_, this⟩

end Gemm

end NumLean.KernelLang
