/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.ExprLemmas
public import NumLean.Kernel.Complex.Lib.Dense
public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.IR.KFunLemmas

/-!
# Complex per-element kernels: what a work item computes

The proofs of the theorems of `Complex/Lib/DenseLemmas.lean`, in the namespace `Cx.Internal`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx.Internal

open Cx.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The loop of a complex sum of products is `Cx.mulSum`. -/
theorem forLoop_mulSum (f g : Int → SmallTensor R h(2)) (n : Nat) :
    forLoop 0 n (fun i a => Cx.muladd a (f i) (g i)) (0 : SmallTensor R h(2))
      = Cx.mulSum (fun k => f (k : Int)) (fun k => g (k : Int)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [KernelLang.Lemmas.forLoop_succ, ih, Int.zero_add]; rfl

/-- The loop of a complex sum is `Cx.sumN`. -/
theorem forLoop_sumN (f : Int → SmallTensor R h(2)) (n : Nat) :
    forLoop 0 n (fun i a => Cx.add a (f i)) (0 : SmallTensor R h(2)) = Cx.sumN (fun k => f (k : Int)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [KernelLang.Lemmas.forLoop_succ, ih, Int.zero_add]; rfl

/-- A sum of products depends on its terms below the count only. -/
theorem mulSum_congr {f g f' g' : Nat → SmallTensor R h(2)} : ∀ (n : Nat),
    (∀ k, k < n → f k = f' k ∧ g k = g' k) → Cx.mulSum f g n = Cx.mulSum f' g' n
  | 0, _ => rfl
  | n + 1, h => by
    show Cx.muladd (Cx.mulSum f g n) (f n) (g n) = Cx.muladd (Cx.mulSum f' g' n) (f' n) (g' n)
    rw [(h n (by omega)).1, (h n (by omega)).2, mulSum_congr n fun k hk => h k (by omega)]

/-- A sum depends on its terms below the count only. -/
theorem sumN_congr {f f' : Nat → SmallTensor R h(2)} : ∀ (n : Nat),
    (∀ k, k < n → f k = f' k) → Cx.sumN f n = Cx.sumN f' n
  | 0, _ => rfl
  | n + 1, h => by
    show Cx.add (Cx.sumN f n) (f n) = Cx.add (Cx.sumN f' n) (f' n)
    rw [h n (by omega), sumN_congr n fun k hk => h k (by omega)]

/-- **What a work item of `cgatherN` computes.** -/
theorem cgatherN_evalAt (r : Nat) (f : Nat → Int) (x : BufView R (.vec 2)) (i : Nat) (odims : List Nat) :
    (cgatherN r).evalAt (R := R) (Env.ints f (3 * r + 1)) (x, ()) i odims
      = x.read (Axes.posZ f r 0 (2 * r) (i : Int)) := by
  have h := Expr.Lemmas.eval_posAt (S := { params := List.replicate (3 * r + 1) Ty.int, bufs := [.vec 2] }) (Γ := [])
    ({ params := Env.ints f (3 * r + 1), bufs := (x, ()), gid := i, odims := odims } : Ctx R _) () r (3 * r + 1) 0
    (2 * r) (by omega) (by omega) id f (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) .gid
  exact congrArg x.read h

/-- **What a work item of `couterK` computes**: `(alpha * u[g / J]) * v[g % J]`. -/
theorem couterK_evalAt (J : Nat) (alpha : SmallTensor R h(2)) (u v : BufView R (.vec 2)) (g : Nat)
    (odims : List Nat) :
    couterK.evalAt (R := R) ((J : Int), (alpha, ())) (u, (v, ())) g odims
      = Cx.mul (Cx.mul alpha (u.read ((g / J : Nat) : Int))) (v.read ((g % J : Nat) : Int)) := by
  simp only [couterK, ElemKernel.evalAt, Body.eval, Expr.eval, Env.get, Env.set, Bufs.get, IBin.eval,
    Expr.loadN, KFun.correct, Vars.vals]
  rw [← Int.ofNat_tdiv, ← Int.ofNat_tmod]
  rfl

/-- **What a work item of `cgemvK` computes**: `alpha` times the fold of the `K` terms `op(A[i, k]) * x[k]` in
the order of `k`. -/
theorem cgemvK_evalAt (conjA : Bool) (K : Nat) (alpha : SmallTensor R h(2)) (A x : BufView R (.vec 2)) (i : Nat)
    (odims : List Nat) :
    (cgemvK conjA).evalAt (R := R) ((K : Int), (alpha, ())) (A, (x, ())) i odims
      = Cx.mul alpha (Cx.mulSum (fun k => Cx.conjIf conjA (A.read (((i * K + k : Nat)) : Int)))
          (fun k => x.read ((k : Nat) : Int)) K) := by
  cases conjA
  · simp only [cgemvK, cgemvK.plain, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get,
      IBin.eval, Expr.loadN, KFun.correct, Vars.vals]
    have key := KernelLang.Lemmas.forLoop_fold_fst (β := Unit) 0 ((K : Int) - 0).toNat
      (fun (k : Int) (acc : SmallTensor R h(2)) => Cx.muladd acc (A.read ((i : Int) * (K : Int) + k)) (x.read k))
      (0, ())
    refine congrArg (Cx.mul alpha) ((congrArg Prod.fst key).trans ?_)
    rw [Int.sub_zero, Int.toNat_natCast]
    refine (forLoop_mulSum _ _ K).trans (mulSum_congr K fun k _ => ⟨?_, rfl⟩)
    show A.read _ = A.read _
    congr 1
  · simp only [cgemvK, cgemvK.conj, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get,
      IBin.eval, Expr.loadN, KFun.correct, Vars.vals]
    have key := KernelLang.Lemmas.forLoop_fold_fst (β := Unit) 0 ((K : Int) - 0).toNat
      (fun (k : Int) (acc : SmallTensor R h(2)) =>
        Cx.muladd acc (Cx.conj (A.read ((i : Int) * (K : Int) + k))) (x.read k))
      (0, ())
    refine congrArg (Cx.mul alpha) ((congrArg Prod.fst key).trans ?_)
    rw [Int.sub_zero, Int.toNat_natCast]
    refine (forLoop_mulSum _ _ K).trans (mulSum_congr K fun k _ => ⟨?_, rfl⟩)
    show Cx.conj (A.read _) = Cx.conj (A.read _)
    congr 2

/-- The three indices of a work item of `cgemmK`, as integers: the divisions of the kernel are those of the
naturals. -/
theorem gemm_indices (I J g : Nat) :
    (g : Int).tdiv ((I : Int) * (J : Int)) = ((g / (I * J) : Nat) : Int)
      ∧ ((g : Int).tdiv (J : Int)).tmod (I : Int) = ((g / J % I : Nat) : Int)
      ∧ (g : Int).tmod (J : Int) = ((g % J : Nat) : Int) :=
  ⟨by rw [← Nat.cast_mul, Int.ofNat_tdiv], by rw [Int.ofNat_tmod, Int.ofNat_tdiv], (Int.ofNat_tmod g J).symm⟩

/-- **What a work item of `cgemmK` computes**: `alpha` times the fold of the terms
`op(A[b, i, k]) * op(B[b, k, j])` in the order of `k`, with `b = g / (I J)`, `i = g / J % I`, `j = g % J`. -/
theorem cgemmK_evalAt (conjA conjB : Bool) (I J K : Nat) (alpha : SmallTensor R h(2)) (A B : BufView R (.vec 2))
    (g : Nat) (odims : List Nat) :
    (cgemmK conjA conjB).evalAt (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) g odims
      = Cx.mul alpha (Cx.mulSum
          (fun k => Cx.conjIf conjA (A.read (((g / (I * J) * (I * K) + g / J % I * K + k : Nat) : Int))))
          (fun k => Cx.conjIf conjB (B.read (((g / (I * J) * (K * J) + k * J + g % J : Nat) : Int)))) K) := by
  obtain ⟨hb, hi, hj⟩ := gemm_indices I J g
  have key := KernelLang.Lemmas.forLoop_fold_fst_dep 0 ((K : Int) - 0).toNat
    (fun (ρ : Int × Int × Int × Unit) (k : Int) (acc : SmallTensor R h(2)) =>
      Cx.muladd acc (Cx.conjIf conjA (A.read (ρ.2.2.1 * ((I : Int) * (K : Int)) + ρ.2.1 * (K : Int) + k)))
        (Cx.conjIf conjB (B.read (ρ.2.2.1 * ((K : Int) * (J : Int)) + k * (J : Int) + ρ.1))))
    ((0 : SmallTensor R h(2)), ((g % J : Nat) : Int), ((g / J % I : Nat) : Int), ((g / (I * J) : Nat) : Int), ())
  have fin : (forLoop 0 ((K : Int) - 0).toNat
      (fun (k : Int) (acc : SmallTensor R h(2)) =>
        Cx.muladd acc
          (Cx.conjIf conjA (A.read (((g / (I * J) : Nat) : Int) * ((I : Int) * (K : Int))
            + ((g / J % I : Nat) : Int) * (K : Int) + k)))
          (Cx.conjIf conjB (B.read (((g / (I * J) : Nat) : Int) * ((K : Int) * (J : Int)) + k * (J : Int)
            + ((g % J : Nat) : Int))))) 0)
      = Cx.mulSum
          (fun k => Cx.conjIf conjA (A.read (((g / (I * J) * (I * K) + g / J % I * K + k : Nat) : Int))))
          (fun k => Cx.conjIf conjB (B.read (((g / (I * J) * (K * J) + k * J + g % J : Nat) : Int)))) K := by
    rw [Int.sub_zero, Int.toNat_natCast]
    refine (forLoop_mulSum _ _ K).trans (mulSum_congr K fun k _ => ⟨?_, ?_⟩)
    · show Cx.conjIf conjA (A.read _) = Cx.conjIf conjA (A.read _)
      congr 2
    · show Cx.conjIf conjB (B.read _) = Cx.conjIf conjB (B.read _)
      congr 2
  refine Eq.trans ?_ (congrArg (Cx.mul alpha) ((congrArg Prod.fst key).trans fin))
  cases conjA <;> cases conjB <;>
    simp only [cgemmK, cgemmK.nn, cgemmK.cn, cgemmK.nc, cgemmK.cc, ElemKernel.evalAt, Body.eval, Stmt.eval,
      Expr.eval, Env.get, Env.set, Bufs.get, IBin.eval, Expr.loadN, KFun.correct, Vars.vals, hb, hi, hj] <;> rfl

/-- **What the work item of `cdotK` computes**: the fold of the `N` terms `conj(x[e]) * y[e]` in the order of
`e`. -/
theorem cdotK_evalAt (N : Nat) (x y : BufView R (.vec 2)) (g : Nat) (odims : List Nat) :
    cdotK.evalAt (R := R) ((N : Int), ()) (x, (y, ())) g odims
      = Cx.mulSum (fun e => Cx.conj (x.read ((e : Nat) : Int))) (fun e => y.read ((e : Nat) : Int)) N := by
  simp only [cdotK, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get,
    Expr.loadN, KFun.correct, Vars.vals]
  have key := KernelLang.Lemmas.forLoop_fold_fst (β := Unit) 0 ((N : Int) - 0).toNat
    (fun (e : Int) (acc : SmallTensor R h(2)) => Cx.muladd acc (Cx.conj (x.read e)) (y.read e)) (0, ())
  refine (congrArg Prod.fst key).trans ?_
  rw [Int.sub_zero, Int.toNat_natCast]
  exact forLoop_mulSum _ _ N

/-- **What the work item of `csumK` computes**: the fold of the `N` entries in their order. -/
theorem csumK_evalAt (N : Nat) (x : BufView R (.vec 2)) (g : Nat) (odims : List Nat) :
    csumK.evalAt (R := R) ((N : Int), ()) (x, ()) g odims = Cx.sumN (fun e => x.read ((e : Nat) : Int)) N := by
  simp only [csumK, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get,
    Expr.loadN, KFun.correct, Vars.vals]
  have key := KernelLang.Lemmas.forLoop_fold_fst (β := Unit) 0 ((N : Int) - 0).toNat
    (fun (e : Int) (acc : SmallTensor R h(2)) => Cx.add acc (x.read e)) (0, ())
  refine (congrArg Prod.fst key).trans ?_
  rw [Int.sub_zero, Int.toNat_natCast]
  exact forLoop_sumN _ N

end Cx.Internal

end NumLean.KernelLang
