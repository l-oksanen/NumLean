module

public import NumLean.Kernel.IR.Internal.Loads
public import NumLean.Kernel.Lib.GemvMat
public import NumLean.Kernel.Lib.Internal.ReduceChunk

/-!
# The rows of a matrix through any layout: what a group stores, the proofs

The proofs of the theorems of `Lib/GemvMatLemmas.lean` that are long, in the namespace `Reduce.Internal`:

* `matGen_eval`, `matFast_eval`: what the two updates of `gemvMatChunk` compute, the second for strides `1`;
* `matUnit_eval`: the condition of the loop for consecutive memory holds only when both strides are `1`;
* `gemvMatChunk_group`: what a group stores (from `Reduce.Lemmas.chunkBody_group`);
* `lane_entry_lt`: the columns of a lane are below `K`;
* `matLane_eq_rowLane`: the lane is `Reduce.rowLane` when its reads are the reads of a layout and of a row-major
  vector;
* `rowLane_congr`: `Reduce.rowLane` reads the columns below `K` of the vector only.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- What the general update of `gemvMatChunk` computes: `fma(A[ao + g * ar + e * ac], x[xo + e * xs], acc)`. -/
theorem Internal.matGen_eval {d : Nat} {ps : List Ty}
    (lift : Var (List.replicate 5 Ty.int) .int →
      Var (wsig (sigU ps [.real, .real]) [Ty.real] d).params .int)
    (e : Expr (wsig (sigU ps [.real, .real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (wsig (sigU ps [.real, .real]) [Ty.real] d)) (f : Nat → Int)
    (hf : ∀ j (hj : j < 5), ctx.params.get (lift (ivar 5 j hj)) = f j) (a : R) (ρ : Env R [.int, .int]) :
    (matGen lift e).eval ctx (a, ρ)
      = (ROps.fma
          (ctx.bufs.2.1.read (f 0 + (axisIndex ctx.odims ctx.gid 1 0 : Nat) * f 1 + e.eval ctx (a, ρ) * f 2))
          (ctx.bufs.2.2.1.read (f 3 + e.eval ctx (a, ρ) * f 4)) a, ρ) := by
  unfold matGen
  rw [Lemmas.fmaAssign_eval]
  refine Prod.ext (congrArg₂ (fun p q => ROps.fma (ctx.bufs.2.1.read p) (ctx.bufs.2.2.1.read q) a) ?_ ?_) rfl
  · show ctx.params.get (lift (ivar 5 0 _)) + _ * ctx.params.get (lift (ivar 5 1 _))
      + _ * ctx.params.get (lift (ivar 5 2 _)) = _
    rw [hf, hf, hf]
    rfl
  · show ctx.params.get (lift (ivar 5 3 _)) + _ * ctx.params.get (lift (ivar 5 4 _)) = _
    rw [hf, hf]

/-- The update of `gemvMatChunk` for strides `ac = 1` and `xs = 1` computes what the general update computes. -/
theorem Internal.matFast_eval {d : Nat} {ps : List Ty}
    (lift : Var (List.replicate 5 Ty.int) .int →
      Var (wsig (sigU ps [.real, .real]) [Ty.real] d).params .int)
    (e : Expr (wsig (sigU ps [.real, .real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (wsig (sigU ps [.real, .real]) [Ty.real] d)) (f : Nat → Int)
    (hf : ∀ j (hj : j < 5), ctx.params.get (lift (ivar 5 j hj)) = f j) (h2 : f 2 = 1) (h4 : f 4 = 1) (a : R)
    (ρ : Env R [.int, .int]) :
    (matFast lift e).eval ctx (a, ρ)
      = (ROps.fma
          (ctx.bufs.2.1.read (f 0 + (axisIndex ctx.odims ctx.gid 1 0 : Nat) * f 1 + e.eval ctx (a, ρ) * f 2))
          (ctx.bufs.2.2.1.read (f 3 + e.eval ctx (a, ρ) * f 4)) a, ρ) := by
  unfold matFast
  rw [Lemmas.fmaAssign_eval, h2, h4, Int.mul_one]
  refine Prod.ext (congrArg₂ (fun p q => ROps.fma (ctx.bufs.2.1.read p) (ctx.bufs.2.2.1.read q) a) ?_ ?_) rfl
  · show ctx.params.get (lift (ivar 5 0 _)) + _ * ctx.params.get (lift (ivar 5 1 _)) + _ = _
    rw [hf, hf]
    rfl
  · show ctx.params.get (lift (ivar 5 3 _)) + _ = _
    rw [hf]

/-- The condition of the loop for consecutive memory holds only when `ac = 1` and `xs = 1`. -/
theorem Internal.matUnit_eval {S : Sig} {Γ : List Ty}
    (lift : Var (List.replicate 5 Ty.int) .int → Var S.params .int) (ctx : Ctx R S) (ρ : Env R Γ) (f : Nat → Int)
    (hf : ∀ k (hk : k < 5), ctx.params.get (lift (ivar 5 k hk)) = f k)
    (h : (matUnit (Γ := Γ) lift).eval ctx ρ = true) : f 2 = 1 ∧ f 4 = 1 := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨Lemmas.unitStride_eval 5 1 (by omega) lift ctx ρ f hf h1,
    Lemmas.unitStride_eval 5 3 (by omega) lift ctx ρ f hf h2⟩

/-- **A group of `gemvMatChunk`**: the row of its index: it stores, there, the halving tree over the lanes of the
row (`Reduce.matLane`); its stores to the shared array go to different locations in every step. In every
model. -/
theorem Internal.gemvMatChunk_group (lg : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G g : Nat) :
    (gemvMatChunk lg).body.RaceFree (R := R) (gemvMatChunk lg).lsize [G]
      (K, Env.ints f 5) (A, (x, ())) g () (gemvMatChunk lg).initState ∧
    (gemvMatChunk lg).evalGroup (R := R) (K, Env.ints f 5) (A, (x, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => matLane A x K (2 ^ lg) (f 0) (f 1) (f 2) (f 3) (f 4) (g : Int) (v : Int)) lg 0 }] := by
  unfold Kernel.evalGroup
  have hL : (0 : Int) < 2 ^ lg := by positivity
  refine Lemmas.chunkBody_group lg (ps := psC 5) (bs := [.real, .real]) _ _ _ _ _ _ [G]
    (K, Env.ints f 5) (A, (x, ())) g _ _ (K.tdiv (2 ^ lg))
    (fun v => (v : Int) + K.tdiv (2 ^ lg) * 2 ^ lg < K)
    (fun v j a => ROps.fma (A.read (f 0 + (g : Int) * f 1 + (v + j * 2 ^ lg) * f 2))
      (x.read (f 3 + (v + j * 2 ^ lg) * f 4)) a)
    (fun v => laneCount K (2 ^ lg) (v : Int)) rfl rfl
    (fun sh v j a p _ => ?_) (fun sh v j a p _ => rfl) ?_
    (fun sh v a p _ => rfl) (fun sh v a p _ => ?_) (fun sh v a p _ => rfl)
    (fun v h => (Lemmas.laneCount_chunk K (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).1)
    (fun v h => (Lemmas.laneCount_chunk K (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).2)
    _ rfl (fun v h => Lemmas.initPv lg v h) rfl
  · refine (Internal.matGen_eval liftC1 _
      (wctx (S := sigU (psC 5) [.real, .real]) (d := 1) [G] (K, Env.ints f 5) (A, (x, ())) g (j, ()) sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) 5 k hk f) a (p, (v : Int), ())).trans ?_
    simp only [entry1, Expr.eval, Env.get, IBin.eval, wctx, Env.append, Lemmas.axisIndex_one]
    rfl
  · rcases Lemmas.loop_cases 1 (fun _ => matUnit liftCU) (.param .here) (2 ^ lg)
      (uctx (R := R) (S := sigU (psC 5) [.real, .real]) [G] (K, Env.ints f 5) (A, (x, ())) g ())
      with ⟨h1, h2⟩ | ⟨_, hc, h1, h2⟩
    · exact Or.inl ⟨le_of_eq h1, h2⟩
    · obtain ⟨hs2, hs4⟩ := Internal.matUnit_eval (Γ := []) liftCU
        (uctx (R := R) (S := sigU (psC 5) [.real, .real]) [G] (K, Env.ints f 5) (A, (x, ())) g ()) () f
        (fun k hk => Env.Lemmas.get_ints (R := R) 5 k hk f) hc
      refine Or.inr ⟨h1, le_of_eq h2, fun sh v j a p _ => ?_, fun sh v j a p _ => rfl⟩
      refine (Internal.matFast_eval liftC1 _
        (wctx (S := sigU (psC 5) [.real, .real]) (d := 1) [G] (K, Env.ints f 5) (A, (x, ())) g (j, ()) sh v) f
        (fun k hk => Env.Lemmas.get_ints (R := R) 5 k hk f) hs2 hs4 a (p, (v : Int), ())).trans ?_
      simp only [entry1, Expr.eval, Env.get, IBin.eval, wctx, Env.append, Lemmas.axisIndex_one]
      rfl
  · refine (Internal.matGen_eval liftC0 _
      (wctx (S := sigU (psC 5) [.real, .real]) (d := 0) [G] (K, Env.ints f 5) (A, (x, ())) g () sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) 5 k hk f) a (p, (v : Int), ())).trans ?_
    simp only [entry0, full0, Expr.eval, Env.get, IBin.eval, wctx, Env.append, Lemmas.axisIndex_one]
    rfl

/-- **The columns of a lane are below `K`**: the entry number `i` of the lane `v` of `L` lanes over `K` columns
is the column `v + i * L`, below `K`. -/
theorem Internal.lane_entry_lt (K L v i : Nat) (hL : 0 < L) (hi : i < laneCount (K : Int) (L : Int) (v : Int)) :
    v + i * L < K := by
  unfold laneCount at hi
  have h0 : (0 : Int) ≤ (K : Int) - (v : Int) + (L : Int) - 1 := by
    by_contra hneg
    have hle : ((K : Int) - (v : Int) + (L : Int) - 1).tdiv (L : Int) ≤ 0 := by
      have := Int.tdiv_nonneg (a := -((K : Int) - (v : Int) + (L : Int) - 1)) (b := (L : Int)) (by omega)
        (by omega)
      rw [Int.neg_tdiv] at this
      omega
    rw [Int.toNat_eq_zero.mpr hle] at hi
    exact Nat.not_lt_zero _ hi
  rw [Int.tdiv_eq_ediv_of_nonneg h0] at hi
  have hq0 : (0 : Int) ≤ ((K : Int) - (v : Int) + (L : Int) - 1) / (L : Int) :=
    Int.ediv_nonneg h0 (by omega)
  have hi' : ((i : Int) + 1) ≤ ((K : Int) - (v : Int) + (L : Int) - 1) / (L : Int) := by omega
  have hmul : ((K : Int) - (v : Int) + (L : Int) - 1) / (L : Int) * (L : Int)
      ≤ (K : Int) - (v : Int) + (L : Int) - 1 := Int.ediv_mul_le _ (by omega)
  have h3 : ((i : Int) + 1) * (L : Int) ≤ ((K : Int) - (v : Int) + (L : Int) - 1) / (L : Int) * (L : Int) :=
    Int.mul_le_mul_of_nonneg_right hi' (by omega)
  have h4 : ((i : Int) + 1) * (L : Int) = (i : Int) * (L : Int) + (L : Int) := by rw [Int.add_mul, Int.one_mul]
  have h5 : ((v + i * L : Nat) : Int) = (v : Int) + (i : Int) * (L : Int) := by push_cast; rfl
  omega

/-- **The lane of `gemvMatChunk` is the lane of `gemvChunkN`** (`Reduce.rowLane`) on a matrix and a vector whose
reads are the same: when the entry `(row, e)` of `A` at `ao + row * ar + e * ac` is the entry that `A'` has at
`F (row * K + e)`, and the entry of `x` at `xo + e * xs` is the entry `e` of `x'`, for every column `e` below
`K`. In every model. -/
theorem Internal.matLane_eq_rowLane (A x A' x' : BufView R .real) (F : Int → Int) (K L : Nat) (hL : 0 < L)
    (ao ar ac xo xs row : Int) (v : Nat)
    (hA : ∀ e : Nat, e < K → A.read (ao + row * ar + (e : Int) * ac) = A'.read (F (row * (K : Int) + (e : Int))))
    (hx : ∀ e : Nat, e < K → x.read (xo + (e : Int) * xs) = x'.read (e : Int)) :
    matLane A x (K : Int) (L : Int) ao ar ac xo xs row (v : Int) = rowLane A' x' F (K : Int) (L : Int) row (v : Int) := by
  unfold matLane rowLane
  refine NumLean.KernelLang.Lemmas.forLoop_congr_states 0 _ _ _ _ fun j hj => ?_
  have hlt := Internal.lane_entry_lt K L v j hL hj
  have he : (v : Int) + ((0 : Int) + (j : Int)) * (L : Int) = ((v + j * L : Nat) : Int) := by
    push_cast; rw [Int.zero_add]
  rw [he, hA _ hlt, hx _ hlt]

/-- **The lane of a row reads the columns below `K` of the vector only**: `Reduce.rowLane` is the same on two
vectors whose entries below `K` are the same. In every model. -/
theorem Internal.rowLane_congr (A x x' : BufView R .real) (F : Int → Int) (K L : Nat) (hL : 0 < L) (row : Int)
    (v : Nat) (hx : ∀ e : Nat, e < K → x.read (e : Int) = x'.read (e : Int)) :
    rowLane A x F (K : Int) (L : Int) row (v : Int) = rowLane A x' F (K : Int) (L : Int) row (v : Int) := by
  unfold rowLane
  refine NumLean.KernelLang.Lemmas.forLoop_congr_states 0 _ _ _ _ fun j hj => ?_
  have hlt := Internal.lane_entry_lt K L v j hL hj
  have he : (v : Int) + ((0 : Int) + (j : Int)) * (L : Int) = ((v + j * L : Nat) : Int) := by
    push_cast; rw [Int.zero_add]
  rw [he, hx _ hlt]

end Reduce

end NumLean.KernelLang
