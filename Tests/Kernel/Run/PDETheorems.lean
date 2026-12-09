/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Kernel.Run.PDE

/-!
# The PDE kernels compute their plain Lean references

* `laplaceT_eq_laplaceRef`: for **every** model `R` (so for `Float32`, `Float64`, the device scalars and `ℝ`),
  the tensor that one launch of `laplace` returns is `laplaceRef`, the same stencil written in plain Lean. On
  floats this is equality bit for bit: both sides do the same operations in the same order.
* `assembleT_eq_assembleRef`: over `ℝ`, the gather kernel `assembleQ1` (every work item collects the at most four
  elements around its node) returns the tensor of the textbook scatter loop `assembleRef` (every element adds its
  4x4 matrix into the rows of its four nodes), for every mesh size and coefficient field. Over the floats the
  two differ by rounding, since the additions come in another order; the test compares them within `1e-5`.

The proof of the second: `assembleArr_getD` turns the four nested `for` loops with `Array.modify` into a sum of
the contributions that land on an entry (`IsScatter`); `dsum` shows that for a pair of local nodes at most one
element hits a given entry; `assembleQ1_evalAt` unrolls the kernel's two loops into four conditional terms, one
`cell` each; the nine stencil slots are then checked one by one.

Both theorems depend on the three standard axioms only (pinned at the end).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.PDE

open NumLean.KernelLang NumLean

section

variable {R Rs : Type} [ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- A load from the view of a tensor is `getZ`. -/
theorem read_view {n : Nat} (u : R^[n]) (i : Int) : (AnyBuf.ofTensor u).view.read i = getZ u i := by
  unfold BufView.read getZ
  by_cases h : 0 ≤ i ∧ i.toNat < n
  · have h' : 0 ≤ i ∧ i.toNat < (AnyBuf.ofTensor u).view.size := h
    simp only [h', h, and_self, ↓reduceIte, ↓reduceDIte]
    exact AnyBuf.Lemmas.view_ofTensor_get u ⟨i.toNat, h.2⟩
  · have h' : ¬(0 ≤ i ∧ i.toNat < (AnyBuf.ofTensor u).view.size) := h
    simp only [h', h, ↓reduceIte, ↓reduceDIte]; rfl

/-- **The Laplace kernel computes its reference, in every model**: also bit for bit on the floats and on the
device, since `ElemKernel.run` is the semantics in every `KernelOps` instance. -/
theorem laplaceT_eq_laplaceRef [KernelOps R] {n : Nat} (w : Nat) (ih2 : R) (u : R^[n]) :
    laplaceT w ih2 u = laplaceRef w ih2 u := by
  apply Tensor.Lemmas.ext
  intro g
  refine (ElemKernel.Lemmas.getElem_run laplace _ _ (Fin n) g).trans ?_
  show laplace.evalAt _ _ g.val _ = _
  refine Eq.trans ?_ (Tensor.Lemmas.getElem_ofFn _ g).symm
  simp only [laplace, ElemKernel.evalAt, Body.eval, Expr.loadN, Expr.eval, Env.get, Bufs.get, RBin.eval,
    IBin.eval, Cmp.evalInt, Ins.views, read_view]
  have hmod : ((g.val : Nat) : Int).tmod (w : Int) = ((g.val % w : Nat) : Int) := by
    rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]; exact (Int.natCast_emod _ _).symm
  have c1 : ((0 : Int) < ((g.val % w : Nat) : Int)) ↔ 0 < g.val % w := by omega
  have c2 : (((g.val % w : Nat) : Int) < (w : Int) - 1) ↔ g.val % w + 1 < w := by omega
  simp only [hmod, Bool.cond_decide, c1, c2]
  rfl

end

/-! ### The assembly: the gather kernel computes the scatter loop, over `ℝ` -/

/-- A function on arrays that adds `c p` to every entry `p` (and keeps the size). -/
def IsScatter (F : Array ℝ → Array ℝ) (c : Nat → ℝ) : Prop :=
  ∀ A : Array ℝ, (F A).size = A.size ∧ ∀ p, p < A.size → (F A).getD p 0 = A.getD p 0 + c p

theorem IsScatter.modify (q : Nat) (v : ℝ) :
    IsScatter (fun A => A.modify q (· + v)) (fun p => if q = p then v else 0) := by
  intro A
  refine ⟨Array.size_modify, fun p hp => ?_⟩
  by_cases h : q = p <;> simp [Array.getD, hp, Array.getElem_modify, h]

theorem IsScatter.range (n : Nat) (F : Nat → Array ℝ → Array ℝ) (c : Nat → Nat → ℝ)
    (h : ∀ x, IsScatter (F x) (c x)) :
    IsScatter (fun A => (List.range n).foldl (fun s x => F x s) A) (fun p => ∑ x ∈ Finset.range n, c x p) := by
  induction n with
  | zero => intro A; simp
  | succ n ih =>
    intro A
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    obtain ⟨s1, g1⟩ := ih A
    obtain ⟨s2, g2⟩ := h n ((List.range n).foldl (fun s x => F x s) A)
    refine ⟨s2.trans s1, fun p hp => ?_⟩
    rw [g2 p (s1 ▸ hp), g1 p hp, add_assoc]

/-- A `for` loop over a range in `Id` is a fold. -/
theorem forIn_range_id {β : Type} (n : Nat) (init : β) (f : Nat → β → β) :
    (forIn (m := Id) [0:n] init fun x s => pure (ForInStep.yield (f x s)))
      = pure ((List.range n).foldl (fun s x => f x s) init) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range_eq_range']
  exact List.forIn_pure_yield_eq_foldl (m := Id) f init

/-- The scatter loop, entry by entry: the sum of the contributions that land on `p`. -/
theorem assembleArr_getD {m : Nat} (nx ny : Nat) (kappa : ℝ^[m]) (p : Nat) (hp : p < 9 * nx * ny) :
    (assembleArr nx ny kappa).getD p 0 =
      ∑ ey ∈ Finset.range (ny - 1), ∑ ex ∈ Finset.range (nx - 1), ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
        if 9 * ((ey + (loc i).2) * nx + (ex + (loc i).1))
            + (((loc j).2 + 1 - (loc i).2) * 3 + ((loc j).1 + 1 - (loc i).1)) = p
        then getZ kappa ((ey * (nx - 1) + ex : Nat) : Int) * (kref i j / 6.0) else 0 := by
  have H := IsScatter.range (ny - 1) _ _ fun ey => IsScatter.range (nx - 1) _ _ fun ex =>
    IsScatter.range 4 _ _ fun i => IsScatter.range 4 _ _ fun j =>
      IsScatter.modify (9 * ((ey + (loc i).2) * nx + (ex + (loc i).1))
          + (((loc j).2 + 1 - (loc i).2) * 3 + ((loc j).1 + 1 - (loc i).1)))
        (getZ kappa ((ey * (nx - 1) + ex : Nat) : Int) * (kref i j / 6.0))
  have h := (H (Array.replicate (9 * nx * ny) 0)).2 p (by simpa using hp)
  rw [show (Array.replicate (9 * nx * ny) (0 : ℝ)).getD p 0 = 0 by simp [Array.getD], zero_add] at h
  simp only [assembleArr, Id.run, forIn_range_id, pure_bind]
  exact h

theorem sumLeaf (N a T : Nat) (P : Prop) [Decidable P] (g : Nat → ℝ) :
    ∑ e ∈ Finset.range N, (if e + a = T ∧ P then g e else 0) = if a ≤ T ∧ T - a < N ∧ P then g (T - a) else 0 := by
  by_cases h : a ≤ T ∧ T - a < N ∧ P
  · obtain ⟨h1, h2, h3⟩ := h
    rw [ite_eq_left ⟨h1, h2, h3⟩, Finset.sum_eq_single (T - a)]
    · rw [ite_eq_left ⟨by omega, h3⟩]
    · intro e _ hne
      rw [ite_eq_right]
      rintro ⟨h', _⟩
      omega
    · intro hn
      exact absurd (Finset.mem_range.mpr h2) hn
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro e he
    rw [ite_eq_right]
    rintro ⟨h1, h3⟩
    have := Finset.mem_range.mp he
    exact h ⟨by omega, by omega, h3⟩

theorem idx_iff (nx ey ay ex ax t iy ix s : Nat) (hex : ex + ax < nx) (hix : ix < nx) (ht : t < 9) (hs : s < 9) :
    9 * ((ey + ay) * nx + (ex + ax)) + t = 9 * (iy * nx + ix) + s ↔ ey + ay = iy ∧ ex + ax = ix ∧ t = s := by
  constructor
  · intro h
    have h1 : (ex + ax) + (ey + ay) * nx = ix + iy * nx ∧ t = s := by
      generalize (ey + ay) * nx = u at h ⊢
      generalize iy * nx = w at h ⊢
      omega
    have hnx : 0 < nx := by omega
    have hd := congrArg (· / nx) h1.1
    have hm := congrArg (· % nx) h1.1
    simp only [Nat.add_mul_div_right _ _ hnx, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hex, Nat.div_eq_of_lt hix,
      Nat.mod_eq_of_lt hex, Nat.mod_eq_of_lt hix, Nat.zero_add] at hd hm
    exact ⟨hd, hm, h1.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem loc_le (i : Nat) : (loc i).1 ≤ 1 ∧ (loc i).2 ≤ 1 := by
  unfold loc
  split <;> simp

theorem sum4_comm (A B C D : Finset Nat) (F : Nat → Nat → Nat → Nat → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, F a b c d = ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, F a b c d := by
  calc ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, F a b c d
      = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, ∑ d ∈ D, F a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ D, F a b c d := Finset.sum_comm
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, F a b c d :=
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, F a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

section Cells

variable {m : Nat} (nx ny : Nat) (kappa : ℝ^[m]) (ix iy : Nat)

/-- What the element in which the node `(ix, iy)` has the local index `(ax, ay)` contributes, for the entry `v` of
its matrix: `κ v` if that element exists. -/
noncomputable def cell (ax ay : Nat) (v : ℝ) : ℝ :=
  if ax ≤ ix ∧ ix - ax < nx - 1 ∧ ay ≤ iy ∧ iy - ay < ny - 1 then
    getZ kappa (((iy - ay) * (nx - 1) + (ix - ax) : Nat) : Int) * v
  else 0

/-- The scatter loop over the elements, for one pair of local nodes: only one element can hit the entry. -/
theorem dsum (ax ay t s : Nat) (v : ℝ) (hax : ax ≤ 1) (hix : ix < nx) (ht : t < 9) (hs : s < 9) :
    (∑ ey ∈ Finset.range (ny - 1), ∑ ex ∈ Finset.range (nx - 1),
      if 9 * ((ey + ay) * nx + (ex + ax)) + t = 9 * (iy * nx + ix) + s
      then getZ kappa ((ey * (nx - 1) + ex : Nat) : Int) * v else 0)
      = if t = s then cell nx ny kappa ix iy ax ay v else 0 := by
  have e1 (ey : Nat) : (∑ ex ∈ Finset.range (nx - 1),
      if 9 * ((ey + ay) * nx + (ex + ax)) + t = 9 * (iy * nx + ix) + s
      then getZ kappa ((ey * (nx - 1) + ex : Nat) : Int) * v else 0)
      = if ey + ay = iy ∧ (ax ≤ ix ∧ ix - ax < nx - 1 ∧ t = s)
        then getZ kappa ((ey * (nx - 1) + (ix - ax) : Nat) : Int) * v else 0 := by
    refine (Finset.sum_congr rfl fun ex hex => if_congr (Iff.trans
      (idx_iff nx ey ay ex ax t iy ix s (by have := Finset.mem_range.mp hex; omega) hix ht hs)
      (show _ ↔ ex + ax = ix ∧ (ey + ay = iy ∧ t = s) by tauto)) rfl rfl).trans ?_
    refine (sumLeaf (nx - 1) ax ix (ey + ay = iy ∧ t = s)
      (fun ex => getZ kappa ((ey * (nx - 1) + ex : Nat) : Int) * v)).trans ?_
    exact if_congr (by tauto) rfl rfl
  rw [Finset.sum_congr rfl fun ey _ => e1 ey,
    sumLeaf (ny - 1) ay iy (ax ≤ ix ∧ ix - ax < nx - 1 ∧ t = s)
      (fun ey => getZ kappa ((ey * (nx - 1) + (ix - ax) : Nat) : Int) * v)]
  unfold cell
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem forLoop_two {α : Type} (step : Int → α → α) (a : α) : forLoop 0 2 step a = step 1 (step 0 a) := by
  simp [forLoop, forLoop.go]

theorem ite_fst {α β : Type} (c : Prop) [Decidable c] (x y : α × β) :
    (if c then x else y).1 = if c then x.1 else y.1 := by
  split <;> rfl

theorem ite_snd {α β : Type} (c : Prop) [Decidable c] (x y : α × β) :
    (if c then x else y).2 = if c then x.2 else y.2 := by
  split <;> rfl

theorem ite_acc (c : Prop) [Decidable c] (a t : ℝ) : (if c then a + t else a) = a + if c then t else 0 := by
  split <;> simp

/-- One conditional addition of the kernel, with its integer conditions and its load at a multi-index, is a
`cell`. -/
theorem cellInt (a b : Int) (ax ay : Nat) (ha : a = 1 - ax) (hb : b = 1 - ay) (Q : Prop) [Decidable Q] (v : ℝ) :
    (if Q then
        (if (0 ≤ (iy : Int) - 1 + b ∧ (iy : Int) - 1 + b < ((ny - 1 : Nat) : Int)) ∧
            (0 ≤ (ix : Int) - 1 + a ∧ (ix : Int) - 1 + a < ((nx - 1 : Nat) : Int))
          then getZ kappa (((iy : Int) - 1 + b) * ((nx - 1 : Nat) : Int) + ((ix : Int) - 1 + a)) else litNatVal 0) * v
      else 0)
      = if Q then cell nx ny kappa ix iy ax ay v else 0 := by
  subst ha hb
  unfold cell
  by_cases hQ : Q
  · simp only [hQ, ite_true]
    by_cases hc : ax ≤ ix ∧ ix - ax < nx - 1 ∧ ay ≤ iy ∧ iy - ay < ny - 1
    · have hI : (0 ≤ (iy : Int) - 1 + (1 - ay) ∧ (iy : Int) - 1 + (1 - ay) < ((ny - 1 : Nat) : Int)) ∧
          (0 ≤ (ix : Int) - 1 + (1 - ax) ∧ (ix : Int) - 1 + (1 - ax) < ((nx - 1 : Nat) : Int)) := by omega
      rw [ite_eq_left hI, ite_eq_left hc]
      congr 2
      push_cast [Nat.cast_sub hc.1, Nat.cast_sub hc.2.2.1]
      ring
    · have hI : ¬((0 ≤ (iy : Int) - 1 + (1 - ay) ∧ (iy : Int) - 1 + (1 - ay) < ((ny - 1 : Nat) : Int)) ∧
          (0 ≤ (ix : Int) - 1 + (1 - ax) ∧ (ix : Int) - 1 + (1 - ax) < ((nx - 1 : Nat) : Int))) := by
        intro h; apply hc; omega
      rw [ite_eq_right hI, ite_eq_right hc]
      simp [litNatVal]
  · simp [hQ]

/-- The four indices of a work item of a launch with four axes, from its row-major position. -/
theorem axisIndex_4_0 (od : List Nat) (gid : Nat) : ((axisIndex od gid 4 0 : Nat) : Int)
    = (gid : Int).tdiv (((od.getD 1 1 : Nat) : Int) * ((od.getD 2 1 : Nat) : Int) * ((od.getD 3 1 : Nat) : Int)) := by
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
  simp [axisIndex, axisStride, List.range']
theorem axisIndex_4_1 (od : List Nat) (gid : Nat) : ((axisIndex od gid 4 1 : Nat) : Int)
    = ((gid : Int).tdiv (((od.getD 2 1 : Nat) : Int) * ((od.getD 3 1 : Nat) : Int))).tmod ((od.getD 1 1 : Nat) : Int) := by
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), Int.tmod_eq_emod_of_nonneg (by positivity)]
  simp [axisIndex, axisStride, List.range']
theorem axisIndex_4_2 (od : List Nat) (gid : Nat) : ((axisIndex od gid 4 2 : Nat) : Int)
    = ((gid : Int).tdiv ((od.getD 3 1 : Nat) : Int)).tmod ((od.getD 2 1 : Nat) : Int) := by
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), Int.tmod_eq_emod_of_nonneg (by positivity)]
  simp [axisIndex, axisStride]
theorem axisIndex_4_3 (od : List Nat) (gid : Nat) : ((axisIndex od gid 4 3 : Nat) : Int)
    = (gid : Int).tmod ((od.getD 3 1 : Nat) : Int) := by
  rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
  simp [axisIndex, axisStride]

/-- A load from the view of a tensor over any index type is `getZ` of its flat form. -/
theorem read_view_flat {I : Type} {nI : Nat} {q : NumLean.Tensor.Rank} {sh : NumLean.Tensor.Shape q}
    [IndexType I nI] [TensorIndexType I nI q sh] (u : Tensor ℝ I) (i : Int) :
    (AnyBuf.ofTensor u).view.read i = getZ (flatT u) i :=
  read_view (flatT u) i

/-- The kernel at the stencil slot `s` of the node `(ix, iy)`. -/
theorem assembleQ1_evalAt (kappa : ℝ^[ny - 1, nx - 1]) (s : Nat) (hix : ix < nx) (hs : s < 9) :
    assembleQ1.evalAt (R := ℝ) () ((AnyBuf.ofTensor kappa).view, ()) (9 * (iy * nx + ix) + s) [ny, nx, 3, 3]
      = ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
          if ((loc j).2 + 1 - (loc i).2) * 3 + ((loc j).1 + 1 - (loc i).1) = s
          then cell nx ny (flatT kappa) ix iy (loc i).1 (loc i).2 (kref i j / 6.0) else 0 := by
  have hd : (AnyBuf.ofTensor kappa).view.dims = [ny - 1, nx - 1] := rfl
  simp only [assembleQ1, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get, RBin.eval,
    IBin.eval, Int.sub_zero, (by decide : Int.toNat 2 = 2), forLoop_two, Bool.cond_eq_ite, ite_fst,
    ite_snd, ite_self, Expr.loadN, Expr.inAxes, Expr.flatIndex, axisIndex_4_0, axisIndex_4_1, axisIndex_4_2, axisIndex_4_3,
    Expr.zeroOf, hd, List.getD_cons_zero, List.getD_cons_succ, read_view_flat, Nat.cast_ofNat]
  -- the multi-index of the work item
  have hnx : 0 < nx := by omega
  have hA : ((9 * (iy * nx + ix) + s : Nat) : Int).tdiv ((nx : Int) * 3 * 3) = (iy : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
    have h : (9 * (iy * nx + ix) + s) / (nx * 3 * 3) = iy := by
      have e : 9 * (iy * nx + ix) + s = (9 * ix + s) + iy * (nx * 3 * 3) := by ring
      rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    exact_mod_cast congrArg (Nat.cast : Nat → Int) h
  have hB : (((9 * (iy * nx + ix) + s : Nat) : Int).tdiv (3 * 3)).tmod (nx : Int) = (ix : Int) := by
    have h9 : ((9 * (iy * nx + ix) + s : Nat) : Int).tdiv (3 * 3) = ((iy * nx + ix : Nat) : Int) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
      generalize iy * nx + ix = node
      omega
    rw [h9, ← Int.ofNat_tmod, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hix]
  have hC : (((9 * (iy * nx + ix) + s : Nat) : Int).tdiv 3).tmod 3 = ((s / 3 : Nat) : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), Int.tmod_eq_emod_of_nonneg (by positivity)]
    generalize iy * nx + ix = node
    omega
  have hD : ((9 * (iy * nx + ix) + s : Nat) : Int).tmod 3 = ((s % 3 : Nat) : Int) := by
    rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
    generalize iy * nx + ix = node
    omega
  simp only [hA, hB, hC, hD]
  -- the comparisons are unfolded only once their operands are evaluated
  simp only [Cmp.evalInt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ite_acc]
  rw [cellInt nx ny (flatT kappa) ix iy 0 0 1 1 (by norm_num) (by norm_num),
    cellInt nx ny (flatT kappa) ix iy 0 1 1 0 (by norm_num) (by norm_num),
    cellInt nx ny (flatT kappa) ix iy 1 0 0 1 (by norm_num) (by norm_num),
    cellInt nx ny (flatT kappa) ix iy 1 1 0 0 (by norm_num) (by norm_num)]
  interval_cases s <;>
    simp [Finset.sum_range_succ, loc, kref, litNatVal, litSciVal, RUn.eval] <;> norm_num <;> ring

end Cells

/-- **The gather kernel computes the scatter assembly.** Over `ℝ`, the tensor that one launch of `assembleQ1`
returns is the tensor of the textbook loop `assembleRef`, which visits every element and scatters its 4x4 matrix:
for every mesh size and every coefficient field. (Over the floats the two differ by rounding: the additions come
in another order.) -/
theorem assembleT_eq_assembleRef (nx ny : Nat) (kappa : ℝ^[ny - 1, nx - 1]) :
    assembleT nx ny kappa = assembleRef nx ny kappa := by
  apply Tensor.Lemmas.ext
  intro j
  refine (ElemKernel.Lemmas.getElem_run assembleQ1 _ _ _ j).trans ?_
  refine Eq.trans ?_ (Tensor.Lemmas.getElem_ofFn _ j).symm
  have hp : (IndexType.toFin j).val < 9 * nx * ny := Nat.lt_of_lt_of_eq (IndexType.toFin j).isLt (by ring)
  rw [assembleArr_getD nx ny (flatT kappa) _ hp]
  obtain ⟨ix, iy, s, hix, hs, hq⟩ :
      ∃ ix iy s, ix < nx ∧ s < 9 ∧ (IndexType.toFin j).val = 9 * (iy * nx + ix) + s := by
    have hnx : 0 < nx := by
      rcases Nat.eq_zero_or_pos nx with h | h
      · simp [h] at hp
      · exact h
    refine ⟨((IndexType.toFin j).val / 9) % nx, ((IndexType.toFin j).val / 9) / nx, (IndexType.toFin j).val % 9,
      Nat.mod_lt _ hnx, Nat.mod_lt _ (by norm_num), ?_⟩
    have := Nat.div_add_mod ((IndexType.toFin j).val / 9) nx
    rw [Nat.mul_comm] at this
    rw [this]
    omega
  rw [hq, sum4_comm]
  refine (assembleQ1_evalAt nx ny ix iy kappa s hix hs).trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hi := loc_le i
  have hk := loc_le k
  exact (dsum nx ny (flatT kappa) ix iy (loc i).1 (loc i).2 _ s (kref i k / 6.0) hi.1 hix (by omega) hs).symm

/--
info: 'NumLean.Tests.KernelLang.PDE.assembleT_eq_assembleRef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms assembleT_eq_assembleRef

/--
info: 'NumLean.Tests.KernelLang.PDE.laplaceT_eq_laplaceRef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms laplaceT_eq_laplaceRef

end NumLean.Tests.KernelLang.PDE
