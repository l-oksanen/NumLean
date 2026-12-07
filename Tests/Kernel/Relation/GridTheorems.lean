/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Kernel.Relation.RelationTheorems
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util
public meta import Tests.Kernel.Run.PDE
public meta import Tests.Kernel.Relation.Relations
public meta import Tests.Kernel.Relation.RelationTheorems

/-!
# The grid shift in the notation of relations: `for (jy, jx) in grid[my, mx](…) do`

The pair of `RelationTheorems.lean` again, written with the loop over a point of a grid instead of `shiftIdx`:

* `gridMul`: `y[i] = a[i] * u[i + (dy, dx)]` where that neighbour exists, zero otherwise;
* `gridMulAdj`: `ū[j] = a[i] * w[i]` with `i = j - (dy, dx)` where that node exists: **the same loop with the
  offsets negated and the grids exchanged**.

`gridMulT_getElem` and `gridMulAdjT_getElem` say what they compute entry by entry, in every model, in terms of the
specification side `shiftPt`; `gridMul_adjoint` is the adjoint identity over `ℝ`, from
`Rel.Lemmas.shift2_transposed`. Unlike the `shiftIdx` form, a missing neighbour is skipped, not multiplied by zero.

`runGridPair` checks the pair on host tensors against the specification side and the adjoint identity within
rounding (the same on device tensors is in NumLeanOpenCL's tests).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Relations

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang.PDE

/-- `y[i] = a[i] * u[i + (dy, dx)]` where the neighbour is a point of the grid of `u`. -/
def gridMul : ElemKernel .real := kernel% (dy dx : int) [a, u[my, mx]] @[iy < _ny, ix < _nx] =>
  let mut acc : real := 0
  for (jy, jx) in grid[my, mx](iy + dy, ix + dx) do
    acc := a[gid] * u[jy * mx + jx]
  return acc

/-- The adjoint of `u ↦ gridMul a u`: a launch over the grid of `u`, the same loop backwards. -/
def gridMulAdj : ElemKernel .real := kernel% (dy dx : int) [a[ny, nx], w] @[jy < _my, jx < _mx] =>
  let mut acc : real := 0
  for (iy, ix) in grid[ny, nx](jy - dy, jx - dx) do
    acc := a[iy * nx + ix] * w[iy * nx + ix]
  return acc

/-- The row of a row-major position. -/
theorem pos_div (iy ix nx : Nat) (h : ix < nx) : ((iy * nx + ix : Nat) : Int) / ((nx : Nat) : Int) = iy := by
  have : (iy * nx + ix) / nx = iy := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]
  exact_mod_cast this

/-- The column of a row-major position. -/
theorem pos_tmod (iy ix nx : Nat) (h : ix < nx) : ((iy * nx + ix : Nat) : Int).tmod ((nx : Nat) : Int) = ix := by
  rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
  have : (iy * nx + ix) % nx = ix := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  exact_mod_cast this

/-- The shifted point, when it is in the grid. -/
theorem shiftPt_pos (my mx : Nat) (dy dx : Int) (iy ix : Nat)
    (h : 0 ≤ (iy : Int) + dy ∧ (iy : Int) + dy < my) (h' : 0 ≤ (ix : Int) + dx ∧ (ix : Int) + dx < mx) :
    shiftPt my mx dy dx iy ix
      = some (⟨((iy : Int) + dy).toNat, by omega⟩, ⟨((ix : Int) + dx).toNat, by omega⟩) := by
  unfold shiftPt shift1
  rw [dite_eq_left h, dite_eq_left h']
  rfl

/-- The shifted point is nothing outside the grid. -/
theorem shiftPt_neg (my mx : Nat) (dy dx : Int) (iy ix : Nat)
    (h : ¬((0 ≤ (iy : Int) + dy ∧ (iy : Int) + dy < my) ∧ 0 ≤ (ix : Int) + dx ∧ (ix : Int) + dx < mx)) :
    shiftPt my mx dy dx iy ix = none := by
  unfold shiftPt shift1
  by_cases h1 : 0 ≤ (iy : Int) + dy ∧ (iy : Int) + dy < my
  · rw [dite_eq_left h1, dite_eq_right (fun h2 => h ⟨h1, h2⟩)]; rfl
  · rw [dite_eq_right h1]; rfl

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

def gridMulT [KernelOps R] {ny nx my mx : Nat} (dy dx : Int) (a : R^[ny, nx]) (u : R^[my, mx]) : R^[ny, nx] :=
  gridMul.run (dy, (dx, ())) (↑a, ↑u, ()) _

def gridMulAdjT [KernelOps R] {ny nx : Nat} (my mx : Nat) (dy dx : Int) (a w : R^[ny, nx]) : R^[my, mx] :=
  gridMulAdj.run (dy, (dx, ())) (↑a, ↑w, ()) _

/-- **What `gridMul` computes, in every model**: the product at the shifted point, zero when there is none. -/
theorem gridMulT_getElem [KernelOps R] {ny nx my mx : Nat} (dy dx : Int) (a : R^[ny, nx]) (u : R^[my, mx])
    (i : Fin ny × Fin nx) :
    (gridMulT dy dx a u)[i]
      = match shiftPt my mx dy dx i.1.val i.2.val with
        | some j => a[i] * u[j]
        | none => 0 := by
  refine (ElemKernel.Lemmas.getElem_run gridMul _ _ _ i).trans ?_
  have hu : (AnyBuf.ofTensor u).view.dims = [my, mx] := rfl
  have ho : (h(ny, nx) : Shape _).toList = [ny, nx] := rfl
  simp only [gridMul, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get,
    RBin.eval, IBin.eval, Cmp.evalInt, Ins.views, Expr.loadN, Expr.Lemmas.axisIndex_two_zero,
    Expr.Lemmas.axisIndex_two_one, hu, ho, List.getD_cons_zero, List.getD_cons_succ,
    read_view_flat', toFin_grid]
  have e1 : ([ny, nx][1]?.getD 1) = nx := rfl
  simp only [e1, pos_div _ _ _ i.2.isLt, pos_tmod _ _ _ i.2.isLt]
  by_cases h : (0 ≤ (i.1.val : Int) + dy ∧ (i.1.val : Int) + dy < my) ∧ 0 ≤ (i.2.val : Int) + dx ∧ (i.2.val : Int) + dx < mx
  · rw [shiftPt_pos _ _ _ _ _ _ h.1 h.2]
    simp only [h.1.1, h.1.2, h.2.1, h.2.2, decide_true, Bool.and_self, Bool.cond_true]
    have eu : ((i.1.val : Int) + dy) * mx + ((i.2.val : Int) + dx)
        = ((((i.1.val : Int) + dy).toNat * mx + ((i.2.val : Int) + dx).toNat : Nat) : Int) := by
      push_cast
      rw [Int.toNat_of_nonneg h.1.1, Int.toNat_of_nonneg h.2.1]
    rw [getZ_flat_pos a i, eu]
    have hy : ((i.1.val : Int) + dy).toNat < my := by have := h.1; omega
    have hx : ((i.2.val : Int) + dx).toNat < mx := by have := h.2; omega
    exact congrArg (a[i] * ·) (getZ_flat_pos u (⟨((i.1.val : Int) + dy).toNat, hy⟩, ⟨((i.2.val : Int) + dx).toNat, hx⟩))
  · rw [shiftPt_neg _ _ _ _ _ _ h]
    have hc : (decide (0 ≤ (i.1.val : Int) + dy) && decide ((i.1.val : Int) + dy < my)
        && (decide (0 ≤ (i.2.val : Int) + dx) && decide ((i.2.val : Int) + dx < mx))) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact h hc
    simp only [hc, Bool.cond_false]
    rfl

/-- **What `gridMulAdj` computes, in every model**: the product at the node that reads `j`, zero when no node
does. -/
theorem gridMulAdjT_getElem [KernelOps R] {ny nx : Nat} (my mx : Nat) (dy dx : Int) (a w : R^[ny, nx])
    (j : Fin my × Fin mx) :
    (gridMulAdjT my mx dy dx a w)[j]
      = match shiftPt ny nx (-dy) (-dx) j.1.val j.2.val with
        | some i => a[i] * w[i]
        | none => 0 := by
  refine (ElemKernel.Lemmas.getElem_run gridMulAdj _ _ _ j).trans ?_
  have ha : (AnyBuf.ofTensor a).view.dims = [ny, nx] := rfl
  have ho : (h(my, mx) : Shape _).toList = [my, mx] := rfl
  simp only [gridMulAdj, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get,
    RBin.eval, IBin.eval, Cmp.evalInt, Ins.views, Expr.loadN, Expr.Lemmas.axisIndex_two_zero,
    Expr.Lemmas.axisIndex_two_one, ha, ho, List.getD_cons_zero, List.getD_cons_succ,
    read_view_flat', toFin_grid]
  have e1 : ([my, mx][1]?.getD 1) = mx := rfl
  simp only [e1, pos_div _ _ _ j.2.isLt, pos_tmod _ _ _ j.2.isLt, Int.sub_eq_add_neg]
  by_cases h : (0 ≤ (j.1.val : Int) + -dy ∧ (j.1.val : Int) + -dy < ny) ∧ 0 ≤ (j.2.val : Int) + -dx ∧ (j.2.val : Int) + -dx < nx
  · rw [shiftPt_pos _ _ _ _ _ _ h.1 h.2]
    simp only [h.1.1, h.1.2, h.2.1, h.2.2, decide_true, Bool.and_self, Bool.cond_true]
    have ei : ((j.1.val : Int) + -dy) * nx + ((j.2.val : Int) + -dx)
        = ((((j.1.val : Int) + -dy).toNat * nx + ((j.2.val : Int) + -dx).toNat : Nat) : Int) := by
      push_cast
      rw [Int.toNat_of_nonneg h.1.1, Int.toNat_of_nonneg h.2.1]
    have hy : ((j.1.val : Int) + -dy).toNat < ny := by have := h.1; omega
    have hx : ((j.2.val : Int) + -dx).toNat < nx := by have := h.2; omega
    rw [ei]
    exact congrArg₂ (· * ·)
      (getZ_flat_pos a (⟨((j.1.val : Int) + -dy).toNat, hy⟩, ⟨((j.2.val : Int) + -dx).toNat, hx⟩))
      (getZ_flat_pos w (⟨((j.1.val : Int) + -dy).toNat, hy⟩, ⟨((j.2.val : Int) + -dx).toNat, hx⟩))
  · rw [shiftPt_neg _ _ _ _ _ _ h]
    have hc : (decide (0 ≤ (j.1.val : Int) + -dy) && decide ((j.1.val : Int) + -dy < ny)
        && (decide (0 ≤ (j.2.val : Int) + -dx) && decide ((j.2.val : Int) + -dx < nx))) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact h hc
    simp only [hc, Bool.cond_false]
    rfl

end

/-- **The adjoint identity of the pair**, over `ℝ`: `⟨gridMul a u, w⟩ = ⟨u, gridMulAdj a w⟩`, for all extents of
the two grids and every offset: the transposition law of the grid shift. -/
theorem gridMul_adjoint {ny nx my mx : Nat} (dy dx : Int) (a w : ℝ^[ny, nx]) (u : ℝ^[my, mx]) :
    ∑ i : Fin ny × Fin nx, w[i] * (gridMulT dy dx a u)[i]
      = ∑ j : Fin my × Fin mx, u[j] * (gridMulAdjT my mx dy dx a w)[j] := by
  let r := Rel.shift2 ny nx my mx 1 fun _ => (dy, dx)
  let φ := fun (i : Fin ny × Fin nx) (_ : Nat) (j : Fin my × Fin mx) => w[i] * (a[i] * u[j])
  have key := Rel.Lemmas.Transposed.sum_eq (Rel.Lemmas.shift2_transposed ny nx my mx 1 fun _ => (dy, dx)) φ
  have e1 : ∀ i, ∑ k ∈ Finset.range (r.fcount i), r.fterm φ i k = r.fterm φ i 0 := fun i => Finset.sum_range_one _
  have e2 : ∀ j, ∑ k ∈ Finset.range (r.bcount j), r.bterm φ j k = r.bterm φ j 0 := fun j => Finset.sum_range_one _
  have key' : ∑ i, r.fterm φ i 0 = ∑ j, r.bterm φ j 0 :=
    (Finset.sum_congr rfl fun i _ => (e1 i).symm).trans (key.trans (Finset.sum_congr rfl fun j _ => e2 j))
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (key'.trans (Finset.sum_congr rfl fun j _ => ?_))
  · rw [gridMulT_getElem]
    have hf : r.fwd i 0 = shiftPt my mx dy dx i.1.val i.2.val := shift2_fwd _ _ _ _ _ _ i 0
    unfold Rel.fterm
    rw [hf]
    cases shiftPt my mx dy dx i.1.val i.2.val <;> simp [φ]
  · rw [gridMulAdjT_getElem]
    have hb : r.bwd j 0 = (shiftPt ny nx (-dy) (-dx) j.1.val j.2.val).map fun i => (i, 0) := shift2_bwd _ _ _ _ _ _ j 0
    unfold Rel.bterm
    rw [hb]
    cases shiftPt ny nx (-dy) (-dx) j.1.val j.2.val with
    | none => simp
    | some i => simp only [Option.map_some, φ]; ring

/--
info: 'NumLean.Tests.KernelLang.Relations.gridMul_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms gridMul_adjoint

/--
info: 'NumLean.Tests.KernelLang.Relations.gridMulT_getElem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms gridMulT_getElem

/--
info: 'NumLean.Tests.KernelLang.Relations.gridMulAdjT_getElem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms gridMulAdjT_getElem

/-- The pair on host tensors (the interpreter) against the specification side (`shiftPt`), bit for bit, and
the adjoint identity within rounding. -/
def runGridPair : IO Unit := do
  let (ny, nx, my, mx) := (13, 9, 11, 14)
  let a : Float64^[ny, nx] := Tensor.ofFn fun ij => Util.g64 3 (ij.1.val * nx + ij.2.val)
  let w : Float64^[ny, nx] := Tensor.ofFn fun ij => Util.g64 11 (ij.1.val * nx + ij.2.val)
  let u : Float64^[my, mx] := Tensor.ofFn fun ij => Util.g64 29 (ij.1.val * mx + ij.2.val)
  for (dy, dx) in [((0 : Int), (0 : Int)), (1, -2), (-3, 4), (0, 5), (-12, 1), (2, 2)] do
    let yH : Float64^[ny, nx] := gridMulT dy dx a u
    let y := yH.data.toArray
    let yS : Float64^[ny, nx] := Tensor.ofFn fun i =>
      match shiftPt my mx dy dx i.1.val i.2.val with
      | some j => a[i] * u[j]
      | none => 0
    check (mism64 y yS.data.toArray == 0) s!"gridMul ({dy}, {dx}) differs from its specification"
    let bH : Float64^[my, mx] := gridMulAdjT my mx dy dx a w
    let b := bH.data.toArray
    let bS : Float64^[my, mx] := Tensor.ofFn fun j =>
      match shiftPt ny nx (-dy) (-dx) j.1.val j.2.val with
      | some i => a[i] * w[i]
      | none => 0
    check (mism64 b bS.data.toArray == 0) s!"gridMulAdj ({dy}, {dx}) differs from its specification"
    let d := (dotA y w.data.toArray - dotA u.data.toArray b).abs
    check (d ≤ 1e-13) s!"gridMul ({dy}, {dx}): the adjoint identity fails by {d}"

#eval runGridPair

end NumLean.Tests.KernelLang.Relations
