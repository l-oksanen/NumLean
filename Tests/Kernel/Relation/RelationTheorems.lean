/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Run.PDETheorems
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util
public meta import Tests.Kernel.Run.PDE
public meta import Tests.Kernel.Relation.Relations
public import Tests.Kernel.Relation.Relations

/-!
# The adjoint identity of a kernel pair, from the transposition law

`shiftMul`: `y[i] = a[i] * u[i + (dy, dx)]` on a grid, zero where the neighbour is outside; the grids of `y` and
of `u` may have different extents. `shiftMulAdj`: `ū[j] = a[i] * w[i]` with `i = j - (dy, dx)`, a gather over the
backward enumeration. Every linear stencil with variable coefficients is a sum of such terms.

* `shiftMulT_getElem`, `shiftMulAdjT_getElem`: what the two kernels compute, entry by entry, **in every model**
  (so bit for bit on the floats and on the device): the specification side of the relation, `shiftPt`.
* `shiftMul_adjoint`: over `ℝ`, `∑ i, w[i] * (shiftMul a u)[i] = ∑ j, u[j] * (shiftMulAdj a w)[j]`, for all
  extents and offsets. The proof is the transposition law of the grid shift (`Rel.Lemmas.shift2_transposed`) through
  `Rel.Lemmas.Transposed.sum_eq`; it does not look at indices again.

`runPair` checks the pair on host tensors against the specification side and the adjoint identity within rounding
(the same on device tensors is in NumLeanOpenCL's tests).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Relations

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang.PDE

/-- `y[i] = a[i] * u[i + (dy, dx)]`: a launch over the grid of `a`; the grid of `u` has its own extents. -/
def shiftMul : ElemKernel .real := kernel% (dy dx : int) [a, u] =>
  return a[gid] * u[shiftIdx(gid, oextent(1), extent(u, 0), extent(u, 1), dy, dx)]

/-- The adjoint of `u ↦ shiftMul a u`: a launch over the grid of `u`, a gather over the backward enumeration. -/
def shiftMulAdj : ElemKernel .real := kernel% (dy dx : int) [a, w] =>
  let i := shiftIdx(gid, oextent(1), extent(a, 0), extent(a, 1), -dy, -dx)
  return a[i] * w[i]

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

def shiftMulT [KernelOps R] {ny nx my mx : Nat} (dy dx : Int) (a : R^[ny, nx]) (u : R^[my, mx]) : R^[ny, nx] :=
  shiftMul.run (dy, (dx, ())) (↑a, ↑u, ()) _

def shiftMulAdjT [KernelOps R] {ny nx : Nat} (my mx : Nat) (dy dx : Int) (a w : R^[ny, nx]) : R^[my, mx] :=
  shiftMulAdj.run (dy, (dx, ())) (↑a, ↑w, ()) _

/-- The entry at an optional index: zero for nothing. -/
def optGet {I : Type} {nI : Nat} [IndexType I nI] (u : Tensor R I) : Option I → R
  | some j => u[j]
  | none => 0

/-- A load from the view of a tensor over any index type is `getZ` of its flat form, in every model. -/
theorem read_view_flat' {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (u : Tensor R I) (i : Int) : (AnyBuf.ofTensor u).view.read i = getZ (flatT u) i :=
  read_view (flatT u) i

/-- The flat form of a tensor over a grid at the row-major position of a point. -/
theorem getZ_flat_pos {my mx : Nat} (u : R^[my, mx]) (j : Fin my × Fin mx) :
    getZ (flatT u) ((j.1.val * mx + j.2.val : Nat) : Int) = u[j] := by
  have hlt : j.1.val * mx + j.2.val < my * mx := by
    have := (IndexType.toFin j).isLt
    have e : (IndexType.toFin j).val = j.2.val + mx * j.1.val := rfl
    rw [e] at this
    rw [Nat.mul_comm j.1.val mx, Nat.add_comm]
    exact this
  have hlt' : ((j.1.val * mx + j.2.val : Nat) : Int).toNat < my * mx := by rw [Int.toNat_natCast]; exact hlt
  unfold getZ
  rw [dite_eq_left ⟨Int.natCast_nonneg _, hlt'⟩]
  have e : (⟨((j.1.val * mx + j.2.val : Nat) : Int).toNat, hlt'⟩ : Fin (my * mx)) = IndexType.toFin j := by
    apply Fin.ext
    show ((j.1.val * mx + j.2.val : Nat) : Int).toNat = j.2.val + mx * j.1.val
    rw [Int.toNat_natCast, Nat.mul_comm, Nat.add_comm]
  rw [e]
  rfl

/-- A load at the encoding of an optional point: the entry, or zero for nothing. -/
theorem getZ_enc2 {my mx : Nat} (u : R^[my, mx]) (o : Option (Fin my × Fin mx)) :
    getZ (flatT u) (enc2 o) = optGet u o := by
  cases o with
  | some j => exact getZ_flat_pos u j
  | none =>
    show getZ (flatT u) (-1) = 0
    unfold getZ
    rw [dite_eq_right (fun h => absurd h.1 (by decide))]

/-- The work item of a point of a grid. -/
theorem toFin_grid {ny nx : Nat} (i : Fin ny × Fin nx) :
    (((IndexType.toFin i : Fin (ny * nx)).val : Nat) : Int) = ((i.1.val * nx + i.2.val : Nat) : Int) := by
  have e : (IndexType.toFin i).val = i.2.val + nx * i.1.val := rfl
  rw [e, Nat.mul_comm, Nat.add_comm]

theorem shiftMulT_getElem [KernelOps R] {ny nx my mx : Nat} (dy dx : Int) (a : R^[ny, nx]) (u : R^[my, mx])
    (i : Fin ny × Fin nx) :
    (shiftMulT dy dx a u)[i] = a[i] * optGet u (shiftPt my mx dy dx i.1.val i.2.val) := by
  refine (ElemKernel.Lemmas.getElem_run shiftMul _ _ _ i).trans ?_
  have hu : (AnyBuf.ofTensor u).view.dims = [my, mx] := rfl
  have ho : (h(ny, nx) : Shape _).toList = [ny, nx] := rfl
  simp only [shiftMul, ElemKernel.evalAt, Body.eval, KFun.correct, Expr.eval, Env.get, Env.set, Bufs.get,
    Vars.vals, RBin.eval, Ins.views, Expr.loadN, hu, ho, List.getD_cons_zero, List.getD_cons_succ,
    read_view_flat', toFin_grid, getZ_flat_pos]
  show a[i] * getZ (flatT u) (Rel.shiftFlat ((i.1.val * nx + i.2.val : Nat) : Int) nx my mx dy dx) = _
  rw [shiftFlat_eq_enc2 _ _ _ _ _ _ _ i.2.isLt, getZ_enc2]

/-- What the adjoint kernel computes, in every model: the entries of `a` and of `w` at the node that reads `j`,
or zeros when no node does. -/
theorem shiftMulAdjT_getElem [KernelOps R] {ny nx : Nat} (my mx : Nat) (dy dx : Int) (a w : R^[ny, nx])
    (j : Fin my × Fin mx) :
    (shiftMulAdjT my mx dy dx a w)[j]
      = optGet a (shiftPt ny nx (-dy) (-dx) j.1.val j.2.val) * optGet w (shiftPt ny nx (-dy) (-dx) j.1.val j.2.val) := by
  refine (ElemKernel.Lemmas.getElem_run shiftMulAdj _ _ _ j).trans ?_
  have ha : (AnyBuf.ofTensor a).view.dims = [ny, nx] := rfl
  have ho : (h(my, mx) : Shape _).toList = [my, mx] := rfl
  simp only [shiftMulAdj, ElemKernel.evalAt, Body.eval, KFun.correct, Expr.eval, Env.get, Env.set, Bufs.get,
    Vars.vals, RBin.eval, Ins.views, Expr.loadN, ha, ho, List.getD_cons_zero, List.getD_cons_succ,
    read_view_flat', toFin_grid]
  show getZ (flatT a) (Rel.shiftFlat ((j.1.val * mx + j.2.val : Nat) : Int) mx ny nx (-dy) (-dx))
    * getZ (flatT w) (Rel.shiftFlat ((j.1.val * mx + j.2.val : Nat) : Int) mx ny nx (-dy) (-dx)) = _
  rw [shiftFlat_eq_enc2 _ _ _ _ _ _ _ j.2.isLt, getZ_enc2, getZ_enc2]

end

/-- **The adjoint identity of the kernel pair**, over `ℝ`: `⟨shiftMul a u, w⟩ = ⟨u, shiftMulAdj a w⟩`, for all
extents of the two grids and every offset. It is the transposition law of the grid shift. -/
theorem shiftMul_adjoint {ny nx my mx : Nat} (dy dx : Int) (a w : ℝ^[ny, nx]) (u : ℝ^[my, mx]) :
    ∑ i : Fin ny × Fin nx, w[i] * (shiftMulT dy dx a u)[i]
      = ∑ j : Fin my × Fin mx, u[j] * (shiftMulAdjT my mx dy dx a w)[j] := by
  let r := Rel.shift2 ny nx my mx 1 fun _ => (dy, dx)
  let φ := fun (i : Fin ny × Fin nx) (_ : Nat) (j : Fin my × Fin mx) => w[i] * (a[i] * u[j])
  have key := Rel.Lemmas.Transposed.sum_eq (Rel.Lemmas.shift2_transposed ny nx my mx 1 fun _ => (dy, dx)) φ
  have e1 : ∀ i, ∑ k ∈ Finset.range (r.fcount i), r.fterm φ i k = r.fterm φ i 0 := fun i => Finset.sum_range_one _
  have e2 : ∀ j, ∑ k ∈ Finset.range (r.bcount j), r.bterm φ j k = r.bterm φ j 0 := fun j => Finset.sum_range_one _
  have key' : ∑ i, r.fterm φ i 0 = ∑ j, r.bterm φ j 0 :=
    (Finset.sum_congr rfl fun i _ => (e1 i).symm).trans (key.trans (Finset.sum_congr rfl fun j _ => e2 j))
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (key'.trans (Finset.sum_congr rfl fun j _ => ?_))
  · rw [shiftMulT_getElem]
    have hf : r.fwd i 0 = shiftPt my mx dy dx i.1.val i.2.val := shift2_fwd _ _ _ _ _ _ i 0
    unfold Rel.fterm
    rw [hf]
    cases shiftPt my mx dy dx i.1.val i.2.val <;> simp [optGet, φ]
  · rw [shiftMulAdjT_getElem]
    have hb : r.bwd j 0 = (shiftPt ny nx (-dy) (-dx) j.1.val j.2.val).map fun i => (i, 0) := shift2_bwd _ _ _ _ _ _ j 0
    unfold Rel.bterm
    rw [hb]
    cases shiftPt ny nx (-dy) (-dx) j.1.val j.2.val with
    | none => simp [optGet]
    | some i => simp only [optGet, Option.map_some, φ]; ring

/--
info: 'NumLean.Tests.KernelLang.Relations.shiftMul_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms shiftMul_adjoint

/--
info: 'NumLean.Tests.KernelLang.Relations.shiftMulAdjT_getElem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms shiftMulAdjT_getElem

/--
info: 'NumLean.KernelLang.Rel.Lemmas.shiftN_transposed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Rel.Lemmas.shiftN_transposed

/--
info: 'NumLean.KernelLang.Table.Lemmas.transposed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Table.Lemmas.transposed

/-- The pair on host tensors (the interpreter) against the specification side (`shiftPt`), bit for bit, and
the adjoint identity within rounding: nodes `ny x nx`, sources `my x mx`, a few offsets. -/
def runPair : IO Unit := do
  let (ny, nx, my, mx) := (13, 9, 11, 14)
  let a : Float64^[ny, nx] := Tensor.ofFn fun ij => Util.g64 3 (ij.1.val * nx + ij.2.val)
  let w : Float64^[ny, nx] := Tensor.ofFn fun ij => Util.g64 11 (ij.1.val * nx + ij.2.val)
  let u : Float64^[my, mx] := Tensor.ofFn fun ij => Util.g64 29 (ij.1.val * mx + ij.2.val)
  for (dy, dx) in [((0 : Int), (0 : Int)), (1, -2), (-3, 4), (0, 5), (-12, 1), (2, 2)] do
    let yH : Float64^[ny, nx] := shiftMulT dy dx a u
    let y := yH.data.toArray
    let yS : Float64^[ny, nx] := Tensor.ofFn fun i => a[i] * optGet u (shiftPt my mx dy dx i.1.val i.2.val)
    check (mism64 y yS.data.toArray == 0) s!"shiftMul ({dy}, {dx}) differs from its specification"
    let bH : Float64^[my, mx] := shiftMulAdjT my mx dy dx a w
    let b := bH.data.toArray
    let bS : Float64^[my, mx] := Tensor.ofFn fun j =>
      optGet a (shiftPt ny nx (-dy) (-dx) j.1.val j.2.val) * optGet w (shiftPt ny nx (-dy) (-dx) j.1.val j.2.val)
    check (mism64 b bS.data.toArray == 0) s!"shiftMulAdj ({dy}, {dx}) differs from its specification"
    let d := (dotA y w.data.toArray - dotA u.data.toArray b).abs
    check (d ≤ 1e-13) s!"shiftMul ({dy}, {dx}): the adjoint identity fails by {d}"

#eval runPair

end NumLean.Tests.KernelLang.Relations
