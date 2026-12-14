/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-!
# Launches of generic code: the kernels of the prototype of the kernel launch

The launches that the prototype of `docs/design/kernel-launch.md` is measured on, each of code generic in the
scalar:

* `valueLaunch d`: a per-element kernel with static arguments (`pointValue d B`, the dimension `d`), integer and
  real parameters, ten buffers of which four are of integers, and a primitive with a precondition (`floorIn`): a
  smaller kernel of the shape of SciLeanAMR's `blockValue` (linear weights in the place of B-splines), launched by
  the field `KernelOps.launchNewPre` with the proof of the precondition;
* `updLaunch`: `Ops.update`, an update in place through layouts (the launch of the library, its `KernelOps` given);
* `bz`: the `Tensor.ofFnK` of Lanyon's `bzKernel`, five periodic reads of three fields, and `bzRun`, the same kernel
  by `ElemKernel.run`;
* `composed`: three launches in one declaration, two of which make the inputs of the third. It is not measured: the
  collection of launches must find all three.

`Lemmas.pointValue_callsPre` is the launch obligation of `pointValue`.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.LaunchProto

open NumLean NumLean.KernelLang NumLean.Tensor

/-! ### A per-element kernel with static arguments -/

/-- **The value at a sorted point of a grid of blocks**, linear weights, dimension `d`, cells below `B`: the point
`perm[base + gid]` in the block `blk[base + gid]`, its coordinate in the block from the origin of the grid, the two
scales, and the origin of the block, its cell by `floorIn[0, B]`, and `2 ^ d` reads of the tile of the block. -/
def pointValue (d B : Nat) : ElemKernel .real :=
  kernel% (base : int) (gw : int) (smask : int) (h0 : real) (stop : real)
      [x, perm : int, blk : int, gorg, bsd, bO, bres : int, toff : int, binv, tiles] =>
    let b := blk[base + gid]
    let res := bres[b]
    let t0 := toff[b]
    let iv := binv[b]
    let mut lin := 0
    let mut W : real[d, 2] := 0
    for% a in [0:d] do
      let xi := (x[perm[base + gid] * ↑(d) + ↑(a)] - gorg[↑(a)]) / h0 * stop * bsd[blk[base + gid]] -
        bO[blk[base + gid] * ↑(d) + ↑(a)]
      let c := floorIn[0, (B : Int)](xi)
      let f := xi - real(c)
      lin := lin * (res + 2 * gw + (smask / ↑(2 ^ a.val)) % 2) + (c + gw)
      W[↑(a), 0] := 1.0 - f
      W[↑(a), 1] := f
    let mut acc : real := 0
    for% q in [0:2 ^ d] do
      let mut w : real := 1
      let mut off := 0
      for% a in [0:d] do
        off := off * (res + 2 * gw + (smask / ↑(2 ^ a.val)) % 2) + ↑((q.val / 2 ^ a.val) % 2)
        w := w * W[↑(a), ↑((q.val / 2 ^ a.val) % 2)]
      acc := acc + w * tiles[t0 + lin + off]
    return acc * iv

/-- The bound of the cells of a block. -/
def cellBound : Nat := 64

/-- The kernel object of `pointValue d cellBound`. -/
def pointValue.built (d : Nat) : Kernel := (pointValue d cellBound).toKernel

/-- The kernel objects of the dimensions `0, …, 3`, built once. -/
def pointValue.table : Array Kernel := Cached.table 4 pointValue.built

/-- `pointValue.built` from the table. -/
def pointValue.built.cached (d : Nat) : Kernel := Cached.get pointValue.table pointValue.built d

/-- The compiled `pointValue.built` takes the kernel from the table. -/
@[csimp] theorem pointValue.Lemmas.built_eq_cached : @pointValue.built = @pointValue.built.cached :=
  Cached.Lemmas.eq_get 4 _

/-- The types of the parameters of `pointValue`. -/
abbrev PointParams : List Ty := [.int, .int, .int, .real, .real]

/-- The types of the buffers of `pointValue`. -/
abbrev PointBufs : List Ty := [.real, .int, .int, .real, .real, .real, .int, .int, .real, .real]

section

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The precondition of `floorIn lo hi` of one value. -/
abbrev FloorPre (lo hi : Int) (v : R) : Prop :=
  ROps.IsFinite v ∧ lo ≤ ROps.floorInt v ∧ ROps.floorInt v < hi

/-- The coordinate in its block that `pointValue` computes for the work item `g` on the axis `a`. -/
def xiOf (d : Nat) (x : BufView R .real) (perm blk : BufView R .int) (org bsd bO : BufView R .real)
    (h0 stop : R) (base : Int) (g : Nat) (a : Nat) : R :=
  (x.read (perm.read (base + (g : Int)) * (d : Int) + (a : Int)) - org.read (a : Int)) / h0 * stop *
      bsd.read (blk.read (base + (g : Int))) -
    bO.read (blk.read (base + (g : Int)) * (d : Int) + (a : Int))

/-- **The launch obligation of `pointValue`**: every coordinate of a point of the launch has its floor in `[0, B)`. -/
theorem Lemmas.pointValue_callsPre (d B : Nat) (params : Env R (pointValue d B).toKernel.sig.params)
    (bufs : Bufs R (pointValue d B).toKernel.sig.bufs) (gdims : List Nat)
    (h : ∀ g < axesSize gdims, ∀ a : Fin d,
      FloorPre 0 B (xiOf d bufs.1 bufs.2.1 bufs.2.2.1 bufs.2.2.2.1 bufs.2.2.2.2.1 bufs.2.2.2.2.2.1
        params.2.2.2.1 params.2.2.2.2.1 params.1 g a)) :
    (pointValue d B).toKernel.CallsPre params bufs gdims := by
  refine ElemKernel.Lemmas.callsPre_toKernel _ fun g hg => ?_
  refine ⟨Expr.Lemmas.callsPre_of_prePrims _ _ _ rfl, Expr.Lemmas.callsPre_of_prePrims _ _ _ rfl,
    Expr.Lemmas.callsPre_of_prePrims _ _ _ rfl, Expr.Lemmas.callsPre_of_prePrims _ _ _ rfl,
    Expr.Lemmas.callsPre_of_prePrims _ _ _ rfl, Expr.Lemmas.callsPre_of_prePrims _ _ _ rfl, ?_, ?_⟩
  · refine Stmt.Lemmas.callsPre_seqOf _ _ (fun s hs ρ => ?_) _
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hs
    exact ⟨Expr.Lemmas.callsPre_of_prePrims _ _ _ rfl, ⟨fun ⟨0, _⟩ => trivial, h g hg a⟩,
      Stmt.Lemmas.callsPre_of_prePrims _ _ rfl _⟩
  · refine ⟨Expr.Lemmas.callsPre_of_prePrims _ _ _ rfl, Stmt.Lemmas.callsPre_seqOf _ _ (fun s hs ρ => ?_) _,
      Expr.Lemmas.callsPre_of_prePrims _ _ _ rfl⟩
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hs
    refine ⟨Expr.Lemmas.callsPre_of_prePrims _ _ _ rfl, Expr.Lemmas.callsPre_of_prePrims _ _ _ rfl,
      Stmt.Lemmas.callsPre_seqOf _ _ (fun s hs ρ => ?_) _, Stmt.Lemmas.callsPre_of_prePrims _ _ rfl _⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hs
    exact Stmt.Lemmas.callsPre_of_prePrims _ _ rfl _

end

variable {R Rs : Type} [RealModelOps R Rs]

/-- **One launch of `pointValue d cellBound`** over `n` sorted positions, generic in the scalar, by the launch with a
precondition of `ops`, with the proof of the precondition. -/
def valueLaunch (d : Nat) (ops : KernelOps R) (params : Env R PointParams) (ins : Ins R PointBufs) (n : Nat)
    (hp : (pointValue d cellBound).toKernel.CallsPre params (Ins.views PointBufs ins) [n]) : R^[n] :=
  let K := Kernel.built (pointValue d cellBound).toKernel (pointValue.built d) rfl
  let y : Outs R [n * 1] := (ops.launchNewPre K params ins [n] [n * 1] false
    (ElemKernel.Lemmas.independent_toKernel (pointValue d cellBound) params (Ins.views PointBufs ins) [n] _)
    nofun hp).val
  y.1.reindex (J := Fin n) (by omega)

/-! ### An update in place through a layout -/

/-- **`y := a x + y` through two layouts**, the launch of the library with the `KernelOps` given. -/
def updLaunch (ops : KernelOps R) {q : Rank} {shape : Shape q} {n m : Nat} (a : R) (xs : R^[n])
    (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) (h : ymap.Injective) : R^[m] :=
  letI := ops
  Ops.update .axpy a xs xmap ys ymap h

/-! ### Launches that feed a launch -/

/-- `2 x`. -/
def doubleK : ElemKernel .real := kernel% [x] => return x[gid] * 2.0

/-- `x + 1`. -/
def shiftK : ElemKernel .real := kernel% [x] => return x[gid] + 1.0

/-- `x + y`. -/
def addK : ElemKernel .real := kernel% [x, y] => return x[gid] + y[gid]

/-- **`2 x + (x + 1)` by three launches**: one input of the last is bound by a `let`, the other is written in place. -/
def composed (ops : KernelOps R) {n : Nat} (x : R^[n]) : R^[n] :=
  letI := ops
  let y : R^[n] := doubleK.run () (AnyBuf.ofTensor x, ()) (Fin n)
  addK.run () (AnyBuf.ofTensor y, AnyBuf.ofTensor (shiftK.run () (AnyBuf.ofTensor x, ()) (Fin n) : R^[n]), ()) (Fin n)

/-! ### An `ofFnK` -/

/-- The periodic neighbour `i + 1`. -/
@[inline] def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

/-- `u[i + 1, j]`, the row after the last being `0`. -/
@[inline] def getNext0 {nx ny : Nat} (u : R^[nx, ny]) (ij : Fin nx × Fin ny) : R := u[next ij.1, ij.2]

/-- `u[i, j + 1]`, the column after the last being `0`: a selection between two loads. -/
@[inline] def getNext1 {nx ny : Nat} (u : R^[nx, ny]) (ij : Fin nx × Fin ny) : R :=
  if h : ij.2.val + 1 < ny then u[ij.1, (⟨ij.2.val + 1, h⟩ : Fin ny)]
  else u[ij.1, (⟨0, by have := ij.2.isLt; omega⟩ : Fin ny)]

/-- `Bz - (ax ∂₀ Ey - ay ∂₁ Ex)`, the typed call site of `Tensor.ofFnK`, its code precompiled at `Float64`. -/
@[nospecialize, jit_precompile Float64]
def bz {nx ny : Nat} (ax ay : R) (Ex Ey Bz : R^[nx, ny]) : R^[nx, ny] :=
  Tensor.ofFnK fun ij : Fin nx × Fin ny =>
    Bz[ij] - (ax * (getNext0 Ey ij - Ey[ij]) - ay * (getNext1 Ex ij - Ex[ij]))

/-- The same at `Float64`, the code compiled with the package. -/
@[noinline] def bzC {nx ny : Nat} (ax ay : Float) (Ex Ey Bz : Float^[nx, ny]) : Float^[nx, ny] :=
  Tensor.ofFnK fun ij : Fin nx × Fin ny =>
    Bz[ij] - (ax * (getNext0 Ey ij - Ey[ij]) - ay * (getNext1 Ex ij - Ex[ij]))

end NumLean.Benchmarks.Host.LaunchProto
