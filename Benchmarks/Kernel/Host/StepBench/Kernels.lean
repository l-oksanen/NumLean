/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-!
# Time steps of conservation laws: the kernels of the step benchmark

The launches of one time step of four programs, copies of the kernels of the package Lanyon (its case studies of
conservation laws), each a generic `Tensor.ofFnK` with `@[nospecialize, jit_precompile Float64]` as there:

* `Burgers`: a periodic MUSCL-minmod-Rusanov step of second order, two launches over `n` cells;
* `Maxwell`: a step of Yee's scheme with conducting walls, six launches over `n × n` cells;
* `Vlasov`: a step of the 1x1v Vlasov equation, two launches over `n × n` cells with five loads per axis;
* `Euler`: a stage of the one-dimensional Euler equations on `n × 3` scalars: the ghost cells, the face data (a launch of
  small tensors), the stage, the speeds of the rows.

`axpb` and `bz` are single launches: one buffer and three parameters, three buffers and four parameters.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.StepBench

open NumLean NumLean.KernelLang NumLean.Tensor

variable {R Rs : Type} [RealModelOps R Rs]

/-! ### Single launches -/

/-- `a x + b`. -/
@[nospecialize, jit_precompile Float64]
def axpb {n : Nat} (a b : R) (x : R^[n]) : R^[n] := Tensor.ofFnK fun i : Fin n => a * x[i] + b

/-! ### Burgers -/

namespace Burgers

/-- The minmod slope of the cell `b` between `a` and `c`. -/
@[inline] def minmodSlope (a b c : R) : R :=
  if ¬ (c - b < 0) ∧ ¬ (0 < c - b) then 0 else ROps.max 0 (ROps.min ((b - a) / (c - b)) 1) * (c - b)

/-- The MUSCL-Rusanov flux of the Burgers law between the cells `b` and `c`. -/
@[inline] def faceFlux (a b c d : R) : R :=
  let uL := b + minmodSlope a b c / 2
  let uR := c - minmodSlope b c d / 2
  let s := ROps.max (ROps.abs uL) (ROps.abs uR)
  (uL * uL / 2 + uR * uR / 2) / 2 - s * (uR - uL) / 2

/-- The right-hand side at a cell from the five cells around it. -/
@[inline] def rhsOf (h um2 um1 u0 up1 up2 : R) : R :=
  let fp := faceFlux um1 u0 up1 up2
  let fm := faceFlux um2 um1 u0 up1
  Neg.neg (fp - fm) / h

/-- `u[n - 1 - i]`. -/
@[inline] def getRev {n : Nat} (u : R^[n]) (i : Fin n) : R :=
  u[(⟨n - 1 - i.val, by have := i.isLt; omega⟩ : Fin n)]

/-- `u[(n - 2 - i) mod n]`. -/
@[inline] def getRevPrev {n : Nat} (u : R^[n]) (i : Fin n) : R :=
  if i.val + 1 < n then u[(⟨n - 2 - i.val, by have := i.isLt; omega⟩ : Fin n)]
  else u[(⟨n - 1, by have := i.isLt; omega⟩ : Fin n)]

/-- `u[(n - 3 - i) mod n]`. -/
@[inline] def getRevPrev2 {n : Nat} (u : R^[n]) (i : Fin n) : R :=
  if i.val + 2 < n then u[(⟨n - 3 - i.val, by have := i.isLt; omega⟩ : Fin n)]
  else if i.val + 1 < n then u[(⟨n - 1, by have := i.isLt; omega⟩ : Fin n)]
  else u[(⟨n - 2, by have := i.isLt; omega⟩ : Fin n)]

/-- `u[(n - i) mod n]`. -/
@[inline] def getRevNext {n : Nat} (u : R^[n]) (i : Fin n) : R :=
  if 0 < i.val then u[(⟨n - 1 - (n - 1 - (n - i.val)), by have := i.isLt; omega⟩ : Fin n)]
  else u[(⟨0, by have := i.isLt; omega⟩ : Fin n)]

/-- `u[(n + 1 - i) mod n]`. -/
@[inline] def getRevNext2 {n : Nat} (u : R^[n]) (i : Fin n) : R :=
  if 1 < i.val then u[(⟨n - 1 - (n - 2 - (n - i.val)), by have := i.isLt; omega⟩ : Fin n)]
  else if 0 < i.val then u[(⟨0, by have := i.isLt; omega⟩ : Fin n)]
  else u[(⟨n - 1 - (n - 2), by have := i.isLt; omega⟩ : Fin n)]

/-- The right-hand side at the cell `n - 1 - i`. -/
@[inline] def rhsAtRev {n : Nat} (h : R) (u : R^[n]) (i : Fin n) : R :=
  let um2 := getRevPrev2 u i
  let um1 := getRevPrev u i
  let u0 := getRev u i
  let up1 := getRevNext u i
  let up2 := getRevNext2 u i
  rhsOf h um2 um1 u0 up1 up2

/-- The right-hand side at the cell `i` of the reverse of `w`. -/
@[inline] def rhsAtOfRev {n : Nat} (h : R) (w : R^[n]) (i : Fin n) : R :=
  let vm2 := getRevNext2 w i
  let vm1 := getRevNext w i
  let v0 := getRev w i
  let vp1 := getRevPrev w i
  let vp2 := getRevPrev2 w i
  rhsOf h vm2 vm1 v0 vp1 vp2

/-- The first stage, stored in reverse order. -/
@[nospecialize, jit_precompile Float64]
def eulerKernel {n : Nat} (h τ : R) (u : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i : Fin n => getRev u i + τ * rhsAtRev h u i

/-- The second stage. -/
@[nospecialize, jit_precompile Float64]
def heunKernel {n : Nat} (h τ : R) (u w : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i : Fin n => (1 / 2) * u[i] + (1 / 2) * (getRev w i + τ * rhsAtOfRev h w i)

/-- One step. -/
@[noinline] def step {n : Nat} (h τ : Float) (u : Float^[n]) : Float^[n] := heunKernel h τ u (eulerKernel h τ u)

end Burgers

/-! ### Maxwell -/

namespace Maxwell

variable {nx ny : Nat}

/-- The periodic neighbour `i + 1`. -/
@[inline] def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

/-- `u[i + 1, j]`, periodic. -/
@[inline] def getNext0 (u : R^[nx, ny]) (ij : Fin nx × Fin ny) : R := u[next ij.1, ij.2]

/-- `u[i - 1, j]`, periodic. -/
@[inline] def getPrev0 (u : R^[nx, ny]) (ij : Fin nx × Fin ny) : R :=
  if h : 0 < ij.1.val then u[(⟨nx - 1 - (nx - ij.1.val), by have := ij.1.isLt; omega⟩ : Fin nx), ij.2]
  else u[(⟨nx - 1, by have := ij.1.isLt; omega⟩ : Fin nx), ij.2]

/-- `u[i, j + 1]`, periodic. -/
@[inline] def getNext1 (u : R^[nx, ny]) (ij : Fin nx × Fin ny) : R :=
  if h : ij.2.val + 1 < ny then u[ij.1, (⟨ij.2.val + 1, h⟩ : Fin ny)]
  else u[ij.1, (⟨0, by have := ij.2.isLt; omega⟩ : Fin ny)]

/-- `u[i, j - 1]`, periodic, or itself at `j = 0` with `w = 1`. -/
@[inline] def getPrev1 (w : Nat) (u : R^[nx, ny]) (ij : Fin nx × Fin ny) : R :=
  if h : 0 < ij.2.val then u[ij.1, (⟨ny - 1 - (ny - ij.2.val), by have := ij.2.isLt; omega⟩ : Fin ny)]
  else u[ij.1, (⟨ny - 1 - (ny - 1) * w, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by have := ij.2.isLt; omega)⟩ :
    Fin ny)]

/-- The update of `B.x`. -/
@[nospecialize, jit_precompile Float64]
def bxKernel (ay : R) (Ez Bx : R^[nx, ny]) : R^[nx, ny] :=
  Tensor.ofFnK fun ij : Fin nx × Fin ny => Bx[ij] - ay * (getNext1 Ez ij - Ez[ij])

/-- The update of `B.y`. -/
@[nospecialize, jit_precompile Float64]
def byKernel (ax : R) (Ez By : R^[nx, ny]) : R^[nx, ny] :=
  Tensor.ofFnK fun ij : Fin nx × Fin ny => By[ij] + ax * (getNext0 Ez ij - Ez[ij])

/-- The update of `B.z`. -/
@[nospecialize, jit_precompile Float64]
def bzKernel (ax ay : R) (Ex Ey Bz : R^[nx, ny]) : R^[nx, ny] :=
  Tensor.ofFnK fun ij : Fin nx × Fin ny =>
    Bz[ij] - (ax * (getNext0 Ey ij - Ey[ij]) - ay * (getNext1 Ex ij - Ex[ij]))

/-- The update of `E.x`. -/
@[nospecialize, jit_precompile Float64]
def exKernel (w : Nat) (cy : R) (Bz Ex : R^[nx, ny]) : R^[nx, ny] :=
  Tensor.ofFnK fun ij : Fin nx × Fin ny => Ex[ij] + cy * (Bz[ij] - getPrev1 w Bz ij)

/-- The update of `E.y`. -/
@[nospecialize, jit_precompile Float64]
def eyKernel (w : Nat) (cx : R) (Bz Ey : R^[nx, ny]) : R^[nx, ny] :=
  Tensor.ofFnK fun ij : Fin nx × Fin ny =>
    Ey[ij] - (if ij.1.val < w then 0 else cx) * (Bz[ij] - getPrev0 Bz ij)

/-- The update of `E.z`. -/
@[nospecialize, jit_precompile Float64]
def ezKernel (w : Nat) (cx cy : R) (Bx By Ez : R^[nx, ny]) : R^[nx, ny] :=
  Tensor.ofFnK fun ij : Fin nx × Fin ny =>
    if ij.2.val < w then Ez[ij] else
      Ez[ij] + ((if ij.1.val < w then 0 else cx) * (By[ij] - getPrev0 By ij) -
        (if ij.1.val < w then 0 else cy) * (Bx[ij] - getPrev1 w Bx ij))

/-- The fields. -/
structure Fields (nx ny : Nat) where
  /-- The component `E.x`. -/
  ex : Float^[nx, ny]
  /-- The component `E.y`. -/
  ey : Float^[nx, ny]
  /-- The component `E.z`. -/
  ez : Float^[nx, ny]
  /-- The component `B.x`. -/
  bx : Float^[nx, ny]
  /-- The component `B.y`. -/
  by' : Float^[nx, ny]
  /-- The component `B.z`. -/
  bz : Float^[nx, ny]

/-- One step with conducting walls. -/
@[noinline] def step (ax ay : Float) (F : Fields nx ny) : Fields nx ny :=
  let ex := exKernel 1 ay F.bz F.ex
  let ey := eyKernel 1 ax F.bz F.ey
  let ez := ezKernel 1 ax ay F.bx F.by' F.ez
  { ex, ey, ez, bx := bxKernel ay ez F.bx, by' := byKernel ax ez F.by', bz := bzKernel ax ay ex ey F.bz }

end Maxwell

/-! ### Vlasov -/

namespace Vlasov

variable {nx nv : Nat}

/-- The periodic neighbour `i - 1`. -/
@[inline] def prev {n : Nat} (i : Fin n) : Fin n :=
  ⟨if 1 ≤ i.val then i.val - 1 else i.val + n - 1, by have := i.isLt; split <;> omega⟩

/-- The periodic neighbour `i - 2`. -/
@[inline] def prev2 {n : Nat} (i : Fin n) : Fin n :=
  ⟨if 2 ≤ i.val then i.val - 2 else if 2 ≤ i.val + n then i.val + n - 2 else 0,
    by have := i.isLt; split <;> (try split) <;> omega⟩

/-- The periodic neighbour `i + 1`. -/
@[inline] def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨if i.val + 1 < n then i.val + 1 else 0, by have := i.isLt; split <;> omega⟩

/-- The periodic neighbour `i + 2`. -/
@[inline] def next2 {n : Nat} (i : Fin n) : Fin n :=
  ⟨if i.val + 2 < n then i.val + 2 else if i.val + 2 < 2 * n then i.val + 2 - n else 0,
    by have := i.isLt; split <;> (try split) <;> omega⟩

/-- The neighbour `j - 1`, clamped. -/
@[inline] def down {n : Nat} (j : Fin n) : Fin n :=
  ⟨if 1 ≤ j.val then j.val - 1 else j.val, by have := j.isLt; split <;> omega⟩

/-- The neighbour `j - 2`, clamped. -/
@[inline] def down2 {n : Nat} (j : Fin n) : Fin n :=
  ⟨if 2 ≤ j.val then j.val - 2 else 0, by have := j.isLt; split <;> omega⟩

/-- The neighbour `j + 1`, clamped. -/
@[inline] def up {n : Nat} (j : Fin n) : Fin n :=
  ⟨if j.val + 1 < n then j.val + 1 else j.val, by have := j.isLt; split <;> omega⟩

/-- The neighbour `j + 2`, clamped. -/
@[inline] def up2 {n : Nat} (j : Fin n) : Fin n :=
  ⟨if j.val + 2 < n then j.val + 2 else n - 1, by have := j.isLt; split <;> omega⟩

/-- The MUSCL-Rusanov flux of the advection law `u f`. -/
@[inline] def faceFlux (u a b d e : R) : R :=
  let fL := b + Burgers.minmodSlope a b d / 2
  let fR := d - Burgers.minmodSlope b d e / 2
  let s := ROps.max (ROps.abs u) (ROps.abs u)
  (u * fL + u * fR) / 2 - s * (fR - fL) / 2

/-- The flux through a wall. -/
@[inline] def wallOut (out : R) (c g : R) : R := out * (ROps.max c 0 * g)

/-- The right-hand side at `(i, j)`. -/
@[inline] def rhsAt (hx hv out : R) (v : R^[nv]) (a : R^[nx]) (f : R^[nx, nv]) (i : Fin nx) (j : Fin nv) :
    R :=
  let c := v[j]
  let xm2 := f[prev2 i, j]
  let xm1 := f[prev i, j]
  let f0 := f[i, j]
  let xp1 := f[next i, j]
  let xp2 := f[next2 i, j]
  let rx := Neg.neg (faceFlux c xm1 f0 xp1 xp2 - faceFlux c xm2 xm1 f0 xp1) / hx
  let e := a[i]
  let vm2 := f[i, down2 j]
  let vm1 := f[i, down j]
  let vp1 := f[i, up j]
  let vp2 := f[i, up2 j]
  let rv := Neg.neg (faceFlux e vm1 f0 vp1 vp2 - faceFlux e vm2 vm1 f0 vp1) / hv
  let w := (if j.val + 1 = nv then (e * f0 - wallOut out e f0) / hv else 0) -
    (if j.val = 0 then (e * f0 + wallOut out (-e) f0) / hv else 0)
  rx + (rv + w)

/-- The first stage. -/
@[nospecialize, jit_precompile Float64]
def eulerKernel (hx hv out τ : R) (v : R^[nv]) (a : R^[nx]) (f : R^[nx, nv]) : R^[nx, nv] :=
  Tensor.ofFnK fun ij : Fin nx × Fin nv => f[ij] + τ * rhsAt hx hv out v a f ij.1 ij.2

/-- The second stage. -/
@[nospecialize, jit_precompile Float64]
def heunKernel (hx hv out τ : R) (v : R^[nv]) (a : R^[nx]) (f g : R^[nx, nv]) : R^[nx, nv] :=
  Tensor.ofFnK fun ij : Fin nx × Fin nv =>
    (1 / 2) * f[ij] + (1 / 2) * (g[ij] + τ * rhsAt hx hv out v a g ij.1 ij.2)

/-- One step. -/
@[noinline] def step (hx hv τ : Float) (v : Float^[nv]) (a : Float^[nx]) (f : Float^[nx, nv]) : Float^[nx, nv] :=
  heunKernel hx hv 0 τ v a f (eulerKernel hx hv 0 τ v a f)

end Vlasov

/-! ### Euler -/

namespace Euler

variable {n : Nat}

/-- The row `i` as a small tensor. -/
@[inline] def row {n m : Nat} (u : R^[n, m]) (i : Fin n) : R^⟦m⟧ := ⊞ k => u[(i, k)]

/-- The pressure of the state `U`. -/
@[inline] def pressure (γ : R) (U : R^⟦3⟧) : R := (γ - 1) * (U[2] - U[1] * U[1] / (2 * U[0]))

/-- The flux of the state `U`. -/
@[inline] def flux (γ : R) (U : R^⟦3⟧) : R^⟦3⟧ :=
  let u := U[1] / U[0]
  let p := pressure γ U
  ⊞ k => if k.val = 0 then U[1] else if k.val = 1 then U[1] * u + p else (U[2] + p) * u

/-- The largest wave speed of the state `U`. -/
@[inline] def maxSpeed (γ : R) (U : R^⟦3⟧) : R :=
  ROps.abs (U[1] / U[0]) + ROps.sqrt (γ * pressure γ U / U[0])

/-- The state, the flux and the speed of a cell in one vector of seven numbers. -/
@[inline] def pack (γ : R) (U : R^⟦3⟧) : R^⟦7⟧ :=
  let f := flux γ U
  let s := maxSpeed γ U
  ⊞ k => if k.val < 3 then U[k.val % 3]'(Nat.mod_lt _ (by decide))
    else if k.val < 6 then f[k.val % 3]'(Nat.mod_lt _ (by decide)) else s

/-- The grid with one periodic ghost cell on each side. -/
@[nospecialize, jit_precompile Float64]
def padKernel (hn : 0 < n) (u : R^[n, 3]) : R^[n + 2, 3] :=
  Tensor.ofFnK fun rk : Fin (n + 2) × Fin 3 => u[((⟨(rk.1.1 + 2 * n - 1) % n, Nat.mod_lt _ hn⟩ : Fin n), rk.2)]

/-- The face data of every cell of the padded grid, a launch of small tensors. -/
@[nospecialize, jit_precompile Float64]
def facesKernel (γ : R) (ug : R^[n + 2, 3]) : (R^⟦7⟧)^[n + 2] :=
  Tensor.ofFnK fun j : Fin (n + 2) => pack γ (row ug j)

/-- The Rusanov flux through the face between the rows `l` and `r` of the face data. -/
@[inline] def faceFluxOf (F : R^[n + 2, 7]) (l r : Fin (n + 2)) (k : Fin 3) : R :=
  let a := F[(l, (⟨k.1, by omega⟩ : Fin 7))]
  let b := F[(r, (⟨k.1, by omega⟩ : Fin 7))]
  let fa := F[(l, (⟨3 + k.1, by omega⟩ : Fin 7))]
  let fb := F[(r, (⟨3 + k.1, by omega⟩ : Fin 7))]
  let s := ROps.max F[(l, (⟨6, by omega⟩ : Fin 7))] F[(r, (⟨6, by omega⟩ : Fin 7))]
  (1 / 2 : R) * (fa + fb) - s / 2 * (b - a)

/-- The stage `u + τ L(u)`. -/
@[nospecialize, jit_precompile Float64]
def stageKernel (h τ : R) (F : R^[n + 2, 7]) (u : R^[n, 3]) : R^[n, 3] :=
  Tensor.ofFnK fun ik : Fin n × Fin 3 => u[ik] + τ * ((-1 / h) *
    (faceFluxOf F ⟨ik.1.1 + 1, by omega⟩ ⟨ik.1.1 + 2, by omega⟩ ik.2 -
      faceFluxOf F ⟨ik.1.1, by omega⟩ ⟨ik.1.1 + 1, by omega⟩ ik.2))

/-- The speeds of the rows. -/
@[nospecialize, jit_precompile Float64]
def rowSpeeds (F : R^[n + 2, 7]) : R^[n + 2] :=
  Tensor.ofFnK fun j : Fin (n + 2) => F[(j, (⟨6, by omega⟩ : Fin 7))]

/-- One stage: the new state, and the speed of the first row. -/
@[noinline] def step (hn : 0 < n) (h τ : Float) (s : Float^[n, 3] × Float) : Float^[n, 3] × Float :=
  let D := facesKernel 1.4 (padKernel hn s.1)
  let F : Float^[n + 2, 7] := (Tensor.toTensors D : Tensor (Tensor Float (Fin 7)) (Fin (n + 2))).uncurry
  (stageKernel h τ F s.1, s.2 + (rowSpeeds F)[(⟨0, by omega⟩ : Fin (n + 2))])

end Euler

end NumLean.Benchmarks.Host.StepBench
