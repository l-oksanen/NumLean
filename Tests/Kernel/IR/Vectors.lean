/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Kernel.Util
public meta import NumLean
public meta import Tests.Kernel.Util

/-!
# Small vectors, and kernels written once for every dimension

* `vmix`: buffers of `real[3]`, a vector parameter, vector literals, broadcast, componentwise arithmetic and
  functions, `dot`, component reads and writes (also out of bounds), `select` on vectors, a vector output.
* `dotK d`, `normalizeK d`, `centroidK d`: **one definition for every dimension** `d` (a Lean variable); each `d`
  is its own kernel. `dotK_evalAt` is a theorem for every `d` and every model; `dotK_real` says that over
  `ℝ` the result is `∑ c, x[i, c] * y[i, c]`.
* `laplaceND d`: a **grid** kernel for every dimension: the Laplacian on `w^d` points, with a staged loop over the
  axes (`for% a in [0:d] do …`), run at `d = 0 … 4` against a plain Lean reference.
* `assembleQ1v`: the Q1 stiffness assembly with one `real[9]` row per node (no `gid / 9`).

The runs on host tensors (the interpreter) are against a plain Lean reference, at small sizes. Every kernel on
device tensors against host tensors, bit for bit, and the integer width of the launches are tested in
NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Vectors

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- A tour of the vector operations on `real[3]`. -/
def vmix : ElemKernel (.vec 3) := kernel% (s : real) (w : real[3]) [p : real[3], q : real[3], t] : real[3] =>
  let a := p[gid]
  let b := q[gid + 1]
  let mut v := a * s + b / 2.0 - w
  -- componentwise functions and a broadcast
  v := abs(v) + 1
  let c := dot(a, b) + a[0] * b[2] - a[5]
  let mut u : real[3] := 0
  for k in [0:4] do
    u[k] := v[2 - k] * t[gid] + real(k)
  u[gid % 3] := c
  return select(c > 0.0, u + vec(1.0, 2.0, c), min(u, v) * 0.5)

/-- The dot product of the rows of two buffers of vectors, for every dimension. -/
def dotK (d : Nat) : ElemKernel .real := kernel% [x : real[d], y : real[d]] =>
  return dot(x[gid], y[gid])

/-- Rows scaled to unit length, for every dimension. -/
def normalizeK (d : Nat) : ElemKernel (.vec d) := kernel% [x : real[d]] : real[d] =>
  let v := x[gid]
  return v / sqrt(dot(v, v))

/-- The centroid of `m` consecutive points, for every dimension: a vector accumulator in a loop. -/
def centroidK (d : Nat) : ElemKernel (.vec d) := kernel% (m : int) [x : real[d]] : real[d] =>
  let mut c : real[d] := 0
  for k in [0:m] do
    c := c + x[gid + k]
  return c / real(m)

/-- The Q1 stiffness matrix as one row of 9 stencil entries per node. -/
def assembleQ1v : ElemKernel (.vec 9) := kernel% (nx ny : int) [kappa] : real[9] =>
  let ix := gid % nx
  let iy := gid / nx
  let mut row : real[9] := 0
  for s in [0:9] do
    let dx := s % 3 - 1
    let dy := s / 3 - 1
    let dist := dx * dx + dy * dy
    let entry := select(dist == 0, 4.0, select(dist == 1, -1.0, -2.0)) / 6.0
    let mut acc : real := 0
    for a in [0:2] do
      for b in [0:2] do
        let ex := ix - 1 + a
        let ey := iy - 1 + b
        let lx := 1 - a + dx
        let ly := 1 - b + dy
        if ex >= 0 && ex < nx - 1 && ey >= 0 && ey < ny - 1 && lx >= 0 && lx <= 1 && ly >= 0 && ly <= 1 then
          acc := acc + kappa[ey * (nx - 1) + ex] * entry
    row[s] := acc
  return row

/-- The Laplacian on a grid of `w` points in each of `d` dimensions (row-major), with zero values outside: **one
definition for every dimension of the grid**. The loop over the axes is staged: it is unrolled when the kernel
is built, so `stride` is updated by `d` assignments in sequence and the kernel has no loop. -/
def laplaceND (d : Nat) : ElemKernel .real := kernel% (w : int) (ih2 : real) [u] =>
  let mut acc : real := 0
  let mut stride := 1
  for% _a in [0:d] do
    let ia := (gid / stride) % w
    let lo := select(ia > 0, u[gid - stride], 0.0)
    let hi := select(ia < w - 1, u[gid + stride], 0.0)
    acc := acc + (lo + hi - 2.0 * u[gid])
    stride := stride * w
  return acc * ih2

/-- `laplaceND` in plain Lean, with the operations in the kernel's order. -/
def laplaceNDRef (d w : Nat) (ih2 : Float32) (u : Array Float32) : Array Float32 :=
  Array.ofFn fun (g : Fin u.size) => Id.run do
    let at' (i : Int) : Float32 := if 0 ≤ i ∧ i.toNat < u.size then u[i.toNat]! else 0
    let mut acc : Float32 := 0
    let mut stride : Nat := 1
    for _ in [0:d] do
      let ia := (g.val / stride) % w
      let lo := if ia > 0 then at' ((g.val : Int) - stride) else 0
      let hi := if ia + 1 < w then at' ((g.val : Int) + stride) else 0
      acc := acc + (lo + hi - 2.0 * u[g])
      stride := stride * w
    return acc * ih2

/-! ### Theorems for every dimension -/

/-- `dotK d` in every model and every dimension: the dot product of the two elements. -/
theorem dotK_evalAt {R : Type} [ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt] (d : Nat) (x y : BufView R (.vec d)) (i : Nat) :
    (dotK d).evalAt () (x, y, ()) i = vdot (x.read (i : Int)) (y.read (i : Int)) :=
  rfl

section

variable {R Rs : Type} [ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

/-- The dot products of the elements of `x` and `y` (tensors of vectors), one kernel, for every dimension. -/
def rowDots {n d : Nat} (x y : Tensor (SmallTensor R h(d)) (Fin n)) : R^[n] :=
  (dotK d).run () (↑x, ↑y, ()) (Fin n)

/-- In **every** model and every dimension, entry `i` is NumLean's dot product of the two elements: also bit for
bit on the floats and on the device. -/
theorem rowDots_getElem {n d : Nat} (x y : Tensor (SmallTensor R h(d)) (Fin n)) (i : Fin n) :
    (rowDots x y)[i] = SmallTensor.dot x[i] y[i] := by
  refine (ElemKernel.Lemmas.getElem_run (dotK d) _ _ (Fin n) i).trans ?_
  refine (dotK_evalAt d (AnyBuf.ofTensorArr x).view (AnyBuf.ofTensorArr y).view i.val).trans ?_
  rw [BufView.Lemmas.read_natCast _ _ i.isLt, BufView.Lemmas.read_natCast _ _ i.isLt, AnyBuf.Lemmas.view_ofTensorArr_get,
    AnyBuf.Lemmas.view_ofTensorArr_get]
  exact Expr.Lemmas.vdot_eq_dot _ _

end

/-- Over the reals, for every dimension: entry `i` is `∑ c, x[i][c] * y[i][c]`. -/
theorem rowDots_real {n d : Nat} (x y : Tensor (SmallTensor ℝ h(d)) (Fin n)) (i : Fin n) :
    (rowDots x y)[i] = ∑ c : Fin d, x[i][c] * y[i][c] := by
  rw [rowDots_getElem]
  simp [SmallTensor.dot]

/-! ### The tests on host tensors -/

/-- A buffer of `m` vectors of dimension `d`. -/
def vv32 (m d : Nat) (seed : Nat) : AnyBuf Float32 (.vec d) :=
  AnyBuf.ofTensorArr (Tensor.ofFn fun (i : Fin m) =>
    (SmallTensor.ofFn1 fun (c : Fin d) => f32 (i.val * d + c.val + seed) : SmallTensor Float32 h(d)))

/-- `dotK d` on host tensors against the dot product of the rows in plain Lean (the sum in the order of
`SmallTensor.dot`). -/
def dotKRef (m d : Nat) (s₁ s₂ : Nat) : Array Float32 :=
  Array.ofFn fun (i : Fin m) =>
    SmallTensor.dot (SmallTensor.ofFn1 fun (c : Fin d) => f32 (i.val * d + c.val + s₁) : SmallTensor Float32 h(d))
      (SmallTensor.ofFn1 fun (c : Fin d) => f32 (i.val * d + c.val + s₂))

-- every kernel runs on host tensors and returns `n` elements of its width
#guard (host32 vmix ((0.75 : Float32), ((SmallTensor.ofFn1 fun i => if i.val = 0 then 0.25 else if i.val = 1
  then -1.5 else 2.0 : SmallTensor Float32 h(3)), ())) (vv32 12 3 0, vv32 12 3 1000,
    v32 (Array.ofFn fun (i : Fin 12) => f32 (i.val + 7)), ()) 12).size == 36
#guard [1, 2, 3, 4, 7].all fun d =>
  mism32 (host32 (dotK d) () (vv32 12 d 0, vv32 12 d 500, ()) 12) (dotKRef 12 d 0 500) == 0
    && (host32 (normalizeK d) () (vv32 12 d 3, ()) 12).size == 12 * d
    && (host32 (centroidK d) ((5 : Int), ()) (vv32 12 d 11, ()) 12).size == 12 * d
#guard mism32 (host32 (dotK 0) () (vv32 12 0 0, vv32 12 0 0, ()) 12) (Array.replicate 12 0) == 0

/-- A grid kernel for every dimension: the Laplacian on `w^d` points on host tensors, the entries that differ
from the plain Lean reference. -/
def laplaceNDMism (d w : Nat) : Nat :=
  let m := w ^ d
  let u := Array.ofFn fun (i : Fin m) => f32 (i.val + 3)
  let params : Env Float32 (laplaceND d).sig.params := ((w : Int), ((16.0 : Float32), ()))
  mism32 (host32 (laplaceND d) params (v32 u, ()) m) (laplaceNDRef d w 16.0 u)

-- one definition for every grid dimension, a staged loop over the axes: host = plain Lean reference, bit for bit
#guard [(0, 5), (1, 40), (2, 7), (3, 4), (4, 3)].all fun ((d, w) : Nat × Nat) => laplaceNDMism d w == 0

/-- The Q1 assembly with a `real[9]` row per node on host tensors: the number of entries and the largest row
sum (the rows of a stiffness matrix sum to zero). -/
def assembleQ1vRows (nx ny : Nat) : Nat × Float32 :=
  let ne := (nx - 1) * (ny - 1)
  let kappa : Array Float32 := Array.ofFn fun (e : Fin ne) => 0.5 + Float32.ofNat ((e.val * 37 + 5) % 17) * 0.125
  let params : Env Float32 assembleQ1v.sig.params := ((nx : Int), ((ny : Int), ()))
  let h := host32 assembleQ1v params (v32 kappa, ()) (nx * ny)
  (h.size, Id.run do
    let mut rowWorst : Float32 := 0
    for node in [0:nx * ny] do
      let mut row : Float32 := 0
      for s in [0:9] do
        row := row + h[9 * node + s]!
      rowWorst := max rowWorst row.abs
    return rowWorst)

#guard (assembleQ1vRows 7 5).1 == 9 * 7 * 5 && (assembleQ1vRows 7 5).2 ≤ 1e-5

end NumLean.Tests.KernelLang.Vectors
