/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util

/-!
# Small matrices, and finite elements with geometry

* `matOps`: a tour of the matrix operations on `real[3, 3]` (product, transpose, determinant, inverse, product
  with a vector, outer product, identity, entries, rows).
* `invCheck`: `A * inv(A) - I` is zero within rounding (2x2 and 3x3).
* `p1Stiffness`: the element stiffness matrices of linear triangles on a **deformed** mesh. Each work item is one
  triangle: it reads its three node coordinates, forms the Jacobian, inverts it, and returns the 3x3 matrix
  `|det J| / 2 * G Gᵀ` with `G` the gradients of the shape functions. Checked against the textbook formula
  `(bᵢ bⱼ + cᵢ cⱼ) / 4A` written in plain Lean, and for symmetry and zero row sums.
* `invT`, `matmulT`: the kernels `inv(A[gid])` and `matmul(A[gid], B[gid])` as functions on tensors of matrices.
  `invT_getElem` and `matmulT_getElem` hold in **every** model: the entries are NumLean's `SmallTensor.inv` and
  `SmallTensor.matMul` of the elements. The test checks it on host tensors (the interpreter), bit for bit, against
  NumLean's own small-tensor code.

The sizes are small. Every kernel on device tensors against host tensors, bit for bit, is tested in
NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Matrices

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- A tour of the matrix operations. -/
def matOps : ElemKernel (.mat 3 3) := kernel% [A : real[3, 3], B : real[3, 3], v : real[3]] : real[3, 3] =>
  let a := A[gid]
  let b := B[gid]
  let bt := transpose(b)
  let c := matmul(a, bt)
  let ai := inv(a)
  let x := v[gid]
  let w := matvec(ai, x)
  let mut r : real[3, 3] := c * 0.5 + outer(w, x) + eye() * det(a)
  r[1, 2] := a[2, 0] + ai[0, gid % 4] + dot(a[1], b[gid % 3])
  return r

/-- `A * inv(A) - I` for 3x3 matrices. -/
def invCheck3 : ElemKernel (.mat 3 3) := kernel% [A : real[3, 3]] : real[3, 3] =>
  let a := A[gid]
  let ai := inv(a)
  let one : real[3, 3] := eye()
  return matmul(a, ai) - one

/-- `A * inv(A) - I` for 2x2 matrices. -/
def invCheck2 : ElemKernel (.mat 2 2) := kernel% [A : real[2, 2]] : real[2, 2] =>
  let a := A[gid]
  let ai := inv(a)
  let one : real[2, 2] := eye()
  return matmul(a, ai) - one

/-- The element stiffness matrices of linear triangles on a grid of `nx` nodes per row whose node coordinates are
the buffer `X`. Two triangles per cell: work item `2 * cell` is `(n00, n10, n11)`, `2 * cell + 1` is
`(n00, n11, n01)`. -/
def p1Stiffness : ElemKernel (.mat 3 3) := kernel% (nx : int) [X : real[2]] : real[3, 3] =>
  let cell := gid / 2
  let cx := cell % (nx - 1)
  let cy := cell / (nx - 1)
  let n0 := cy * nx + cx
  let n1 := select(gid % 2 == 0, n0 + 1, n0 + nx + 1)
  let n2 := select(gid % 2 == 0, n0 + nx + 1, n0 + nx)
  let p0 := X[n0]
  let e1 := X[n1] - p0
  let e2 := X[n2] - p0
  -- the Jacobian of the map from the reference triangle, and the gradients of the three shape functions
  let J : real[2, 2] := [[e1[0], e2[0]], [e1[1], e2[1]]]
  let Ji := inv(J)
  let G0 : real[3, 2] := [[-1.0, -1.0], [1.0, 0.0], [0.0, 1.0]]
  let G := matmul(G0, Ji)
  let Gt := transpose(G)
  let K := matmul(G, Gt)
  return K * (abs(det(J)) * 0.5)

/-- The textbook element matrix of the triangle `p0 p1 p2`: `(bᵢ bⱼ + cᵢ cⱼ) / 4A`. -/
def p1Ref (p0 p1 p2 : Float64 × Float64) : Array Float64 :=
  let b : Array Float64 := #[p1.2 - p2.2, p2.2 - p0.2, p0.2 - p1.2]
  let c : Array Float64 := #[p2.1 - p1.1, p0.1 - p2.1, p1.1 - p0.1]
  let area := ((p1.1 - p0.1) * (p2.2 - p0.2) - (p2.1 - p0.1) * (p1.2 - p0.2)).abs * 0.5
  Array.ofFn fun (ij : Fin 9) => (b[ij.val / 3]! * b[ij.val % 3]! + c[ij.val / 3]! * c[ij.val % 3]!) / (4 * area)

/-- `inv(A[gid])` for matrices of any size. -/
def invK (d : Nat) : ElemKernel (.mat d d) := kernel% [A : real[d, d]] : real[d, d] =>
  return inv(A[gid])

/-- `matmul(A[gid], B[gid])`. -/
def matmulK (m k n : Nat) : ElemKernel (.mat m n) := kernel% [A : real[m, k], B : real[k, n]] : real[m, n] =>
  return matmul(A[gid], B[gid])

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

/-- The inverses of the matrices of `A`, one kernel. -/
def invT {n d : Nat} (A : Tensor (SmallTensor R h(d, d)) (Fin n)) : Tensor (SmallTensor R h(d, d)) (Fin n) :=
  (invK d).runArr () (↑A, ()) (Fin n)

/-- The products of the matrices of `A` and `B`, one kernel. -/
def matmulT {N m k n : Nat} (A : Tensor (SmallTensor R h(m, k)) (Fin N)) (B : Tensor (SmallTensor R h(k, n)) (Fin N)) :
    Tensor (SmallTensor R h(m, n)) (Fin N) :=
  (matmulK m k n).runArr () (↑A, ↑B, ()) (Fin N)

/-- In every model, for every size: the kernel computes NumLean's inverse of every element. -/
theorem invT_getElem {n d : Nat} (A : Tensor (SmallTensor R h(d, d)) (Fin n)) (i : Fin n) :
    (invT A)[i] = SmallTensor.inv A[i] := by
  refine (ElemKernel.Lemmas.getElem_runArr (invK d) _ _ (Fin n) i).trans ?_
  -- the call is `KFun.inv`: its correctness theorem gives the specification
  simp only [invK, ElemKernel.evalAt, Body.eval, Expr.eval, Env.get, Env.set, KFun.correct, Vars.vals,
    Expr.loadN, Bufs.get, Ins.views]
  rw [BufView.Lemmas.read_natCast _ _ i.isLt, AnyBuf.Lemmas.view_ofTensorArr_get]
  rfl

/-- In every model, for every shape: the kernel computes NumLean's matrix product of the elements. -/
theorem matmulT_getElem {N m k n : Nat} (A : Tensor (SmallTensor R h(m, k)) (Fin N))
    (B : Tensor (SmallTensor R h(k, n)) (Fin N)) (i : Fin N) :
    (matmulT A B)[i] = SmallTensor.matMul A[i] B[i] := by
  refine (ElemKernel.Lemmas.getElem_runArr (matmulK m k n) _ _ (Fin N) i).trans ?_
  simp only [matmulK, ElemKernel.evalAt, Body.eval, Expr.eval, Env.get, Env.set, KFun.correct, Vars.vals,
    Expr.loadN, Bufs.get, Ins.views]
  rw [BufView.Lemmas.read_natCast _ _ i.isLt, BufView.Lemmas.read_natCast _ _ i.isLt, AnyBuf.Lemmas.view_ofTensorArr_get,
    AnyBuf.Lemmas.view_ofTensorArr_get]
  rfl

end

/--
info: 'NumLean.Tests.KernelLang.Matrices.invT_getElem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms invT_getElem

/-- `m` matrices `r x c` with deterministic entries and `diag` added on the diagonal. -/
def m64 (m r c : Nat) (seed : Nat) (diag : Float64) : Tensor (SmallTensor Float64 h(r, c)) (Fin m) :=
  Tensor.ofFn fun i => SmallTensor.ofFn2 fun (a : Fin r) (b : Fin c) =>
    Util.g64 seed (i.val * r * c + a.val * c + b.val) + (if a.val == b.val then diag else 0)

/-- `m` vectors of dimension `d`. -/
def v64 (m d : Nat) (f : Nat → Nat → Float64) : Tensor (SmallTensor Float64 h(d)) (Fin m) :=
  Tensor.ofFn fun i => SmallTensor.ofFn1 fun (c : Fin d) => f i.val c.val

/-- The largest absolute value. -/
def worst (h : Array Float64) : Float64 := h.foldl (fun m x => max m x.abs) 0

-- the tour of the matrix operations runs on host tensors
#guard (host64 matOps () (↑(m64 6 3 3 1 3.0), ↑(m64 6 3 3 50 0.0), ↑(v64 6 3 fun i c => Util.g64 9 (i * 3 + c)), ()) 6).size
  == 54
-- `A * inv(A) - I` is zero within rounding, 3x3 and 2x2
#guard worst (host64 invCheck3 () (↑(m64 8 3 3 1 3.0), ()) 8) ≤ 1e-12
#guard worst (host64 invCheck2 () (↑(m64 8 2 2 5 2.0), ()) 8) ≤ 1e-12

/-- Linear triangles on a deformed mesh of `nx x ny` nodes, on host tensors: the largest difference from the
textbook formula, the largest row sum and the largest asymmetry. -/
def p1Check (nx ny : Nat) : Float64 × Float64 × Float64 := Id.run do
  let nn := nx * ny
  let coord (i c : Nat) : Float64 :=
    Float.ofNat (if c == 0 then i % nx else i / nx) + 0.2 * Util.g64 (c * 777) i
  let X := v64 nn 2 coord
  let ntri := 2 * (nx - 1) * (ny - 1)
  let params : Env Float64 p1Stiffness.sig.params := ((nx : Int), ())
  let h := host64 p1Stiffness params (↑X, ()) ntri
  let mut worstRef : Float64 := 0
  let mut worstRow : Float64 := 0
  let mut worstSym : Float64 := 0
  for t in [0:ntri] do
    let cell := t / 2
    let n0 := (cell / (nx - 1)) * nx + cell % (nx - 1)
    let n1 := if t % 2 == 0 then n0 + 1 else n0 + nx + 1
    let n2 := if t % 2 == 0 then n0 + nx + 1 else n0 + nx
    let pt (i : Nat) : Float64 × Float64 := (coord i 0, coord i 1)
    let ref := p1Ref (pt n0) (pt n1) (pt n2)
    for e in [0:9] do
      worstRef := max worstRef (h[9 * t + e]! - ref[e]!).abs
      worstSym := max worstSym (h[9 * t + e]! - h[9 * t + (e % 3) * 3 + e / 3]!).abs
    for r in [0:3] do
      worstRow := max worstRow (h[9 * t + 3 * r]! + h[9 * t + 3 * r + 1]! + h[9 * t + 3 * r + 2]!).abs
  return (worstRef, worstRow, worstSym)

#guard (p1Check 5 4).1 ≤ 1e-12 && (p1Check 5 4).2.1 ≤ 1e-12 && (p1Check 5 4).2.2 ≤ 1e-12

-- the kernels on host tensors against NumLean's own small-tensor code: bit for bit
#guard
  let A := m64 6 3 3 1 3.0
  mism64 (invT A).data.toArray
    (Tensor.ofFn fun i => SmallTensor.inv A[i] : Tensor (SmallTensor Float64 h(3, 3)) (Fin 6)).data.toArray == 0
#guard
  let A := m64 6 3 3 1 3.0
  let B := m64 6 3 3 50 0.0
  mism64 (matmulT A B).data.toArray
    (Tensor.ofFn fun i => SmallTensor.matMul A[i] B[i] : Tensor (SmallTensor Float64 h(3, 3)) (Fin 6)).data.toArray == 0
#guard
  let A4 := m64 4 4 4 77 4.0
  mism64 (invT A4).data.toArray
    (Tensor.ofFn fun i => SmallTensor.inv A4[i] : Tensor (SmallTensor Float64 h(4, 4)) (Fin 4)).data.toArray == 0

end NumLean.Tests.KernelLang.Matrices
