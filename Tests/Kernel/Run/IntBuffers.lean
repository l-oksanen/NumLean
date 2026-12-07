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
# Buffers of integers: unstructured meshes and sparse matrices

* `spmv`: the product of a sparse matrix in CSR form (`rowptr`, `col`, `val`) with a vector. One work item per
  row; the loop bounds and the column indices are read from buffers of 32-bit integers.
* `p1Mesh`: the element stiffness matrices of linear triangles on an **unstructured** mesh: the connectivity
  `tri : int` with the shape `[nt, 3]` gives the three nodes of every triangle, whose coordinates are gathered
  from `X`. The result is a `real[3, 3]` per triangle.
* `hashed`: a buffer of `u32`.

Each on host tensors (the interpreter) against the same computation in plain Lean. The same kernels on device
tensors (the integer width of the launch, index buffers resident on the device) are tested in NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.IntBuffers

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- `y = A x` for `A` in CSR form: row `gid` has the entries `rowptr[gid] … rowptr[gid + 1] - 1`. -/
def spmv : ElemKernel .real := kernel% [rowptr : int, col : int, val, x] =>
  let mut acc : real := 0
  for k in [rowptr[gid] : rowptr[gid + 1]] do
    acc := acc + val[k] * x[col[k]]
  return acc

/-- The stiffness matrix of every triangle of an unstructured mesh: `tri[t, a]` is node `a` of triangle `t`. -/
def p1Mesh : ElemKernel (.mat 3 3) := kernel% [X : real[2], tri[_nt, _three] : int] : real[3, 3] =>
  let p0 := X[tri[gid, 0]]
  let p1 := X[tri[gid, 1]]
  let p2 := X[tri[gid, 2]]
  -- the Jacobian of the map from the reference triangle, and the gradients of the shape functions
  let J : real[2, 2] := [[p1[0] - p0[0], p2[0] - p0[0]], [p1[1] - p0[1], p2[1] - p0[1]]]
  let Ji := inv(J)
  let G : real[3, 2] := [[0.0 - Ji[0, 0] - Ji[1, 0], 0.0 - Ji[0, 1] - Ji[1, 1]], [Ji[0, 0], Ji[0, 1]],
    [Ji[1, 0], Ji[1, 1]]]
  return (abs(det(J)) * 0.5) * matmul(G, transpose(G))

/-- A table of unsigned integers: every entry mixed with the index. -/
def hashed : ElemKernel .real := kernel% [t : u32] =>
  let h := (t[gid] ^^^ u32(gid)) * 2654435761
  return ureal(h >>> 8)

def run : IO Unit := do
  -- a sparse matrix: the 1D Laplacian with periodic wrap, plus a few long-range entries
  let n := 200
  let rows : Array (Array (Nat × Float64)) := Array.ofFn fun (i : Fin n) =>
    #[((i.val + n - 1) % n, -1.0), (i.val, 2.5), ((i.val + 1) % n, -1.0)]
      ++ (if i.val % 7 == 0 then #[((i.val * 37 + 11) % n, 0.25)] else #[])
  let nnz := rows.foldl (fun s r => s + r.size) 0
  let rowptrA : Array Int32 := (rows.foldl (fun (acc : Array Nat) r => acc.push (acc.back! + r.size)) #[0]).map
    fun (k : Nat) => Int32.ofNat k
  let colA : Array Int32 := rows.flatMap fun r => r.map fun (c, _) => Int32.ofNat c
  let valA : Array Float64 := rows.flatMap fun r => r.map (·.2)
  let rowptr : Tensor Int32 (Fin (n + 1)) := Tensor.ofFn fun i => rowptrA[i.val]!
  let col : Tensor Int32 (Fin nnz) := Tensor.ofFn fun i => colA[i.val]!
  let val : Float64^[nnz] := Tensor.ofFn fun i => valA[i.val]!
  let x : Float64^[n] := Tensor.ofFn fun i => Util.g64 4 i.val
  let hostIns : Ins Float64 spmv.sig.bufs := (AnyBuf.ofInt32 rowptr, AnyBuf.ofInt32 col, ↑val, ↑x, ())
  let h : Float64^[n] := spmv.run () hostIns (Fin n)
  let r : Array Float64 := rows.map fun row => row.foldl (fun acc (c, v) => acc + v * x.data.toArray[c]!) 0
  check (mism64 h.data.toArray r == 0) "IntBuffers: spmv differs from the plain Lean reference"
  -- an unstructured triangle mesh: a perturbed grid, each cell cut along a diagonal that depends on the cell
  let nx := 9
  let ny := 7
  let nn := nx * ny
  let coord (i c : Nat) : Float64 :=
    Float.ofNat (if c == 0 then i % nx else i / nx) + 0.2 * Util.g64 (c * 777) i
  let X : Tensor (SmallTensor Float64 h(2)) (Fin nn) := Tensor.ofFn fun i =>
    SmallTensor.ofFn1 fun (c : Fin 2) => coord i.val c.val
  let nt := 2 * (nx - 1) * (ny - 1)
  let nodes (t : Nat) : Array Nat :=
    let cell := t / 2
    let n0 := (cell / (nx - 1)) * nx + cell % (nx - 1)
    if cell % 2 == 0 then (if t % 2 == 0 then #[n0, n0 + 1, n0 + nx + 1] else #[n0, n0 + nx + 1, n0 + nx])
    else (if t % 2 == 0 then #[n0, n0 + 1, n0 + nx] else #[n0 + 1, n0 + nx + 1, n0 + nx])
  let tri : Tensor Int32 (Fin nt × Fin 3) := Tensor.ofFn fun ta => Int32.ofNat ((nodes ta.1.val)[ta.2.val]!)
  let hK : Tensor (SmallTensor Float64 h(3, 3)) (Fin nt) := p1Mesh.runArr () (↑X, AnyBuf.ofInt32 tri, ()) (Fin nt)
  let dA := hK.data.toArray
  -- the textbook formula (b_i b_j + c_i c_j) / 4A
  let mut worst : Float64 := 0
  let mut worstRow : Float64 := 0
  for t in [0:nt] do
    let ns := nodes t
    let p (a : Nat) : Float64 × Float64 := (coord ns[a]! 0, coord ns[a]! 1)
    let b := #[(p 1).2 - (p 2).2, (p 2).2 - (p 0).2, (p 0).2 - (p 1).2]
    let c := #[(p 2).1 - (p 1).1, (p 0).1 - (p 2).1, (p 1).1 - (p 0).1]
    let area := (((p 1).1 - (p 0).1) * ((p 2).2 - (p 0).2) - ((p 2).1 - (p 0).1) * ((p 1).2 - (p 0).2)).abs / 2
    for e in [0:9] do
      let ref := (b[e / 3]! * b[e % 3]! + c[e / 3]! * c[e % 3]!) / (4 * area)
      worst := max worst (dA[9 * t + e]! - ref).abs
    for row in [0:3] do
      worstRow := max worstRow (dA[9 * t + 3 * row]! + dA[9 * t + 3 * row + 1]! + dA[9 * t + 3 * row + 2]!).abs
  check (dA.size == 9 * nt) s!"IntBuffers: p1Mesh has {dA.size} entries"
  check (worst ≤ 1e-12) s!"IntBuffers: p1Mesh differs from the textbook formula by {worst}"
  check (worstRow ≤ 1e-12) s!"IntBuffers: p1Mesh: row sum {worstRow}"
  -- a buffer of unsigned integers
  let m := 300
  let t : Tensor UInt32 (Fin m) := Tensor.ofFn fun i => UInt32.ofNat (i.val * i.val + 12345)
  let hh : Float64^[m] := hashed.run () (AnyBuf.ofUInt32 t, ()) (Fin m)
  let rh : Array Float64 := Array.ofFn fun (i : Fin m) =>
    (((t.data.toArray[i.val]! ^^^ UInt32.ofNat i.val) * 2654435761) >>> (8 : UInt32)).toNat.toFloat
  check (mism64 hh.data.toArray rh == 0) "IntBuffers: hashed differs from the plain Lean reference"

#eval run

end NumLean.Tests.KernelLang.IntBuffers
