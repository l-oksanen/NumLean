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
# Three grid kernels: a Laplace operator, a wave equation in a domain given by an SDF, finite element assembly

All three are per-element kernels on a row-major grid: the work item turns `gid` into `(ix, iy)` with `%` and `/`.
Each goes through `ElemKernel.run` on host tensors (the interpreter) and is compared against a reference written
in plain Lean without the kernel language (the same launches on device tensors, compared bit for bit with the
host, are tested in NumLeanOpenCL; the sizes here are small, because the checks run when the file is compiled):

* `laplace`: the 5-point Laplacian with zero values outside the grid; the reference repeats the operations in the
  same order, so it agrees bit for bit;
* `waveStep`: one leapfrog step of `u_tt = c² Δu` in the domain `sdf < 0` (a disk with a hole, computed in the
  kernel from the coordinates), `u = 0` outside. The test checks that after some steps the field is zero outside
  the domain, nonzero inside and bounded;
* `assembleQ1`: the stiffness matrix of `-∇·(κ∇u)` for bilinear elements on a grid of squares, with one `κ` per
  element, as 9 stencil entries per node. Every work item gathers the (at most 4) elements around its node. The
  reference is the textbook loop over elements that scatters each 4x4 element matrix; its order of additions
  differs, so it is compared within rounding, together with the symmetry and the zero row sums of the matrix.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.PDE

open NumLean.KernelLang NumLean NumLean.Tests.KernelLang

/-- The 5-point Laplacian on a grid of width `w` (row-major), values outside the grid are `0`; `ih2 = 1/h²`. -/
def laplace : ElemKernel .real := kernel% (w : int) (ih2 : real) [u] =>
  let ix := gid % w
  let l := select(ix > 0, u[gid - 1], 0.0)
  let r := select(ix < w - 1, u[gid + 1], 0.0)
  -- a load above the first or below the last row is out of bounds and gives 0
  return (l + r + u[gid - w] + u[gid + w] - 4.0 * u[gid]) * ih2

/-- One leapfrog step of the wave equation on `[-1, 1]²` (`w` nodes per row, spacing `h`), in the domain
`sdf < 0`: the disk of radius 0.9 without the disk of radius 0.25 around `(0.3, -0.2)`; `u = 0` outside.
`u` is the current field, `up` the previous one, `c2dt2 = c² dt²`. -/
def waveStep : ElemKernel .real := kernel% (w : int) (h c2dt2 : real) [u, up] =>
  let ix := gid % w
  let iy := gid / w
  let x := real(ix) * h - 1.0
  let y := real(iy) * h - 1.0
  let outer := sqrt(x * x + y * y) - 0.9
  let hole := 0.25 - sqrt((x - 0.3) * (x - 0.3) + (y + 0.2) * (y + 0.2))
  let sdf := max(outer, hole)
  let l := select(ix > 0, u[gid - 1], 0.0)
  let r := select(ix < w - 1, u[gid + 1], 0.0)
  let lap := (l + r + u[gid - w] + u[gid + w] - 4.0 * u[gid]) / (h * h)
  return select(sdf < 0.0, 2.0 * u[gid] - up[gid] + c2dt2 * lap, 0.0)

/-- The stiffness matrix of bilinear elements on a grid of `ny × nx` nodes (squares, one coefficient per element:
`kappa` has the shape `[ny - 1, nx - 1]`). The launch has the shape `[ny, nx, 3, 3]`: the work item
`(iy, ix, sy, sx)` computes the entry that couples the node `(iy, ix)` with its neighbour at the offset
`(sy - 1, sx - 1)`. The element matrix of a square is `κ/6` times `4` on the diagonal, `-1` for two nodes on an
edge and `-2` for opposite nodes. An element outside the mesh reads as `κ = 0`: a load outside an axis is zero. -/
def assembleQ1 : ElemKernel .real := kernel% [kappa[_my, _mx]] @[iy < _ny, ix < _nx, sy < _ns, sx < _nt] =>
  let dx := sx - 1
  let dy := sy - 1
  let dist := dx * dx + dy * dy
  let entry := select(dist == 0, 4.0, select(dist == 1, -1.0, -2.0)) / 6.0
  let mut acc : real := 0
  for a in [0:2] do
    for b in [0:2] do
      -- the element in which the node has the local index (1 - a, 1 - b), and the neighbour's local index there
      let lx := 1 - a + dx
      let ly := 1 - b + dy
      if lx >= 0 && lx <= 1 && ly >= 0 && ly <= 1 then
        acc := acc + kappa[iy - 1 + b, ix - 1 + a] * entry
  return acc

/-- The same assembly with one work item per **node**, returning its whole stencil as a matrix `real[3, 3]`: the
launch has the shape `[ny, nx]` and the result is a tensor of small tensors, `(SmallTensor R h(3, 3))^[ny, nx]`.
Entry `[sy, sx]` couples the node with its neighbour at the offset `(sy - 1, sx - 1)`. -/
def assembleQ1m : ElemKernel (.mat 3 3) := kernel% [kappa[_my, _mx]] : real[3, 3] @[iy < _ny, ix < _nx] =>
  let mut A : real[3, 3] := 0
  for sy in [0:3] do
    for sx in [0:3] do
      let dx := sx - 1
      let dy := sy - 1
      let dist := dx * dx + dy * dy
      let entry := select(dist == 0, 4.0, select(dist == 1, -1.0, -2.0)) / 6.0
      let mut acc : real := 0
      for a in [0:2] do
        for b in [0:2] do
          let lx := 1 - a + dx
          let ly := 1 - b + dy
          if lx >= 0 && lx <= 1 && ly >= 0 && ly <= 1 then
            acc := acc + kappa[iy - 1 + b, ix - 1 + a] * entry
      A[sy, sx] := acc
  return A

/-! ### References in plain Lean -/

section

variable {R Rs : Type} [ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- Element `i` of `u`, `0` outside. -/
def getZ {n : Nat} (u : R^[n]) (i : Int) : R :=
  if h : 0 ≤ i ∧ i.toNat < n then u[(⟨i.toNat, h.2⟩ : Fin n)] else 0

/-- `laplace` in plain Lean, with the operations in the kernel's order, in any model `R`.
`laplaceT_eq_laplaceRef` (`PDETheorems.lean`) proves that the kernel computes exactly this. -/
def laplaceRef {n : Nat} (w : Nat) (ih2 : R) (u : R^[n]) : R^[n] :=
  Tensor.ofFn fun (g : Fin n) =>
    let i : Int := g.val
    let ix := g.val % w
    let l := if 0 < ix then getZ u (i - 1) else 0.0
    let r := if ix + 1 < w then getZ u (i + 1) else 0.0
    (l + r + getZ u (i - w) + getZ u (i + w) - 4.0 * getZ u i) * ih2

/-- The Laplacian as a function on tensors: one launch of `laplace`. -/
def laplaceT [KernelOps R] {n : Nat} (w : Nat) (ih2 : R) (u : R^[n]) : R^[n] :=
  laplace.run ((w : Int), (ih2, ())) (↑u, ()) (Fin n)

end

/-- The signed distance of `waveStep` at the node `(ix, iy)`, in `Float64`. -/
def sdfRef (h : Float) (ix iy : Nat) : Float :=
  let x := ix.toFloat * h - 1.0
  let y := iy.toFloat * h - 1.0
  max (Float.sqrt (x * x + y * y) - 0.9) (0.25 - Float.sqrt ((x - 0.3) * (x - 0.3) + (y + 0.2) * (y + 0.2)))

section

variable {R Rs : Type} [ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- The local nodes of a square: `(0,0)`, `(1,0)`, `(1,1)`, `(0,1)`. -/
def loc : Nat → Nat × Nat
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | _ => (0, 1)

/-- Six times the element matrix of a unit square, for the local nodes in the order of `loc`. -/
def kref (i j : Nat) : R :=
  (#[#[4, -1, -2, -1], #[-1, 4, -1, -2], #[-2, -1, 4, -1], #[-1, -2, -1, 4]].getD i #[]).getD j 0

/-- The textbook assembly: every element scatters its 4x4 matrix into the stencil rows of its 4 nodes. -/
def assembleArr {m : Nat} (nx ny : Nat) (kappa : R^[m]) : Array R := Id.run do
  let mut A : Array R := Array.replicate (9 * nx * ny) 0
  for ey in [0:ny - 1] do
    for ex in [0:nx - 1] do
      let k := getZ kappa ((ey * (nx - 1) + ex : Nat) : Int)
      for i in [0:4] do
        for j in [0:4] do
          let node := (ey + (loc i).2) * nx + (ex + (loc i).1)
          -- the stencil slot of the offset from local node `i` to local node `j`
          let s := ((loc j).2 + 1 - (loc i).2) * 3 + ((loc j).1 + 1 - (loc i).1)
          A := A.modify (9 * node + s) (· + k * (kref i j / 6.0))
  return A

/-- The scatter assembly as a tensor, in any model `R`: `kappa` over the elements `[ny - 1, nx - 1]`, the result
over `[ny, nx, 3, 3]`. Over `ℝ` the kernel `assembleQ1` computes exactly this (`assembleT_eq_assembleRef`,
`PDETheorems.lean`); over the floats the two differ by rounding, because the additions come in another order. -/
def assembleRef (nx ny : Nat) (kappa : R^[ny - 1, nx - 1]) : R^[ny, nx, 3, 3] :=
  Tensor.ofFn fun j => (assembleArr nx ny (flatT kappa)).getD (IndexType.toFin j).val 0

/-- The assembly as a function on tensors: one launch of `assembleQ1` over `[ny, nx, 3, 3]`. -/
def assembleT [KernelOps R] (nx ny : Nat) (kappa : R^[ny - 1, nx - 1]) : R^[ny, nx, 3, 3] :=
  assembleQ1.run () (↑kappa, ()) _

/-- The assembly with a matrix per node as a function on tensors: one launch of `assembleQ1m` over `[ny, nx]`. -/
def assembleMT [KernelOps R] (nx ny : Nat) (kappa : R^[ny - 1, nx - 1]) :
    Tensor (NumLean.SmallTensor R h(3, 3)) (Fin ny × Fin nx) :=
  assembleQ1m.runArr () (↑kappa, ()) _

end

/-- A kernel over three axes that reads one neighbour along each: the launch has three device dimensions, and a
wrong index along any axis, or a wrong order of the axes, changes the result. -/
def shift3 : ElemKernel .real := kernel% [u[_mz, _my, _mx]] @[iz < _nz, iy < _ny, ix < _nx] =>
  return u[iz, iy, ix - 1] * 2.0 + u[iz - 1, iy, ix] * 3.0 + u[iz, iy + 1, ix] * 5.0

/-- The fused multiply-add primitive (`Lib/Prim.lean`): NumLean's `ROps.fma`. -/
def fmaK : ElemKernel .real := kernel% [x] => return fma(x[gid], x[gid] + 0.3, 0.7 - x[gid])

/-! ### The tests on host tensors -/

def hostT (a : Array Float32) : Float32^[a.size] := Tensor.ofFn fun i => a[i]
def arr {n : Nat} (x : Float32^[n]) : Array Float32 := x.data.toArray

def field (n : Nat) : Array Float32 :=
  Array.ofFn fun (i : Fin n) => f32 i.val

/-- `laplace` on a `w x hgt` grid: the entries where the launch differs from the plain Lean reference. -/
def laplaceMism (w hgt : Nat) : Nat :=
  let n := w * hgt
  let u := field n
  let ih2 : Float32 := 64.0
  let params : Env Float32 laplace.sig.params := ((w : Int), (ih2, ()))
  let host : Float32^[n] := laplace.run params (↑(hostT u), ()) (Fin n)
  mism32 (arr host) (arr (laplaceRef w ih2 (hostT u)))

#guard laplaceMism 12 9 == 0
#guard laplaceMism 1 5 == 0
#guard laplaceMism 7 1 == 0

/-- `steps` leapfrog steps on a `w x w` grid on host tensors: the nodes inside the domain, the nodes outside, the
nodes outside with a nonzero value, the nodes inside that moved, and the largest absolute value. -/
def waveCheck (w steps : Nat) : Nat × Nat × Nat × Nat × Float32 := Id.run do
  let n := w * w
  let h : Float32 := 2.0 / Float32.ofNat (w - 1)
  -- c dt / h = 0.5 (stable)
  let c2dt2 : Float32 := 0.25 * h * h
  let params : Env Float32 waveStep.sig.params := ((w : Int), (h, (c2dt2, ())))
  -- a bump inside the domain, at rest
  let u0 : Array Float32 := Array.ofFn fun (g : Fin n) =>
    let x := Float32.ofNat (g.val % w) * h - 1.0
    let y := Float32.ofNat (g.val / w) * h - 1.0
    let r2 := (x + 0.4) * (x + 0.4) + (y - 0.3) * (y - 0.3)
    if sdfRef h.toFloat (g.val % w) (g.val / w) < 0 then Float32.exp (-60.0 * r2) else 0
  let mut hu : Float32^[n] := Tensor.ofFn fun i => u0[i.val]!
  let mut hp := hu
  for _ in [0:steps] do
    let next : Float32^[n] := waveStep.run params (↑hu, ↑hp, ()) (Fin n)
    hp := hu
    hu := next
  let d := arr hu
  -- the boundary condition and a sanity check of the solution
  let mut outside := 0
  let mut inside := 0
  let mut nonzeroOutside := 0
  let mut maxAbs : Float32 := 0
  let mut moved := 0
  for g in [0:n] do
    let v := d[g]!
    maxAbs := max maxAbs v.abs
    if sdfRef h.toFloat (g % w) (g / w) < -1e-6 then
      inside := inside + 1
      if v != 0 then moved := moved + 1
    else if sdfRef h.toFloat (g % w) (g / w) > 1e-6 then
      outside := outside + 1
      if v != 0 then nonzeroOutside := nonzeroOutside + 1
  return (inside, outside, nonzeroOutside, moved, maxAbs)

-- the domain is not trivial, `u = 0` outside, most interior nodes moved, the field is bounded
#guard
  let (inside, outside, nonzeroOutside, moved, maxAbs) := waveCheck 33 40
  outside > 0 && inside > 0 && nonzeroOutside == 0 && 2 * moved > inside && maxAbs ≤ 1.5 && maxAbs > 0.01

/-- The Q1 assembly on `nx x ny` nodes on host tensors: the entries where the kernel with a matrix per node
differs from the kernel with an entry per work item, the largest difference from the scatter assembly, the entries
that couple a node with a node outside the mesh, the largest row sum and the largest asymmetry. -/
def assembleCheck (nx ny : Nat) : Nat × Float32 × Nat × Float32 × Float32 := Id.run do
  let kappa : Float32^[ny - 1, nx - 1] :=
    Tensor.ofFn fun e => 0.5 + Float32.ofNat (((e.1.val * (nx - 1) + e.2.val) * 37 + 5) % 17) * 0.125
  let n := 9 * nx * ny
  let host : Float32^[ny, nx, 3, 3] := assembleT nx ny kappa
  let A := host.data.toArray
  -- one work item per node with a `real[3, 3]` result: the same storage, entry by entry
  let hm : Tensor (NumLean.SmallTensor Float32 h(3, 3)) (Fin ny × Fin nx) := assembleMT nx ny kappa
  -- against the scatter assembly (another order of additions)
  let R := (assembleRef nx ny kappa).data.toArray
  let mut worst : Float32 := 0
  for i in [0:n] do
    worst := max worst (A[i]! - R[i]!).abs
  -- zero row sums (constants are in the kernel of the operator) and symmetry
  let mut rowWorst : Float32 := 0
  let mut symWorst : Float32 := 0
  let mut outsideEntries := 0
  for node in [0:nx * ny] do
    let mut row : Float32 := 0
    for s in [0:9] do
      row := row + A[9 * node + s]!
      let jx : Int := (node % nx : Nat) + (s % 3 : Nat) - 1
      let jy : Int := (node / nx : Nat) + (s / 3 : Nat) - 1
      if 0 ≤ jx ∧ jx < nx ∧ 0 ≤ jy ∧ jy < ny then
        let other := jy.toNat * nx + jx.toNat
        symWorst := max symWorst (A[9 * node + s]! - A[9 * other + (8 - s)]!).abs
      else if A[9 * node + s]! != 0 then
        outsideEntries := outsideEntries + 1
    rowWorst := max rowWorst row.abs
  return (mism32 hm.data.toArray A, worst, outsideEntries, rowWorst, symWorst)

#guard
  let (mm, worst, outsideEntries, rowWorst, symWorst) := assembleCheck 9 6
  mm == 0 && worst ≤ 1e-5 && outsideEntries == 0 && rowWorst ≤ 1e-5 && symWorst == 0
#guard
  let (mm, worst, outsideEntries, rowWorst, symWorst) := assembleCheck 2 2
  mm == 0 && worst ≤ 1e-5 && outsideEntries == 0 && rowWorst ≤ 1e-5 && symWorst == 0

/-- A kernel over the three axes `nz x ny x nx` on host tensors: the entries that differ from the reference. -/
def shift3Mism (nz ny nx : Nat) : Nat :=
  let u : Float32^[nz, ny, nx] := Tensor.ofFn fun i =>
    Float32.ofNat (((i.1.val * ny + i.2.1.val) * nx + i.2.2.val) * 37 % 101) * 0.25 - 12
  let host : Float32^[nz, ny, nx] := shift3.run () (↑u, ()) _
  -- the reference, entry by entry
  let U := u.data.toArray
  let getU (z y x : Int) : Float32 :=
    if 0 ≤ z ∧ z < nz ∧ 0 ≤ y ∧ y < ny ∧ 0 ≤ x ∧ x < nx then U[((z * ny + y) * nx + x).toNat]! else 0
  let ref : Array Float32 := Array.ofFn fun (p : Fin (nz * ny * nx)) =>
    let (z, y, x) : Int × Int × Int := ((p.val / (ny * nx) : Nat), (p.val / nx % ny : Nat), (p.val % nx : Nat))
    getU z y (x - 1) * 2.0 + getU (z - 1) y x * 3.0 + getU z (y + 1) x * 5.0
  mism32 host.data.toArray ref

#guard shift3Mism 3 5 9 == 0
#guard shift3Mism 4 4 4 == 0
#guard shift3Mism 1 1 7 == 0

-- `fma` rounds once: the interpreter gives the bits of Lean's `Float32.fma`, and on the inputs of the test these
-- differ from the product followed by the sum
#guard
  let n := 200
  let u := field n
  let host : Float32^[n] := fmaK.run () (↑(hostT u), ()) (Fin n)
  let fused : Array Float32 := u.map fun x => Float32.fma x (x + 0.3) (0.7 - x)
  let twice : Array Float32 := u.map fun x => x * (x + 0.3) + (0.7 - x)
  mism32 (arr host) fused == 0 && mism32 twice fused != 0

end NumLean.Tests.KernelLang.PDE
