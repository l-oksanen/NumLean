module

public import NumLean
public meta import NumLean
public import Tests.Kernel.IR.Examples
public import Tests.Kernel.Run.PDE
public meta import Tests.Kernel.Run.PDE
public meta import Tests.Kernel.IR.Examples
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util

/-!
# A solver made of kernels: conjugate gradients for a Poisson problem

`-Δu = b` on a square grid with zero boundary values, solved by conjugate gradients in which **every operation is
a kernel of this library**:

* the matrix-free operator `u ↦ -Δu` is the Laplacian kernel of `NumLean.Tests.KernelLang.PDE` (per-element, a stencil);
* the updates `u += α p`, `r -= α Ap`, `p = r + β p` are the `axpy` kernel;
* the inner products are the dot product of the library (`Ops.dotByLanes`, `Ops/Reduce.lean`: the lane dot products
  of a work-group program through the layouts of the two vectors; a fixed tree).

`cg` is written once for every scalar `R` with `[KernelOps R]`. On host tensors it is interpreted; on device
tensors every step is a launch. The test checks that the solve on host tensors converged, with the residual
computed in plain Lean.

Changed from the source: the inner product was the program of group kernels `Groups.dotProgram` (`GroupKernel`
is not ported); it is the library's `Ops.dotByLanes`. The comparison with the solve on device tensors, bit for bit, is in
NumLeanOpenCL's tests; the grid here is small, because the solve runs in the interpreter when the file is
compiled.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Solver

open NumLean.KernelLang NumLean NumLean.Tests.KernelLang

section

variable {R Rs : Type} [ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

/-- The inner product of two tensors: one launch of a work-group kernel (`Ops.dotByLanes` over one group), as a
scalar. -/
def inner' {n : Nat} (x y : R^[n]) : R :=
  (Ops.dotByLanes 1 x (Tensor.Layout.rowMajor h(n)) y (Tensor.Layout.rowMajor h(n)))[(0 : Fin 1)]

/-- `-Δu` on a grid of width `w` with spacing `1` and zero values outside. -/
def applyA {n : Nat} (w : Nat) (u : R^[n]) : R^[n] :=
  PDE.laplace.run ((w : Int), ((-1 : R), ())) (↑u, ()) (Fin n)

/-- `a * x + y`. -/
def axpyT' {n : Nat} (a : R) (x y : R^[n]) : R^[n] :=
  axpy.run (a, ()) (↑x, ↑y, ()) (Fin n)

/-- `iters` steps of conjugate gradients for `-Δu = b` from `u = 0`: the iterate. -/
def cg {n : Nat} (w : Nat) (b : R^[n]) (iters : Nat) : R^[n] := Id.run do
  let mut u : R^[n] := Tensor.replicate 0
  let mut r := b
  let mut p := b
  let mut rr := inner' r r
  for _ in [0:iters] do
    let ap := applyA w p
    let alpha := rr / inner' p ap
    u := axpyT' alpha p u
    r := axpyT' (-alpha) ap r
    let rr' := inner' r r
    p := axpyT' (rr' / rr) p r
    rr := rr'
  return u

end

/-- `-Δu` in plain Lean. -/
def applyRef (w : Nat) (u : Array Float64) : Array Float64 :=
  Array.ofFn fun (g : Fin u.size) =>
    let at' (i : Int) : Float64 := if 0 ≤ i ∧ i.toNat < u.size then u[i.toNat]! else 0
    let i : Int := g.val
    let ix := g.val % w
    let l := if ix > 0 then at' (i - 1) else 0
    let r := if ix + 1 < w then at' (i + 1) else 0
    4 * u[g] - l - r - at' (i - w) - at' (i + w)

def run : IO Unit := do
  let w := 6
  let n := w * w
  let b : Float64^[n] := Tensor.ofFn fun i => 1.0 + Util.g64 3 i.val
  let iters := 30
  let uh := cg w b iters
  let hA := uh.data.toArray
  -- the solve converged: the residual in plain Lean
  let au := applyRef w hA
  let bA := b.data.toArray
  let res := (Array.zipWith (fun x y => (x - y) * (x - y)) au bA).foldl (· + ·) 0 |>.sqrt
  let nb := (bA.map fun x => x * x).foldl (· + ·) 0 |>.sqrt
  check (res ≤ 1e-9 * nb) s!"Solver: cg: relative residual {res / nb} after {iters} iterations"

#eval run

end NumLean.Tests.KernelLang.Solver
