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
# Small vectors of integers

* `ivecOps`: `ivec(a, b, c)`, components at built-time and computed indices (read and written), and componentwise
  `+ - *`, against the same computation on Lean integers.
* `laplaceExt d`: the Laplacian on a grid with `d` axes of **different extents**, one definition for every `d`.
  The extents are read from the tensor (`extent(u, a)`) into an `int[d]`, and the multi-index of the work item is
  computed axis by axis in a staged loop. Run on a `7 x 12` and on a `4 x 5 x 6` grid, against a reference in
  plain Lean, bit for bit.
* `coords d`: the multi-index of every work item, as a `real[d]`.

Each runs in the interpreter on host tensors against the references. The same on device tensors, and the 32-bit
integer width of the launches, are tested in NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.IntVectors

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- A tour of the operations. -/
def ivecOps : ElemKernel .real := kernel% =>
  let p : int[3] := ivec(gid, gid * 2, 7)
  let mut q : int[3] := p + ivec(1, 1, 1)
  q[gid % 3] := 100
  let k := q[(gid + 1) % 3]
  let r := p * q
  let s := q - p
  q[1] := q[1] + 5
  return real(q[0] + q[1] + q[2] + k + r[2] - s[1] + q[5] + q[gid - 7])

def ivecRef (i : Nat) : Float :=
  let g : Int := i
  let p : Array Int := #[g, g * 2, 7]
  let q0 : Array Int := #[g + 1, g * 2 + 1, 8]
  let q : Array Int := q0.set! (i % 3) 100
  let k := q[(i + 1) % 3]!
  let r2 := p[2]! * q[2]!
  let s1 := q[1]! - p[1]!
  let q := q.set! 1 (q[1]! + 5)
  -- `q[5]` is out of bounds: 0; `q[gid - 7]` is a component only for `7 ≤ gid < 10`
  let extra : Int := if 7 ≤ i ∧ i < 10 then q[i - 7]! else 0
  Float.ofInt (q[0]! + q[1]! + q[2]! + k + r2 - s1 + extra)

/-- The Laplacian on a grid with `d` axes whose extents are those of the tensor `u`, zero outside. -/
def laplaceExt (d : Nat) : ElemKernel .real := kernel% (ih2 : real) [u] =>
  let mut ext : int[d] := 0
  for% a in [0:d] do
    ext[a] := extent(u, a)
  let mut stride := len(u)
  let mut rem := gid
  let mut acc : real := 0
  for% a in [0:d] do
    -- the stride of axis `a`, and the index of the work item along it
    stride := stride / ext[a]
    let i := rem / stride
    rem := rem % stride
    let lo := select(i > 0, u[gid - stride], 0.0)
    let hi := select(i < ext[a] - 1, u[gid + stride], 0.0)
    acc := acc + (lo + hi - 2.0 * u[gid])
  return acc * ih2

/-- The multi-index of the work item of a launch with `d` axes, as reals. -/
def coords (d : Nat) : ElemKernel (.vec d) := kernel% : real[d] =>
  let mut idx : int[d] := 0
  let mut stride := 1
  for% a in [0:d] do
    stride := stride * oextent(a)
  let mut rem := gid
  for% a in [0:d] do
    stride := stride / oextent(a)
    idx[a] := rem / stride
    rem := rem % stride
  let mut out : real[d] := 0
  for% a in [0:d] do
    out[a] := real(idx[a])
  return out

/-- `laplaceExt` in plain Lean, with the operations in the kernel's order. -/
def laplaceExtRef (ext : List Nat) (ih2 : Float) (u : Array Float) : Array Float :=
  Array.ofFn fun (g : Fin u.size) => Id.run do
    let mut stride := u.size
    let mut rem := g.val
    let mut acc : Float := 0
    for e in ext do
      stride := stride / e
      let i := rem / stride
      rem := rem % stride
      let lo := if i > 0 then u[g.val - stride]! else 0
      let hi := if i + 1 < e then u[g.val + stride]! else 0
      acc := acc + (lo + hi - 2.0 * u[g.val]!)
    return acc * ih2

-- `ivec`, components (built-time and computed, read and written), `+ - *`: host = Lean integers
#guard mism64 (host64 ivecOps () () 40) (Array.ofFn fun (i : Fin 40) => ivecRef i.val) == 0

-- a grid with two axes of different extents: host = plain Lean reference, bit for bit
#guard
  let (ny, nx) := (7, 12)
  let u2 : Float64^[ny, nx] := Tensor.ofFn fun ij => Util.g64 3 (ij.1.val * nx + ij.2.val)
  let params : Env Float64 (laplaceExt 2).sig.params := ((16.0 : Float64), ())
  let h2 : Float64^[ny, nx] := (laplaceExt 2).run params (↑u2, ()) _
  mism64 h2.data.toArray (laplaceExtRef [ny, nx] 16.0 u2.data.toArray) == 0

-- three axes
#guard
  let (na, nb, nc) := (4, 5, 6)
  let u3 : Float64^[na, nb, nc] := Tensor.ofFn fun ijk =>
    Util.g64 8 ((ijk.1.val * nb + ijk.2.1.val) * nc + ijk.2.2.val)
  let params : Env Float64 (laplaceExt 3).sig.params := ((16.0 : Float64), ())
  let h3 : Float64^[na, nb, nc] := (laplaceExt 3).run params (↑u3, ()) _
  mism64 h3.data.toArray (laplaceExtRef [na, nb, nc] 16.0 u3.data.toArray) == 0

-- the multi-index of every work item of a 4x5x6 launch, as `real[3]`
#guard
  let (na, nb, nc) := (4, 5, 6)
  let c3 : Tensor (SmallTensor Float64 h(3)) (Fin na × Fin nb × Fin nc) := (coords 3).runArr () () _
  let r3 : Array Float64 := Array.ofFn fun (k : Fin (na * nb * nc * 3)) =>
    let g := k.val / 3
    let idx := #[g / (nb * nc), (g / nc) % nb, g % nc]
    idx[k.val % 3]!.toFloat
  mism64 c3.data.toArray r3 == 0

end NumLean.Tests.KernelLang.IntVectors
