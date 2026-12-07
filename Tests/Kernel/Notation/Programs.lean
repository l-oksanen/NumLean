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
# The header and the loops of the program form of `kernel%`

The program form (`kernel% … -> [outputs] … items … => …`) takes the buffer declarations of the per-element form:
typed buffers (`col : int`), relations (`back : rel[s]`, two buffers of integers) and the axes of an input
(`x[my, mx]`), and the loops over a relation and over a point of a grid inside a step.

* `spmvP`: a sparse matrix in CSR form times a vector, with the loop bounds and the columns read from buffers of
  integers;
* `gatherP`: a gather through a relation in the header, `for p@(e, a) in back[gid] do …`;
* `shiftP`: a grid loop over an input with two axes, in a launch with two axes of groups;
* `dimsP`: the extents of an input in the bound of a loop of the group (a uniform expression).

Each is run by the interpreter (`Kernel.evalTensor`) on host tensors against the same computation in plain Lean.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Programs

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- `y = A x` for `A` in CSR form, as a program with stores. -/
def spmvP : Kernel := kernel% [rowptr : int, col : int, val, x] -> [y] items 1 =>
  let mut acc : real := 0
  for k in [rowptr[gid] : rowptr[gid + 1]] do
    acc := acc + val[k] * x[col[k]]
  y[gid] := acc

/-- A gather through a relation with rows of `s` slots: the work item `i` adds the entries `w[e * s + a]` of the
slot buffer for the pairs `(e, a)` of its row, weighted by the slot. -/
def gatherP (s : Nat) : Kernel := kernel% [w, back : rel[s]] -> [y] items 1 =>
  let mut acc : real := 0
  for p@(_e, a) in back[gid] do
    acc := acc + w[p] * real(a + 1)
  y[gid] := acc

/-- The same loop without a name for the item. -/
def gatherP' (s : Nat) : Kernel := kernel% [w, back : rel[s]] -> [y] items 1 =>
  let mut acc : real := 0
  for (e, a) in back[gid] do
    acc := acc + w[e * ↑(s) + a] * real(a + 1)
  y[gid] := acc

/-- A shifted copy of a grid: the node `(iy, ix)` reads the node `(iy + dy, ix + dx)` of `x` when it exists. -/
def shiftP : Kernel := kernel% (dy dx : int) [x[my, mx]] -> [y] items [ty < 1, tx < 1] groups [iy, ix] =>
  let mut v : real := 0
  for (jy, jx) in grid[my, mx](iy + dy, ix + dx) do
    v := x[jy, jx]
  y[gid] := v + real(ty + tx)

/-- The extents of an input in a loop of the group: the sum of the column `gid` of `x`. -/
def dimsP : Kernel := kernel% [x[my, mx]] -> [y] shared [t[1]] items 1 =>
  let mut acc : real := 0
  for r in [0 : my] do
    t[0] := x[r, gid]
    syncgroup
    acc := acc + t[0] + real(mx) * 0.0
  y[gid] := acc

/-- The relation takes two places among the buffers: the pointer, then the items. -/
example (s : Nat) : (gatherP s).sig.bufs = [.real, .int, .int] := rfl

def run : IO Unit := do
  -- the sparse matrix of `Tests/Kernel/Run/IntBuffers.lean`
  let n := 60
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
  let y : Float64^[n] := spmvP.evalTensor () (AnyBuf.ofInt32 rowptr, AnyBuf.ofInt32 col, ↑val, ↑x, ()) [n]
    (Util.zeros n)
  let r : Array Float64 := rows.map fun row => row.foldl (fun acc (c, v) => acc + v * x.data.toArray[c]!) 0
  check (mism64 y.data.toArray r == 0) "Programs: spmvP differs from the plain Lean reference"
  -- a relation: the row `i` lists the pairs `(e, a)` with `(e + a) % m = i`, in the order of the items
  let m := 9
  let ne := 7
  let s := 3
  let rowsR : Array (Array Nat) := Array.ofFn fun (i : Fin m) =>
    (Array.range (ne * s)).filter fun p => (p / s + 2 * (p % s)) % m == i.val
  let total := rowsR.foldl (fun acc r => acc + r.size) 0
  let ptrA : Array Int32 := (rowsR.foldl (fun (acc : Array Nat) r => acc.push (acc.back! + r.size)) #[0]).map
    fun (k : Nat) => Int32.ofNat k
  let itemsA : Array Int32 := rowsR.flatMap fun r => r.map fun p => Int32.ofNat p
  let ptr : Tensor Int32 (Fin (m + 1)) := Tensor.ofFn fun i => ptrA[i.val]!
  let items : Tensor Int32 (Fin total) := Tensor.ofFn fun i => itemsA[i.val]!
  let w : Float64^[ne * s] := Tensor.ofFn fun i => Util.g64 9 i.val
  let wa := w.data.toArray
  let refG : Array Float64 := rowsR.map fun row =>
    row.foldl (fun acc p => acc + wa[p]! * Float.ofNat (p % s + 1)) 0
  let g : Float64^[m] := (gatherP s).evalTensor () (↑w, AnyBuf.ofInt32 ptr, AnyBuf.ofInt32 items, ()) [m]
    (Util.zeros m)
  check (mism64 g.data.toArray refG == 0) "Programs: gatherP differs from the plain Lean reference"
  let g' : Float64^[m] := (gatherP' s).evalTensor () (↑w, AnyBuf.ofInt32 ptr, AnyBuf.ofInt32 items, ()) [m]
    (Util.zeros m)
  check (mism64 g'.data.toArray refG == 0) "Programs: gatherP' differs from the plain Lean reference"
  -- a grid shift: the output grid `ny x nx` reads the grid `my x mx` at the offset `(dy, dx)`
  let my := 5
  let mx := 4
  let ny := 6
  let nx := 7
  let xg : Tensor Float64 (Fin my × Fin mx) := Tensor.ofFn fun i => Util.g64 21 (i.1.val * mx + i.2.val)
  let xa := xg.data.toArray
  for (dy, dx) in [((0 : Int), (0 : Int)), (1, -2), (-1, 1), (-3, 2)] do
    let yg : Float64^[ny * nx] := shiftP.evalTensor (dy, dx, ()) (AnyBuf.ofTensor xg, ()) [ny, nx]
      (Util.zeros (ny * nx))
    let refS : Array Float64 := Array.ofFn fun (i : Fin (ny * nx)) =>
      let jy : Int := (i.val / nx : Nat) + dy
      let jx : Int := (i.val % nx : Nat) + dx
      if 0 ≤ jy ∧ jy < my ∧ 0 ≤ jx ∧ jx < mx then xa[jy.toNat * mx + jx.toNat]! else 0
    check (mism64 yg.data.toArray refS == 0) s!"Programs: shiftP differs from the plain Lean reference at ({dy}, {dx})"
  -- the extents of an input in a uniform expression
  let cs : Float64^[mx] := dimsP.evalTensor () (AnyBuf.ofTensor xg, ()) [mx] (Util.zeros mx)
  let refC : Array Float64 := Array.ofFn fun (j : Fin mx) =>
    (List.range my).foldl (fun acc r => acc + xa[r * mx + j.val]! + Float.ofNat mx * 0.0) 0
  check (mism64 cs.data.toArray refC == 0) "Programs: dimsP differs from the plain Lean reference"

#eval run

end NumLean.Tests.KernelLang.Programs
