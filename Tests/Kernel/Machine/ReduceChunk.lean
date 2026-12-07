/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.Kernel.Machine.Util
public meta import Tests.Kernel.Machine.Util
public import NumLean.Kernel.Ops.Gemv
public meta import NumLean.Kernel.Ops.Gemv
public import Tests.Kernel.Machine.InBounds
public meta import Tests.Kernel.Machine.InBounds

/-!
# The reductions for the host: the bound of the integers, and loads and stores in bounds

For the kernels of `NumLean/Kernel/Lib/Reduce/Chunk.lean` (`sumChunkN`, `dotChunkN`, `gemvChunkN`):

* **the bound of the integers** (`Kernel.bound`): every kernel has one, so a launch can choose machine integers
  and run compiled code;
* **the conditions of a launch without bounds tests** (`Kernel.boundsWhen` with lazy guards), as text, for one
  axis: the index shapes of the kernels are accepted (the counter `j < select(c, n, 0) / 16` of a loop of the
  group in `v + 16 j`, the entry of the last block under its guard, the loads of the loop for the stride `1` and of
  the general loop);
* on small launches of the kernels over one axis (any numbers, strides `1` and others), the test accepts only
  what the brute-force check of `Tests/Kernel/Machine/InBounds.lean` accepts, and on the launches of a sum of `n`
  entries it accepts exactly the launches in bounds;
* **the launches that the operations make** (`Ops.sumByChunks`, `Ops.dotByChunks`, `Ops.gemvRowsByChunks`), on tensors and NumLean
  layouts, written as the definitions of the operations write them: every one is accepted
  (`Kernel.launchInBounds` with lazy guards), for row-major layouts (one axis with the stride `1`), column-major
  layouts (as many axes as the shape has that are longer than one), sizes `0`, `1`, below, at and above the
  multiples of the `16` lanes, strided and shifted layouts of vectors.

The kernels are not run here.
-/

-- the checks below are functions of `Unit`, not constants: a constant is computed when the test program starts
set_option compiler.extract_closed false

@[expose] public section

namespace NumLean.Tests.KernelLang.MachineReduceChunk

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.KernelLang.Ops NumLean.Tests.KernelLang.MachineInBounds NumLean.Tests.KernelLang.MachineUtil

/-! ### The bound of the integers -/

#guard (List.range 5).all fun r =>
  (sumChunkN 4 r).bound.isSome && (dotChunkN 4 r).bound.isSome && (gemvChunkN 4 r).bound.isSome
#guard (sumChunkN 2 1).bound.isSome && (dotChunkN 5 2).bound.isSome && (gemvChunkN 3 1).bound.isSome

/-! ### The conditions found

Parameters of `sumChunkN lg 1`: `p0 = n`, then the integers of the layout: `p1` the row-major stride of the axis,
`p2` its extent, `p3` the offset, `p4` the stride of the layout. -/

-- every kernel has conditions, with lazy guards and without
#guard (List.range 5).all fun r =>
  [sumChunkN 4 r, dotChunkN 4 r, gemvChunkN 4 r].all fun k => (k.boundsWhen).isSome && (k.boundsWhen true).isSome

-- no axis: the one entry is at the offset `p1`
#guard conds (sumChunkN 4 0) true = some ["p0 ≥ 0", "p1 ≥ 0", "1 + p1 ≤ size0", "gaxis0_1 ≤ osize0"]

-- one axis. The loop for the stride `1` reads `x[p3 + e]` for `e < p0`: `p0 + p3 ≤ size x`; the general loop and
-- the step after the loops read `x[p3 + e p4]`: `p3 + (p0 - 1) p4 + 1 ≤ size x`. The counter `j < select(c, n, 0) / 16`
-- of a loop is followed: `v + 16 j < n`. Both hold for a layout with a stride of at least `1`
#guard conds (sumChunkN 4 1) true = some
  ["p4 ≥ 0", "p0 ≥ 0", "p3 ≥ 0", "p0 + p3 ≤ size0", "1 + p0 p4 + p3 ≤ size0 + p4", "gaxis0_1 ≤ osize0"]
#guard conds (sumChunkN 4 1) = conds (sumChunkN 4 1) true

-- two layouts over one axis (`p3`, `p4` the offset and the stride of `x`, `p5`, `p6` those of `y`): the
-- conditions of the sum for both buffers
#guard conds (dotChunkN 4 1) true = some
  ["p4 ≥ 0", "p6 ≥ 0", "p0 ≥ 0", "p3 ≥ 0", "p0 + p3 ≤ size0", "p5 ≥ 0", "p0 + p5 ≤ size1",
    "1 + p0 p4 + p3 ≤ size0 + p4", "1 + p0 p6 + p5 ≤ size1 + p6", "gaxis0_1 ≤ osize0"]

-- the rows of a matrix over one axis (`p0 = K`): `rows K + offset ≤ size A`, `K ≤ size x`, and the strided form
#guard conds (gemvChunkN 4 1) true = some
  ["p4 ≥ 0", "p0 ≥ 0", "p3 ≥ 0", "gaxis0_1 p0 + p3 ≤ size0", "p0 ≤ size1", "1 + gaxis0_1 p0 p4 + p3 ≤ size0 + p4",
    "gaxis0_1 ≤ osize0"]

/-! ### Small launches against the brute-force check -/

/-- The integers of a layout over one axis of `n` entries: the offset `off` and the stride `str`. -/
def ints1 (n : Nat) (off str : Int) : Nat → Int := fun j => ([1, (n : Int), off, str] : List Int).getD j 0

/-- `sumChunkN lg 1` over `G` groups: `n` entries at `off + e * str` of a buffer of `sx` elements, an output of
`so` elements: the test (lazy guards) and the brute-force check. -/
def sumL (lg G n : Nat) (off str : Int) (sx so : Nat) : Bool × Bool :=
  ((sumChunkN lg 1).inBounds (R := Float32) ((n : Int), Env.ints (ints1 n off str) 4) (rbuf sx, ()) [G] [so] []
      (lz := true),
    brute (sumChunkN lg 1) (R := Float32) ((n : Int), Env.ints (ints1 n off str) 4) (rbuf sx, ()) [G] [so] true)

/-- Launches of `sumChunkN 2 1` (4 lanes) with small numbers: every `n` below 11, offsets `0`, `1`, strides `1`,
`2`, `3`, buffers shorter and longer than the entries need. -/
def sumAll (_ : Unit) : List (Bool × Bool) :=
  [1, 2].flatMap fun G => (List.range 11).flatMap fun n => [0, 1].flatMap fun off => [1, 2, 3].flatMap fun str =>
    [0, 5, 9, 12, 40].map fun sx => sumL 2 G n off str sx G

#guard let l := sumAll (); l.length = 660 && sound l

/-- **A launch as `Ops.sumByChunks` makes it** for a vector: `n` entries at `off + e * str`, one group, an output of one
element, on a buffer of `sx` elements. -/
def sumReal (lg n : Nat) (off str : Int) (sx : Nat) : Bool × Bool := sumL lg 1 n off str sx 1

/-- The launches of a sum of `n < 40` entries by `4` lanes, contiguous from `0` and from `2` and with the stride
`3`, on a buffer that holds exactly the entries and on one that is an element short. -/
def sumRealAll (_ : Unit) : List (Bool × Bool) :=
  (List.range 40).flatMap fun n => [((0 : Int), (1 : Int)), (2, 1), (0, 3), (1, 3)].flatMap fun (off, str) =>
    [0, 1].map fun d => sumReal 2 n off str ((off.toNat + (n - 1) * str.toNat + 1) - d)

-- the test accepts only launches in bounds
#guard let l := sumRealAll (); l.length = 320 && sound l
-- with the buffer the entries need, every launch of at least one entry is accepted
#guard (List.range 40).all fun n => [((0 : Int), (1 : Int)), (2, 1), (0, 3), (1, 3)].all fun (off, str) =>
  n = 0 || (sumReal 2 n off str (off.toNat + (n - 1) * str.toNat + 1)).1
-- the kernel of `Ops.sumByChunks` (16 lanes): below, at and above the multiples of 16
#guard [1, 15, 16, 17, 31, 32, 33, 1000].all fun n => sumReal 4 n 0 1 n = (true, true)
#guard [1, 15, 16, 17, 31, 32, 33, 1000].all fun n => sumReal 4 n 5 1 (n + 5) = (true, true)
#guard [1, 15, 16, 17, 31, 32, 33, 1000].all fun n => sumReal 4 n 0 3 (3 * (n - 1) + 1) = (true, true)
-- a buffer that is an element short
#guard [1, 15, 16, 17, 31, 32, 33, 1000].all fun n => sumReal 4 n 0 1 (n - 1) = (false, false)
#guard [15, 16, 17, 33].all fun n => sumReal 4 n 0 3 (3 * (n - 1)) = (false, false)

/-- `dotChunkN lg 1`: `n` entries of two layouts over one axis, buffers of `sx` and `sy` elements, one group. -/
def dotL (lg n : Nat) (offx strx offy stry : Int) (sx sy : Nat) : Bool × Bool :=
  let f : Nat → Int := fun j => ([1, (n : Int), offx, strx, offy, stry] : List Int).getD j 0
  ((dotChunkN lg 1).inBounds (R := Float32) ((n : Int), Env.ints f 6) (rbuf sx, rbuf sy, ()) [1] [1] []
      (lz := true),
    brute (dotChunkN lg 1) (R := Float32) ((n : Int), Env.ints f 6) (rbuf sx, rbuf sy, ()) [1] [1] true)

/-- Launches of `dotChunkN 2 1` with small numbers. -/
def dotAll (_ : Unit) : List (Bool × Bool) :=
  (List.range 10).flatMap fun n => [1, 2].flatMap fun strx => [1, 3].flatMap fun stry =>
    [0, 6, 9, 30].flatMap fun sx => [0, 9, 30].map fun sy => dotL 2 n 0 strx 1 stry sx sy

#guard let l := dotAll (); l.length = 480 && sound l
#guard [1, 15, 16, 17, 33, 1000].all fun n => dotL 4 n 0 1 0 1 n n = (true, true)
#guard [1, 15, 16, 17, 33, 1000].all fun n => dotL 4 n 0 1 2 5 n (5 * (n - 1) + 3) = (true, true)
#guard [1, 15, 16, 17, 33].all fun n => dotL 4 n 0 1 0 1 n (n - 1) = (false, false)

/-- `gemvChunkN lg 1`: `m` rows of `K` columns of a matrix at `off + (g K + k) * str`, buffers of `sa` and `sx`
elements, an output of `so` elements. -/
def gemvL (lg m K : Nat) (off str : Int) (sa sx so : Nat) : Bool × Bool :=
  let f : Nat → Int := fun j => ([1, ((m * K : Nat) : Int), off, str] : List Int).getD j 0
  ((gemvChunkN lg 1).inBounds (R := Float32) ((K : Int), Env.ints f 4) (rbuf sa, rbuf sx, ()) [m] [so] []
      (lz := true),
    brute (gemvChunkN lg 1) (R := Float32) ((K : Int), Env.ints f 4) (rbuf sa, rbuf sx, ()) [m] [so] true)

/-- Launches of `gemvChunkN 2 1` with small numbers. -/
def gemvAll (_ : Unit) : List (Bool × Bool) :=
  [1, 2, 3].flatMap fun m => (List.range 10).flatMap fun K => [1, 2].flatMap fun str =>
    [0, 8, 18, 60].flatMap fun sa => [0, 5, 9].map fun sx => gemvL 2 m K 0 str sa sx m

#guard let l := gemvAll (); l.length = 720 && sound l
#guard [(3, 1), (3, 15), (3, 16), (3, 17), (5, 33), (40, 30)].all fun (m, K) =>
  gemvL 4 m K 0 1 (m * K) K m = (true, true)
#guard [(3, 15), (3, 16), (3, 17), (5, 33)].all fun (m, K) => gemvL 4 m K 0 1 (m * K - 1) K m = (false, false)
#guard [(3, 15), (3, 16), (3, 17), (5, 33)].all fun (m, K) => gemvL 4 m K 0 1 (m * K) (K - 1) m = (false, false)
#guard [(3, 15), (3, 16), (3, 17), (5, 33)].all fun (m, K) => gemvL 4 m K 0 1 (m * K) K (m - 1) = (false, false)

/-! ### The launches of the operations, on tensors -/

/-- The test of the launch of `Ops.sumByChunks xs xmap` (`Ops/Reduce.lean`). -/
def sumCOK {q : Rank} {shape : Shape q} {n : Nat} (xs : Float32^[n]) (xmap : Layout shape h(n)) : Bool :=
  (sumChunkN4 (Layout.dims1 xmap).length).launchInBounds
    ((shape.numel : Int), Env.ints (Layout.ints1 xmap) _) (AnyBuf.ofTensor xs, ()) [1] [1] true

/-- The test of the launch of `Ops.dotByChunks xs xmap ys ymap` (`Ops/Reduce.lean`). -/
def dotCOK {q : Rank} {shape : Shape q} {n m : Nat} (xs : Float32^[n]) (xmap : Layout shape h(n))
    (ys : Float32^[m]) (ymap : Layout shape h(m)) : Bool :=
  (dotChunkN4 (Layout.dims2 xmap ymap).length).launchInBounds
    ((shape.numel : Int), Env.ints (dotInts xmap ymap) _) (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] [1] true

/-- The test of the launch of `Ops.gemvRowsByChunks A amap x xmap zero` (`Ops/Reduce.lean`). -/
def gemvRowsCOK {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} {an xn : Nat} (A : Float32^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : Float32^[xn]) (xmap : Layout cols h(xn)) : Bool :=
  (gemvChunkN4 (Layout.dims1 amap).length).launchInBounds ((cols.numel : Int), Env.ints (Layout.ints1 amap) _)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor (Layout.gather x xmap), ())) [rows.numel] [rows.numel] true

/-- **The launch of `Ops.sumByChunks`** over a shape, through the row-major and the column-major layout. Also the number
of normalised axes of the two layouts. -/
def sumOK {q : Rank} (shape : Shape q) : Bool × Nat × Nat :=
  let xs := zeros shape.numel
  let row : Layout shape h(shape.numel) := Layout.rowMajor shape
  let col : Layout shape h(shape.numel) := Layout.colMajor shape
  (sumCOK xs row && sumCOK xs col, (Layout.dims1 row).length, (Layout.dims1 col).length)

-- vectors: one entry, below, at and above the multiples of the number of lanes
#guard sumOK h(1) = (true, 0, 0)
#guard sumOK h(7) = (true, 1, 1)
#guard sumOK h(15) = (true, 1, 1)
#guard sumOK h(16) = (true, 1, 1)
#guard sumOK h(17) = (true, 1, 1)
#guard sumOK h(32) = (true, 1, 1)
#guard sumOK h(33) = (true, 1, 1)
#guard sumOK h(1000) = (true, 1, 1)
-- matrices and tensors: the row-major layout is one axis, the column-major layout has the axes of the shape
#guard sumOK h(3, 5) = (true, 1, 2)
#guard sumOK h(30, 40) = (true, 1, 2)
#guard sumOK h(5, 3, 4) = (true, 1, 3)
#guard sumOK h(2, 3, 2, 2) = (true, 1, 4)
-- axes of extent `1` are dropped
#guard sumOK h(2, 1, 3, 1, 4) = (true, 1, 3)
#guard sumOK h(1, 1) = (true, 0, 0)

/-- The launch of `Ops.sumByChunks` for `len` entries of a vector of `n`, from `off` with the stride `inc`. -/
def sumStridedOK (n len off inc : Nat) (hb : off + len * inc ≤ n ∧ inc ≠ 0) : Bool :=
  sumCOK (zeros n) (FinHTupleMap.strided1D (len := len) off inc hb)

-- a part of a vector: contiguous from an offset (the stride `1`), and strided
#guard sumStridedOK 100 17 5 1 (by decide)
#guard sumStridedOK 100 100 0 1 (by decide)
#guard sumStridedOK 100 33 0 3 (by decide)
#guard sumStridedOK 100 16 4 6 (by decide)
#guard sumStridedOK 100 1 99 1 (by decide)

-- the test is not vacuous: a sum over one more entry than the tensor has is refused, and so is a launch into an
-- output without an element
#guard !(sumChunkN4 1).launchInBounds ((301 : Int), Env.ints (ints1 301 0 1) _) (AnyBuf.ofTensor (zeros 300), ())
  [1] [1] true
#guard !(sumChunkN4 1).launchInBounds ((300 : Int), Env.ints (ints1 300 0 1) _) (AnyBuf.ofTensor (zeros 300), ())
  [1] [0] true

/-- **The launch of `Ops.dotByChunks`** over a shape, for the row-major and the column-major layout in every
combination. Also the greatest number of normalised axes. -/
def dotOK {q : Rank} (shape : Shape q) : Bool × Nat :=
  let xs := zeros shape.numel
  let row : Layout shape h(shape.numel) := Layout.rowMajor shape
  let col : Layout shape h(shape.numel) := Layout.colMajor shape
  (dotCOK xs row xs row && dotCOK xs row xs col && dotCOK xs col xs row && dotCOK xs col xs col,
    (Layout.dims2 row col).length)

#guard dotOK h(1) = (true, 0)
#guard dotOK h(7) = (true, 1)
#guard dotOK h(16) = (true, 1)
#guard dotOK h(17) = (true, 1)
#guard dotOK h(1000) = (true, 1)
#guard dotOK h(3, 5) = (true, 2)
#guard dotOK h(30, 40) = (true, 2)
#guard dotOK h(5, 3, 4) = (true, 3)
#guard dotOK h(2, 1, 3, 1, 4) = (true, 3)

-- a contiguous part of one vector with a strided part of another
#guard dotCOK (zeros 100) (FinHTupleMap.strided1D (len := 20) 3 1 (by decide)) (zeros 70)
  (FinHTupleMap.strided1D (len := 20) 1 3 (by decide))

/-- **The launch of `Ops.gemvByChunksRef`** that reads the matrix (`Ops.gemvRowsByChunks`: a group per row, the lanes over the
columns), for the row-major and the column-major layout of the matrix and of the vector. Also the numbers of
normalised axes of the two layouts of the matrix. -/
def gemvOK {rr rc : Rank} (rows : Shape rr) (cols : Shape rc) : Bool × Nat × Nat :=
  let A := zeros (rows.prod cols).numel
  let x := zeros cols.numel
  let row : Layout (rows.prod cols) h((rows.prod cols).numel) := Layout.rowMajor _
  let col : Layout (rows.prod cols) h((rows.prod cols).numel) := Layout.colMajor _
  (gemvRowsCOK A row x (Layout.rowMajor cols) && gemvRowsCOK A col x (Layout.colMajor cols) &&
      gemvRowsCOK A row x (Layout.colMajor cols) && gemvRowsCOK A col x (Layout.rowMajor cols),
    (Layout.dims1 row).length, (Layout.dims1 col).length)

-- fewer columns than lanes, a multiple of the lanes, more columns than lanes, rows and columns of several axes
#guard gemvOK h(5) h(7) = (true, 1, 2)
#guard gemvOK h(5) h(16) = (true, 1, 2)
#guard gemvOK h(3) h(300) = (true, 1, 2)
#guard gemvOK h(40) h(30) = (true, 1, 2)
#guard gemvOK h(3, 4) h(5, 2) = (true, 1, 4)
#guard gemvOK h(1) h(1) = (true, 0, 0)
#guard gemvOK h(4) h(1) = (true, 1, 1)

end NumLean.Tests.KernelLang.MachineReduceChunk
