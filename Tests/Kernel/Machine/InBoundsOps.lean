module

public import Tests.Kernel.Machine.Util
public meta import Tests.Kernel.Machine.Util
public import NumLean.Kernel.Machine.InBounds
public meta import NumLean.Kernel.Machine.InBounds
public import NumLean.Kernel.Ops.Reduce
public meta import NumLean.Kernel.Ops.Reduce
public import NumLean.Kernel.Ops.Gemv
public meta import NumLean.Kernel.Ops.Gemv
public import NumLean.Scalar.Float32
public meta import NumLean.Scalar.Float32

/-!
# Loads and stores in bounds: the launches of the reductions of `Ops/`, on tensors

The operations `Ops.sumR`, `Ops.dotR` and `Ops.gemvR` (`NumLean/Kernel/Ops/Reduce.lean`, `Ops/Gemv.lean`) launch
the lane kernels `sumLanesN8`, `dotLanesN8`, `gemvLanesN8` and `sumLanes8`. Here **the test of each of these
launches** (`Kernel.launchInBounds` with lazy guards, `NumLean/Kernel/Machine/InBounds.lean`) is evaluated on
tensors and NumLean layouts, with the kernel, the parameters, the inputs and the grid written as the definition
of the operation writes them (`Ops.sumPartialsR`, `sumPartials`, `Ops.dotPartialsR`, `dotPartials`,
`Ops.gemvRows`): every one is accepted, so the code generated for it may run without bounds tests.

* row-major layouts (contiguous: one axis after the normalisation) and column-major layouts (strided: as many
  axes as the shape has that are longer than one);
* numbers of entries below, between and at multiples of the number of lanes (`256` per group), over one and
  three groups;
* shapes with an axis of extent `1`.

The kernels are not run here; that the conditions are sound is the theorem
(`Kernel.Lemmas.guardedLoadsInBounds_of_launchInBounds`, `storesInBounds_of_launchInBounds`), and
`Tests/Kernel/Machine/InBounds.lean` compares the test with a brute-force check on small launches.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.MachineInBoundsOps

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.KernelLang.Ops NumLean.Tests.KernelLang.MachineUtil

/-- The test of the launch of `sumPartials G x zero` (`Lib/ReduceRun.lean`). -/
def sumPartialsOK (G : Nat) {n : Nat} (x : Float32^[n]) : Bool :=
  sumLanes8.launchInBounds ((n : Int), (((G * 2 ^ 8 : Nat) : Int), ())) (AnyBuf.ofTensor x, ()) [G] [G] true

/-- The test of the launch of `dotPartials G x y zero` (`Lib/ReduceRun.lean`). -/
def dotPartialsOK (G : Nat) {n : Nat} (x y : Float32^[n]) : Bool :=
  dotLanes8.launchInBounds ((n : Int), (((G * 2 ^ 8 : Nat) : Int), ())) (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))
    [G] [G] true

/-- The test of the launch of `Ops.sumPartialsR G xs xmap zero` (`Ops/Reduce.lean`). -/
def sumPartialsROK {q : Rank} {shape : Shape q} (G : Nat) {n : Nat} (xs : Float32^[n]) (xmap : Layout shape h(n)) :
    Bool :=
  (sumLanesN8 (Layout.dims1 xmap).length).launchInBounds
    ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (Layout.ints1 xmap) _)) (AnyBuf.ofTensor xs, ())
    [G] [G] true

/-- The test of the launch of `Ops.dotPartialsR G xs xmap ys ymap zero` (`Ops/Gemv.lean`). -/
def dotPartialsROK {q : Rank} {shape : Shape q} (G : Nat) {n m : Nat} (xs : Float32^[n]) (xmap : Layout shape h(n))
    (ys : Float32^[m]) (ymap : Layout shape h(m)) : Bool :=
  (dotLanesN8 (dotDims xmap ymap).length).launchInBounds
    ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (dotInts xmap ymap) _))
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [G] [G] true

/-- The test of the launch of `Ops.gemvRows A amap x xmap zero` (`Ops/Gemv.lean`). -/
def gemvRowsOK {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} {an xn : Nat} (A : Float32^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : Float32^[xn]) (xmap : Layout cols h(xn)) : Bool :=
  (gemvLanesN8 (Layout.dims1 amap).length).launchInBounds ((cols.numel : Int), Env.ints (Layout.ints1 amap) _)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor (Layout.gather x xmap), ())) [rows.numel] [rows.numel] true

/-- **The launches of `Ops.sumR G xs xmap`** over a shape, through the row-major and the column-major layout: the
partial sums of `G` groups, then the sum of the `G` partial sums by one group. Also the number of normalised axes
of the two layouts. -/
def sumROK {q : Rank} (shape : Shape q) (G : Nat) : Bool × Nat × Nat :=
  let xs := zeros shape.numel
  let row : Layout shape h(shape.numel) := Layout.rowMajor shape
  let col : Layout shape h(shape.numel) := Layout.colMajor shape
  (sumPartialsROK G xs row && sumPartialsROK G xs col && sumPartialsOK 1 (zeros G),
    (Layout.dims1 row).length, (Layout.dims1 col).length)

-- vectors: fewer entries than lanes, a number between two multiples of the number of lanes, a multiple
#guard sumROK h(7) 1 = (true, 1, 1)
#guard sumROK h(7) 3 = (true, 1, 1)
#guard sumROK h(300) 1 = (true, 1, 1)
#guard sumROK h(1000) 3 = (true, 1, 1)
#guard sumROK h(768) 3 = (true, 1, 1)
-- matrices and tensors: the row-major layout is one axis, the column-major layout has the axes of the shape
#guard sumROK h(3, 5) 1 = (true, 1, 2)
#guard sumROK h(30, 40) 3 = (true, 1, 2)
#guard sumROK h(5, 3, 4) 1 = (true, 1, 3)
#guard sumROK h(5, 3, 4) 3 = (true, 1, 3)
#guard sumROK h(2, 3, 2, 2) 3 = (true, 1, 4)
-- axes of extent `1` are dropped
#guard sumROK h(2, 1, 3, 1, 4) 3 = (true, 1, 3)
#guard sumROK h(1, 1) 1 = (true, 0, 0)

-- the test is not vacuous: the launch of a sum over one more entry than the tensor has is refused, and so is a
-- launch into fewer partial sums than groups
#guard !sumLanes8.launchInBounds ((301 : Int), (((1 * 2 ^ 8 : Nat) : Int), ())) (AnyBuf.ofTensor (zeros 300), ())
  [1] [1] true
#guard !sumLanes8.launchInBounds ((300 : Int), (((3 * 2 ^ 8 : Nat) : Int), ())) (AnyBuf.ofTensor (zeros 300), ())
  [3] [2] true

/-- **The launches of `Ops.dotR G xs xmap ys ymap`** over a shape, for the row-major and the column-major layout
in every combination, and of `dotT` (`dotPartials`, then the sum of the partial products). Also the greatest
number of normalised axes. -/
def dotROK {q : Rank} (shape : Shape q) (G : Nat) : Bool × Nat :=
  let xs := zeros shape.numel
  let row : Layout shape h(shape.numel) := Layout.rowMajor shape
  let col : Layout shape h(shape.numel) := Layout.colMajor shape
  (dotPartialsROK G xs row xs row && dotPartialsROK G xs row xs col && dotPartialsROK G xs col xs row &&
      dotPartialsROK G xs col xs col && dotPartialsOK G xs xs && sumPartialsOK 1 (zeros G),
    (dotDims row col).length)

#guard dotROK h(7) 1 = (true, 1)
#guard dotROK h(1000) 3 = (true, 1)
#guard dotROK h(3, 5) 1 = (true, 2)
#guard dotROK h(30, 40) 3 = (true, 2)
#guard dotROK h(5, 3, 4) 3 = (true, 3)
#guard dotROK h(2, 1, 3, 1, 4) 1 = (true, 3)

/-- **The launch of `Ops.gemvR`** that reads the matrix (`Ops.gemvRows`: a group per row, the lanes over the
columns), for the row-major and the column-major layout of the matrix and of the vector. Also the numbers of
normalised axes of the two layouts of the matrix. -/
def gemvROK {rr rc : Rank} (rows : Shape rr) (cols : Shape rc) : Bool × Nat × Nat :=
  let A := zeros (rows.prod cols).numel
  let x := zeros cols.numel
  let row : Layout (rows.prod cols) h((rows.prod cols).numel) := Layout.rowMajor _
  let col : Layout (rows.prod cols) h((rows.prod cols).numel) := Layout.colMajor _
  (gemvRowsOK A row x (Layout.rowMajor cols) && gemvRowsOK A col x (Layout.colMajor cols) &&
      gemvRowsOK A row x (Layout.colMajor cols) && gemvRowsOK A col x (Layout.rowMajor cols),
    (Layout.dims1 row).length, (Layout.dims1 col).length)

-- fewer columns than lanes, more columns than lanes (not a multiple), rows and columns of several axes
#guard gemvROK h(5) h(7) = (true, 1, 2)
#guard gemvROK h(3) h(300) = (true, 1, 2)
#guard gemvROK h(40) h(30) = (true, 1, 2)
#guard gemvROK h(3, 4) h(5, 2) = (true, 1, 4)
#guard gemvROK h(1) h(1) = (true, 0, 0)
#guard gemvROK h(4) h(1) = (true, 1, 1)

end NumLean.Tests.KernelLang.MachineInBoundsOps
