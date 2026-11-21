module

public import NumLean.Kernel.Machine.BoundLemmas
public meta import NumLean.Kernel.Machine.BoundLemmas
public import NumLean.Kernel.Lib.Blas
public meta import NumLean.Kernel.Lib.Blas
public import NumLean.Kernel.Lib.Gemm
public meta import NumLean.Kernel.Lib.Gemm
public import NumLean.Kernel.Lib.Gemv
public meta import NumLean.Kernel.Lib.Gemv
public import NumLean.Kernel.Lib.GemmBatch
public meta import NumLean.Kernel.Lib.GemmBatch
public import NumLean.Kernel.Lib.Gather
public meta import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.GerN
public meta import NumLean.Kernel.Lib.GerN
public import NumLean.Kernel.Lib.Reduce
public meta import NumLean.Kernel.Lib.Reduce
public import NumLean.Kernel.Lib.ReduceN
public meta import NumLean.Kernel.Lib.ReduceN
public import NumLean.Kernel.Lib.ScatterN
public meta import NumLean.Kernel.Lib.ScatterN
public import NumLean.Kernel.Lib.Slice
public meta import NumLean.Kernel.Lib.Slice
public import NumLean.Kernel.Lib.Update
public meta import NumLean.Kernel.Lib.Update
public import NumLean.Kernel.Lib.UpdateN
public meta import NumLean.Kernel.Lib.UpdateN

/-!
# The bound of a kernel: the kernels of `Lib/` and the test of a launch

Checks of `Kernel.bound` and `Kernel.width` (`NumLean/Kernel/Machine/Bound.lean`), by evaluation:

* every kernel of `Lib/` has a polynomial: the per-element kernels and the store kernels through `toKernel`, the
  work-group programs as they are;
* a kernel that counts in a loop has none, and one that remembers a loop variable has one;
* `Kernel.width` gives 32-bit integers for a small launch, 64-bit ones for a launch whose indices pass `2 ^ 31`,
  and nothing for one whose indices pass `2 ^ 63`;
* the range of a buffer of integers decides the width of a kernel that loads its indices from it;
* the index of a group along the first axis is bounded by the extent of that axis, not by the number of groups.

The launches are described by their numbers only (`BufView`s with a size and no data): the test of a launch
reads nothing else.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.MachineBound

open NumLean NumLean.KernelLang

/-! ### Every kernel of `Lib/` has a polynomial -/

#guard vecMat.toKernel.bound.isSome
#guard outerK.toKernel.bound.isSome
#guard axpyK.toKernel.bound.isSome
#guard addK.toKernel.bound.isSome
#guard subK.toKernel.bound.isSome
#guard negK.toKernel.bound.isSome
#guard scalK.toKernel.bound.isSome
#guard gemv.toKernel.bound.isSome
#guard gemmBatch.toKernel.bound.isSome
#guard sliceK.toKernel.bound.isSome
#guard (List.range 5).all fun r => (gatherN r).toKernel.bound.isSome

#guard axpyS.toKernel.bound.isSome
#guard scalS.toKernel.bound.isSome
#guard mulS.toKernel.bound.isSome
#guard axpySelfS.toKernel.bound.isSome
#guard gemvS.toKernel.bound.isSome
#guard gerS.toKernel.bound.isSome
#guard placeS.toKernel.bound.isSome
#guard (List.range 5).all fun r => (axpyN r).toKernel.bound.isSome
#guard (List.range 5).all fun r => (gerN r).toKernel.bound.isSome
#guard (List.range 5).all fun r => (scatterN r).toKernel.bound.isSome
#guard (List.range 5).all fun r => (scatterAddN r).toKernel.bound.isSome

#guard (sumLanes 4).bound.isSome
#guard (dotLanes 4).bound.isSome
#guard (sumLanesN 4 2).bound.isSome
#guard (gemmTiled 16).bound.isSome
#guard (gemmReg 4 4 2 2 4).bound.isSome
#guard (gemmReg 4 4 2 2 4 (v := 2)).bound.isSome

/-! ### A counter has no bound; a remembered index has one -/

/-- A kernel of one step with one private `int`, for the two programs below. -/
def oneStep (s : Stmt (wsig { params := [.int], bufs := [], outs := [.real] } [] 0) [.int]) : Kernel where
  sig := { params := [.int], bufs := [], outs := [.real] }
  shared := []
  ssize := []
  laxes := []
  body := .letMut (.litInt 0) (.step s)

/-- `for i in [0:n] do c := c + 1`: the counter `c` has no invariant. -/
def counter : Kernel :=
  oneStep (.forRange (.litInt 0) (.param (.there .here))
    (.assign (.there .here) (.ibin .add (.var (.there .here)) (.litInt 1))))

/-- `for i in [0:n] do c := i`: the variable `c` is below `n`. -/
def lastIndex : Kernel :=
  oneStep (.forRange (.litInt 0) (.param (.there .here)) (.assign (.there .here) (.var .here)))

#guard counter.bound.isNone
#guard lastIndex.bound.isSome

/-! ### The test of a launch -/

/-- A buffer of `n` reals, as the test of a launch sees it: its size. -/
def rbuf (n : Nat) : BufView Float32 .real := { size := n, get := fun _ => 0 }

/-- The width of a launch of `gemv` (`y[i] = Σ_k A[i K + k] x[k]`) with `m` rows and `K` columns. -/
def gemvWidth (m K : Nat) : Option IntW :=
  gemv.toKernel.width (R := Float32) ((K : Int), ()) (rbuf (m * K), rbuf K, ()) [m] [m] []

#guard gemvWidth 1000 1000 = some .i32
#guard gemvWidth 30000 30000 = some .i32
-- `m K` passes `2 ^ 31`
#guard gemvWidth 50000 50000 = some .i64
#guard gemvWidth (2 ^ 32) (2 ^ 32) = none

/-- The width of a launch of the tiled product of an `I × K` and a `K × J` matrix, with tiles of 16. -/
def gemmWidth (I J K : Nat) : Option IntW :=
  (gemmTiled 16).width (R := Float32) ((I : Int), (J : Int), (K : Int), ())
    (rbuf (I * K), rbuf (K * J), ()) [(I + 15) / 16, (J + 15) / 16] [I * J] []

#guard gemmWidth 4096 4096 4096 = some .i32
-- the index of a group along the first axis is bounded by the extent of the axis: `8192 ^ 2` entries fit
#guard gemmWidth 8192 8192 8192 = some .i32
#guard gemmWidth 65536 65536 65536 = some .i64

/-! ### The range of a buffer of integers -/

/-- `y[i] = x[idx[i]]`: the index is loaded from a buffer of integers. -/
def gatherIdx : ElemKernel .real where
  sig := { params := [], bufs := [.int, .real] }
  body := .ret (.load (.there .here) (.ibin .mul (.litInt 4) (.load .here .gid)))

/-- A buffer of `n` integers, as the test of a launch sees it. -/
def ibuf (n : Nat) : BufView Float32 .int := { size := n, get := fun _ => 0 }

/-- The width of a launch of `gatherIdx` over `n` items, with indices of magnitude at most `mag`. -/
def gatherWidth (n mag : Nat) : Option IntW :=
  gatherIdx.toKernel.width (R := Float32) () (ibuf n, rbuf (4 * mag + 4), ()) [n] [n] [mag]

#guard gatherIdx.toKernel.bound.isSome
-- indices proved to be below `10 ^ 6`: 32-bit integers
#guard gatherWidth 1000 (10 ^ 6) = some .i32
-- only the range of a 32-bit storage is known: `4 * idx` may pass `2 ^ 31`
#guard gatherWidth 1000 (2 ^ 31) = some .i64

/-! ### The theorems do not depend on anything unproved -/

/-- info: 'NumLean.KernelLang.Kernel.Lemmas.evalGroupW_eq_evalGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kernel.Lemmas.evalGroupW_eq_evalGroup

end NumLean.Tests.KernelLang.MachineBound
