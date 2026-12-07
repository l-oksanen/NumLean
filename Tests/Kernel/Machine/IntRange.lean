/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Machine.IntRangeLemmas
public meta import NumLean.Kernel.Machine.IntRangeLemmas
public import Tests.Kernel.Run.IntBuffers
public meta import Tests.Kernel.Run.IntBuffers

/-!
# The exact range of an index buffer decides the width of a launch

The launches of `Tests/Kernel/Run/IntBuffers.lean` (`spmv`: a sparse matrix in CSR form; `p1Mesh`: the
connectivity of a triangle mesh), with their index buffers of 32-bit integers made in two ways:

* `AnyBuf.ofInt32`: the range of the storage type, of magnitude `2 ^ 31`: `Kernel.launchWidth` gives 64-bit
  integers;
* `AnyBuf.ofInt32Ranged` (`Machine/IntRange.lean`): the exact range, by one pass: 32-bit integers.

Also: the range that the pass finds, a buffer with an element near `2 ^ 31` (64-bit integers stay), and a buffer
of 64-bit integers with small elements (32-bit integers).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.MachineIntRange

open NumLean NumLean.KernelLang NumLean.Tensor NumLean.Tests.KernelLang.IntBuffers

/-! ### The range -/

/-- The range of the elements `f 0, …, f (n - 1)` as 32-bit integers, with zero: the range of the buffer
`AnyBuf.ofInt32Ranged`. -/
def range32 (n : Nat) (f : Nat → Int) : Int × Int :=
  match AnyBuf.ofInt32Ranged (R := Float64) (Tensor.ofFn (I := Fin n) fun i => Int32.ofInt (f i.val)) with
  | .ints _ _ r _ _ => (r.lo, r.hi)

#guard range32 5 (fun i => (i : Int) + 3) == (0, 7)
#guard range32 5 (fun i => 3 - 2 * (i : Int)) == (-5, 3)
#guard range32 4 (fun i => -(i : Int) - 1) == (-4, 0)
#guard range32 0 (fun _ => 9) == (0, 0)
#guard range32 3 (fun i => if i == 1 then -2147483648 else 2147483647) == (-2147483648, 2147483647)

/-! ### `spmv`: row pointers and columns -/

/-- The width of a launch of `spmv` on a banded matrix of `n` rows with three entries per row, the index buffers
made by `mk`. -/
def spmvWidth (n : Nat) (mk : {m : Nat} → Tensor Int32 (Fin m) → AnyBuf Float64 .int) : Option IntW :=
  let nnz := 3 * n
  let rowptr : Tensor Int32 (Fin (n + 1)) := Tensor.ofFn fun i => Int32.ofNat (3 * i.val)
  let col : Tensor Int32 (Fin nnz) := Tensor.ofFn fun i => Int32.ofNat ((i.val / 3 + i.val % 3) % n)
  let val : Float64^[nnz] := Tensor.ofFn fun _ => 1.0
  let x : Float64^[n] := Tensor.ofFn fun _ => 1.0
  let ins : Ins Float64 spmv.sig.bufs := (mk rowptr, mk col, ↑val, ↑x, ())
  spmv.toKernel.launchWidth () ins [n] [n]

#guard spmv.toKernel.bound.isSome
-- the range of the storage type: 64-bit integers
#guard spmvWidth 200 AnyBuf.ofInt32 == some .i64
-- the exact range (`rowptr` in `[0, 3 n]`, `col` in `[0, n - 1]`): 32-bit integers
#guard spmvWidth 200 AnyBuf.ofInt32Ranged == some .i32
#guard spmvWidth 5000 AnyBuf.ofInt32Ranged == some .i32

/-! ### `p1Mesh`: the connectivity of a mesh -/

/-- The width of a launch of `p1Mesh` over `nt` triangles on `nn` nodes, the connectivity made by `mk`; `far`: one
node index is `2 ^ 31 - 1`. -/
def meshWidth (nt nn : Nat) (mk : Tensor Int32 (Fin nt × Fin 3) → AnyBuf Float64 .int) (far : Bool := false) :
    Option IntW :=
  let X : Tensor (SmallTensor Float64 h(2)) (Fin nn) := Tensor.ofFn fun _ => SmallTensor.ofFn1 fun _ => 0.5
  let tri : Tensor Int32 (Fin nt × Fin 3) := Tensor.ofFn fun ta =>
    if far && ta.1.val == 1 && ta.2.val == 2 then 2147483647 else Int32.ofNat ((ta.1.val + ta.2.val) % nn)
  let ins : Ins Float64 p1Mesh.sig.bufs := (↑X, mk tri, ())
  p1Mesh.toKernel.launchWidth () ins [nt] [nt]

#guard p1Mesh.toKernel.bound.isSome
#guard meshWidth 96 63 AnyBuf.ofInt32 == some .i64
#guard meshWidth 96 63 AnyBuf.ofInt32Ranged == some .i32
-- an element that does not allow 32-bit arithmetic on it: the pass finds it, and the launch keeps 64 bits
#guard meshWidth 96 63 AnyBuf.ofInt32Ranged (far := true) == some .i64

/-! ### A buffer of 64-bit integers with small elements -/

/-- The width of a launch of `spmv` with index buffers of 64-bit integers, made by `mk`. -/
def spmvWidth64 (n : Nat) (mk : {m : Nat} → Tensor Int64 (Fin m) → AnyBuf Float64 .int) : Option IntW :=
  let nnz := 3 * n
  let rowptr : Tensor Int64 (Fin (n + 1)) := Tensor.ofFn fun i => Int64.ofNat (3 * i.val)
  let col : Tensor Int64 (Fin nnz) := Tensor.ofFn fun i => Int64.ofNat ((i.val / 3 + i.val % 3) % n)
  let val : Float64^[nnz] := Tensor.ofFn fun _ => 1.0
  let x : Float64^[n] := Tensor.ofFn fun _ => 1.0
  let ins : Ins Float64 spmv.sig.bufs := (mk rowptr, mk col, ↑val, ↑x, ())
  spmv.toKernel.launchWidth () ins [n] [n]

-- the range of the storage type does not fit any machine integer of the test
#guard spmvWidth64 200 AnyBuf.ofInt64 == none
#guard spmvWidth64 200 AnyBuf.ofInt64Ranged == some .i32

/-! ### The same buffer -/

example (x : Tensor Int32 (Fin 7)) :
    (AnyBuf.ofInt32Ranged (R := Float64) x).view = (AnyBuf.ofInt32 (R := Float64) x).view :=
  AnyBuf.Lemmas.view_ofInt32Ranged x

end NumLean.Tests.KernelLang.MachineIntRange
