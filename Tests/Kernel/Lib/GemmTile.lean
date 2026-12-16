/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Gemm.EntryLemmas
public meta import NumLean.Kernel.Lib.Gemm.EntryLemmas
public import NumLean.Kernel.Lib.Gemm.Entry
public import NumLean.Kernel.Lib.Gemm.TileSizes
public meta import NumLean.Kernel.Lib.Gemm.TileSizes
public meta import NumLean.Kernel.Lib.Gemm.Entry
public import NumLean.Kernel.Machine.Bound
public meta import NumLean.Kernel.Machine.Bound
public import NumLean.Kernel.Machine.InBounds
public meta import NumLean.Kernel.Machine.InBounds
public import NumLean.Scalar.Float32.Storage
public meta import NumLean.Scalar.Float32.Storage
public import NumLean.Scalar.Float64.Storage
public meta import NumLean.Scalar.Float64.Storage

/-!
# The matrix product by tiles: the integers and the bounds of real launches, and its entries

By evaluation (`#guard`), on the kernels of `NumLean/Kernel/Lib/Gemm/TileC.lean`, `NumLean/Kernel/Lib/Gemm/Entry.lean`
(the tiles the host runs) and on the launches that `Gemm.tiledC` and
`Gemm.entries` perform, written as these definitions write them:

* **`Kernel.bound`** exists for every compiled kernel, and **`Kernel.launchWidth`** of real launches is 32 bits
  (64 bits for a `K` beyond 32 bits);
* **`Kernel.boundsWhen k true`** exists for `gemmTileC` and `gemmEntryA`;
* **`Kernel.launchInBounds`** (lazy guards) **accepts the real launches of `gemmTileC`** (the kernel the host
  runs: its loads and its stores into the product), for extents that are multiples of the tile and that are not
  (overlapping end tiles), one tile exactly, `1 x n` tiles, `K = 0`, batches, operands through strides (a
  transposed `A`, a `B` with longer rows and an offset), and of `gemmEntryA`; it is not vacuous: a matrix without
  room for a tile, an operand with too few entries and an output that is too small are refused;
* **the entries**: `Gemm.tiledC` (overlapping tiles included, batches, operands through strides) and
  `Gemm.entries`, run by the interpreter on small integers at `Float64`, are the sums of the products, entry by
  entry.

That the entries are the fused fold in every model are the theorems `Gemm.Lemmas.getElem_tiledC` and
`Gemm.Lemmas.getElem_entries` (`NumLean/Kernel/Lib/Gemm/EntryLemmas.lean`); the compiled code is tested in
`Tests/Kernel/Host/GemmTile.lean`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.LibGemmTile

open NumLean NumLean.Tensor NumLean.KernelLang

/-- A tensor of `n` zeros. -/
def zeros (n : Nat) : Float32^[n] := Tensor.ofFn fun _ => 0

/-- The parameters of `gemmTileC` for a batch of row-major matrices one after the other from position `0`. -/
def rowMajorParams (I J K : Nat) : Int × Int × Int × Float32 × Int × Int × Int × Int × Int × Int × Int × Int × Int × Unit :=
  ((I : Int), ((J : Int), ((K : Int), ((1 : Float32), ((0 : Int), (((I * K : Nat) : Int), ((K : Int), ((1 : Int),
    ((0 : Int), (((K * J : Nat) : Int), ((0 : Int), ((J : Int), ((1 : Int), ())))))))))))))

/-- The test of the launch of `Gemm.tiledC tm tn NB I J K alpha …` on a row-major batch, with operands of `an` and
`bn` entries into an output of `on` scalars. -/
def tiledCOK (tm tn I J K an bn on : Nat) (NB : Nat := 1) : Bool :=
  (gemmTileC tm tn).launchInBounds (rowMajorParams I J K)
    (AnyBuf.ofTensor (zeros an), (AnyBuf.ofTensor (zeros bn), ())) [NB, (J + tn - 1) / tn, (I + tm - 1) / tm] [on]
    true

/-- The test of the real launch of `Gemm.tiledC`: a batch of `NB` operands of `I K` and `K J` entries, a product of
`NB I J`. -/
def tiledCReal (tm tn I J K : Nat) (NB : Nat := 1) : Bool :=
  tiledCOK tm tn I J K (NB * (I * K)) (NB * (K * J)) (NB * (I * J)) NB

/-- The test of a launch of `gemmTileC` with the operands through strides: `A_b[i, k]` at `ao + b ab + i ar + k ac`,
`B_b[k, j]` at `bo + b bb + k br + j`, operands of `an` and `bn` entries. -/
def stridedOK (tm tn NB I J K : Nat) (ao ab ar ac bo bb br : Int) (an bn : Nat) : Bool :=
  (gemmTileC tm tn).launchInBounds
    ((I : Int), ((J : Int), ((K : Int), ((1 : Float32), (ao, (ab, (ar, (ac, (bo, (bb, ((0 : Int), (br, ((1 : Int),
      ())))))))))))))
    (AnyBuf.ofTensor (zeros an), (AnyBuf.ofTensor (zeros bn), ())) [NB, (J + tn - 1) / tn, (I + tm - 1) / tm]
    [NB * (I * J)] true

/-- The integers of the real launch of `Gemm.tiledC`. -/
def tiledCWidth (tm tn I J K an bn : Nat) : Option IntW :=
  (gemmTileC tm tn).launchWidth (rowMajorParams I J K)
    (AnyBuf.ofTensor (zeros an), (AnyBuf.ofTensor (zeros bn), ())) [1, (J + tn - 1) / tn, (I + tm - 1) / tm] [I * J]

/-- The test of the launch of `gemmEntryA` that `Gemm.entries` performs. -/
def entriesOK (I J K : Nat) : Bool :=
  gemmEntryA.toKernel.launchInBounds ((K : Int), ((1 : Float32), ()))
    (AnyBuf.ofTensor (zeros (I * K)), (AnyBuf.ofTensor (zeros (K * J)), ())) [I, J] [I * J] true

/-! ### The integers -/

#guard (gemmTileC 8 48).bound.isSome
#guard (gemmTileC 4 16).bound.isSome
#guard (gemmTileC 6 16).bound.isSome
#guard (gemmTileC 8 24).bound.isSome
#guard (gemmTileC 4 8).bound.isSome
#guard (gemmTileC 6 8).bound.isSome
#guard gemmEntryA.toKernel.bound.isSome

#guard tiledCWidth 8 48 100 100 100 10000 10000 = some .i32
#guard tiledCWidth 6 16 7 23 5 35 115 = some .i32
#guard tiledCWidth 4 8 1000 1000 1000 1000000 1000000 = some .i32
#guard tiledCWidth 8 48 100 100 (2 ^ 33) 0 0 = some .i64

/-! ### In bounds -/

#guard (gemmTileC 8 48).boundsWhen true |>.isSome
#guard (gemmTileC 6 16).boundsWhen true |>.isSome
#guard gemmEntryA.toKernel.boundsWhen true |>.isSome

-- `gemmTileC`: one tile exactly, multiples, no multiples (overlapping end tiles), one row or column more,
-- `K = 0`, `K = 1`
#guard tiledCReal 8 48 8 48 5
#guard tiledCReal 8 48 16 144 7
#guard tiledCReal 8 48 9 49 7
#guard tiledCReal 8 48 19 101 13
#guard tiledCReal 8 48 1000 1000 1000
#guard tiledCReal 8 48 23 95 0
#guard tiledCReal 8 48 8 2000 1
#guard tiledCReal 4 16 4 16 3
#guard tiledCReal 4 16 7 17 3
#guard tiledCReal 4 16 64 64 64
#guard tiledCReal 6 16 6 16 5
#guard tiledCReal 6 16 67 23 11
#guard tiledCReal 8 24 13 31 40
#guard tiledCReal 4 8 5 9 2
#guard tiledCReal 6 8 288 288 288
#guard tiledCReal 1 16 1 53 9
#guard tiledCReal 4 1 53 1 9
-- not vacuous: a matrix without room for a tile, operands with too few entries, a product that is too small
#guard !tiledCReal 8 48 7 48 5
#guard !tiledCReal 8 48 8 47 5
#guard !tiledCOK 8 48 16 96 5 (16 * 5 - 1) (5 * 96) (16 * 96)
#guard !tiledCOK 8 48 16 96 5 (16 * 5) (5 * 96 - 1) (16 * 96)
#guard !tiledCOK 8 48 16 96 5 (16 * 5) (5 * 96) (16 * 96 - 1)
#guard tiledCOK 8 48 16 96 5 (16 * 5) (5 * 96) (16 * 96)
-- a batch: of one, of several, overlapping end tiles, `K = 0`; too few entries in one operand or the product
#guard tiledCReal 8 48 8 48 5 (NB := 1)
#guard tiledCReal 8 48 9 49 7 (NB := 3)
#guard tiledCReal 6 8 13 17 4 (NB := 8)
#guard tiledCReal 4 16 7 17 0 (NB := 2)
#guard !tiledCOK 6 8 13 17 4 (8 * 13 * 4 - 1) (8 * 4 * 17) (8 * 13 * 17) (NB := 8)
#guard !tiledCOK 6 8 13 17 4 (8 * 13 * 4) (8 * 4 * 17 - 1) (8 * 13 * 17) (NB := 8)
#guard !tiledCOK 6 8 13 17 4 (8 * 13 * 4) (8 * 4 * 17) (8 * 13 * 17 - 1) (NB := 8)
-- through strides: a batch of transposed `A` (`A_b[i, k]` at `b I K + k I + i`), a `B` with longer rows and an
-- offset; too few entries
#guard stridedOK 6 8 3 13 17 4 0 (13 * 4) 1 13 2 (4 * 20 + 1) 20 (3 * 13 * 4) (2 + 3 * (4 * 20 + 1))
#guard !stridedOK 6 8 3 13 17 4 0 (13 * 4) 1 13 2 (4 * 20 + 1) 20 (3 * 13 * 4 - 1) (2 + 3 * (4 * 20 + 1))
#guard stridedOK 6 8 3 13 17 4 0 (13 * 4) 1 13 2 (4 * 20 + 1) 20 (3 * 13 * 4) (2 + 2 * (4 * 20 + 1) + 3 * 20 + 17)
#guard !stridedOK 6 8 3 13 17 4 0 (13 * 4) 1 13 2 (4 * 20 + 1) 20 (3 * 13 * 4) (2 + 2 * (4 * 20 + 1) + 3 * 20 + 16)

#guard entriesOK 3 5 4
#guard entriesOK 1 1 1
#guard entriesOK 5 3 0
#guard entriesOK 100 100 100

/-! ### The entries -/

/-- The sum of the products, in plain Lean. -/
def entryRef (J K : Nat) (A B : Nat → Float64) (i j : Nat) : Float64 :=
  (List.range K).foldl (fun acc k => acc + A (i * K + k) * B (k * J + j)) 0

/-- Every entry of `Gemm.tiledC` (a row-major batch of `NB`) and of `Gemm.entries` is `alpha` times the sum of the
products, on small integers. -/
def entriesAgree (tm tn I J K : Nat) (NB : Nat := 1) : Bool :=
  let a (i : Nat) : Float64 := Float.ofNat ((i * 7 + 3) % 13) - 6
  let b (i : Nat) : Float64 := Float.ofNat ((i * 5 + 1) % 11) - 5
  let A : Float64^[NB * (I * K)] := Tensor.ofFn fun i => a i.val
  let B : Float64^[NB * (K * J)] := Tensor.ofFn fun i => b i.val
  let Q := Gemm.entries I J K (2 : Float64) (AnyBuf.ofTensor A) (AnyBuf.ofTensor B)
  let C := Gemm.tiledC tm tn NB I J K (2 : Float64) 0 ((I * K : Nat) : Int) K 1 0 ((K * J : Nat) : Int) 0 J 1
    (AnyBuf.ofTensor A) (AnyBuf.ofTensor B)
  (List.finRange I).all (fun i => (List.finRange J).all fun j => Q[(i, j)] == 2 * entryRef J K a b i.val j.val)
    && (List.finRange NB).all fun bt => (List.finRange I).all fun i => (List.finRange J).all fun j =>
      C[(⟨bt.val * (I * J) + (i.val * J + j.val), Gemm.Lemmas.batch_pos_lt bt.isLt i.isLt j.isLt⟩ :
          Fin (NB * (I * J)))]
        == 2 * entryRef J K (fun e => a (bt.val * (I * K) + e)) (fun e => b (bt.val * (K * J) + e)) i.val j.val

/-- The entries of `Gemm.tiledC` with the operands through strides: `A` stored transposed (`A_b[i, k]` at
`b I K + k I + i`), `B` read from rows of `J + 2` entries after an offset of `3`. -/
def stridedAgree (tm tn NB I J K : Nat) : Bool :=
  let a (i : Nat) : Float64 := Float.ofNat ((i * 7 + 3) % 13) - 6
  let b (i : Nat) : Float64 := Float.ofNat ((i * 5 + 1) % 11) - 5
  let A : Float64^[NB * (I * K)] := Tensor.ofFn fun i => a i.val
  let B : Float64^[3 + NB * (K * (J + 2))] := Tensor.ofFn fun i => b i.val
  let C := Gemm.tiledC tm tn NB I J K (2 : Float64) 0 ((I * K : Nat) : Int) 1 I 3 ((K * (J + 2) : Nat) : Int) 0
    ((J + 2 : Nat) : Int) 1 (AnyBuf.ofTensor A) (AnyBuf.ofTensor B)
  (List.finRange NB).all fun bt => (List.finRange I).all fun i => (List.finRange J).all fun j =>
    C[(⟨bt.val * (I * J) + (i.val * J + j.val), Gemm.Lemmas.batch_pos_lt bt.isLt i.isLt j.isLt⟩ :
        Fin (NB * (I * J)))]
      == 2 * (List.range K).foldl (fun acc k =>
        acc + a (bt.val * (I * K) + k * I + i.val) * b (3 + bt.val * (K * (J + 2)) + k * (J + 2) + j.val)) 0

#guard entriesAgree 2 3 2 3 4
#guard entriesAgree 2 3 5 7 4
#guard entriesAgree 2 3 4 9 1
#guard entriesAgree 3 2 7 5 6
#guard entriesAgree 1 4 3 9 2
#guard entriesAgree 4 1 9 3 2
#guard entriesAgree 2 2 2 2 0
#guard entriesAgree 2 3 5 7 4 (NB := 3)
#guard entriesAgree 3 2 7 5 6 (NB := 2)
#guard entriesAgree 2 3 2 3 1 (NB := 4)
#guard entriesAgree 2 2 3 3 0 (NB := 2)
#guard stridedAgree 2 3 3 5 7 4
#guard stridedAgree 3 2 1 7 5 6

end NumLean.Tests.KernelLang.LibGemmTile
