/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Prelude
public import Init.Data.Nat.Basic

/-!
# The tuning of the device kernels

The host does not read this table: it chooses by its own (`Kernel/Host/Tuning.lean`). This one is for a device
backend.

The choices that the operations of the kernels make on a device, by the size of a call: the number of work-groups
of a reduction, the lanes of a row of a matrix-vector product, the tile of a matrix product. A device backend
reads a table of these numbers per device and scalar from its own tuning files and hands it to the structures of
the kernels (`tensorRingOpsByLanes tune`, `Cx.tensorRingOpsLanes tune`).

**Every value is lawful.** The operations are proved for every number of groups, of lanes and every tile; a
table changes which launch runs (and, for the reductions and the matrix-vector products, the order of the sums:
like a compiler flag, fixed for a run), never what the laws say. Nothing is proved about the numbers.

* `DeviceTune`: the numbers. Its default values (`{}`) are for a scalar of 4 bytes, measured on a device
  (`docs/performance/device.md`); `DeviceTune.f64`, `DeviceTune.c64` those for 8-byte scalars (`Float64`,
  `Complex64`); `DeviceTune.f32`, `DeviceTune.c32` are `{}`.
* The rules that read them are with the operations: `reduceGroups` (`Ring/TensorRingOps.lean`), `Ops.gemvLanesD`
  (`Ops/Gemv.lean`), `Ops.gemmTileD` (`Ops/GemmBlocks.lean`), `Cx.regBPick`, `Cx.fusedTile`, `Cx.gemmDevice`
  (`Complex/Ops/`).
-/

@[expose] public section

namespace NumLean.KernelLang

/-- **The tuning of the device kernels for one device and one scalar** (see the module documentation). The default
values are those of a scalar of 4 bytes, measured on a device (`docs/performance/device.md`). -/
structure DeviceTune where
  /-- The scalar has 8 bytes (`Float64`, `Complex64`). Not a tuning value: the kernels of 8-byte scalars are other
  texts (a complex product of `double` has no register-blocked tile of 64 in the tables). -/
  wide : Bool := false
  /-- A reduction of fewer entries runs in one work-group, one launch (`reduceGroups`). -/
  reduceOne : Nat := 2 ^ 15
  /-- Else a work-group for every `reducePer` entries, ... -/
  reducePer : Nat := 2 ^ 13
  /-- ... at least `reduceMin` of them ... -/
  reduceMin : Nat := 64
  /-- ... and at most `reduceMax`. -/
  reduceMax : Nat := 1024
  /-- A matrix-vector product of fewer rows takes `2 ^ gemvLgSmall` lanes per row (`Ops.gemvLanesD`) ... -/
  gemvRows : Nat := 512
  /-- ... (the groups are then few: the lanes are the parallelism) ... -/
  gemvLgSmall : Nat := 8
  /-- ... and `2 ^ gemvLg` lanes per row from `gemvRows` rows on. -/
  gemvLg : Nat := 6
  /-- The tile of a real matrix product is the largest block of at most `gemmMaxTile` (`128`, `64`, `32`) that
  leaves at least `gemmMinGroups` work-groups, else `16` (`Ops.gemmTileD`). -/
  gemmMinGroups : Nat := 64
  /-- The largest block of a real matrix product. -/
  gemmMaxTile : Nat := 128
  /-- A complex matrix product takes its register-blocked tiles (`Cx.regBPick`, `Cx.fusedTile`) ... -/
  cxRegB : Bool := true
  /-- ... from `cxMinGroups` work-groups of them on. -/
  cxMinGroups : Nat := 64
  deriving Repr, DecidableEq, Inhabited

namespace DeviceTune

/-- `Float32`: the default values. -/
def f32 : DeviceTune := {}

/-- `Float64`, measured on a device: `32` lanes per row from `512` rows, blocks of `16` and of `32` from `4096`
groups of them. -/
def f64 : DeviceTune :=
  { wide := true, gemvLg := 5, gemmMinGroups := 4096, gemmMaxTile := 32, cxRegB := false }

/-- `Complex32`: the default values. -/
def c32 : DeviceTune := {}

/-- `Complex64`, measured on a device: as `Float64`, and a reduction in more than one group from `2 ^ 12` entries
(one group of complex `double` products is bound by the rate of one compute unit). -/
def c64 : DeviceTune := { f64 with reduceOne := 2 ^ 12 }

end DeviceTune

end NumLean.KernelLang
