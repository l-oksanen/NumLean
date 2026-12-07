/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Relation.AccessPattern
public import NumLean.Kernel.Relation.AccessPatternLemmas
public import NumLean.Kernel.Relation.Internal.AccessPattern
public import NumLean.Kernel.Relation.Internal.Rel
public import NumLean.Kernel.Relation.Rel
public import NumLean.Kernel.Relation.RelLemmas

/-!
# Relation: index maps given in both directions, for adjoints of gathers

A kernel is a gather. When its index map is given in both directions, the adjoint of the gather is a gather
again; this folder has such index maps. It contains no scatter.

* `Relation/Rel.lean`: index maps given in both directions with one law (`Rel`, `Rel.Transposed`), their
  instances (the grid shift for any number of axes, a table checked once), and the kernel function of the grid
  shift with two axes (`shiftIdx`). Theorems in `Relation/RelLemmas.lean`, proofs in `Relation/Internal/Rel.lean`.
* `Relation/AccessPattern.lean`: the index maps of a relation as expressions of the kernel language, with the
  item and the slot as arguments (`AccessPattern`, `AccessPattern.Computes`), for the identity, the grid shift
  and the table, and for relations of a user. Theorems in `Relation/AccessPatternLemmas.lean`, proofs in
  `Relation/Internal/AccessPattern.lean`.

The consumer of `Rel` and `AccessPattern` is the reverse mode of NumLeanAD (its patterns); in NumLean they are
used by the tests of `Tests/Kernel/Relation/`.

The scatters are operations of `Ops/`: `Ops.scatterSet`, `Ops.scatterXpby` and `Ops.scatterOpt`
(`Kernel/Ops/Update.lean`), and the ordered scatter-add of `TensorScatterAddOps`, `Ops.scatterAdd`
(`Kernel/Ops/ScatterAdd.lean`, with its axis plan `Kernel/Ops/ScatterAdd/Plan.lean`), whose kernel is
`scatterRedN` (`Kernel/Lib/ScatterRed.lean`).
-/
