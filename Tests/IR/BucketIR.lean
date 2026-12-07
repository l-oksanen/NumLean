/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Indirect
public import NumLean.Tensor.Internal.Bucket.Dispatch
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public meta import Tests.IR.DispatchCheck

/-!
# IR checks of the counting sort

`Tensor.Internal.bucketTables` is the template of `Storage/Internal/IndexArray/WithStorage.lean` on the keys: the output
entry type is chosen from `n + 1` outside the loops (`UInt32` if `n + 1 ≤ 2 ^ 31`, `UInt64` if `n + 1 ≤ 2 ^ 63`,
`Nat` otherwise), then the size rule and one `withStorage` on the storage of the keys, whose function is one call of
`bucketTablesArray` (the kernel `bucketKernel` with its fall back to the formula `bucketTablesFormula`).
`checkDispatch` asserts the shape (one size test, the formula once in the cold branch, one kernel specialised to its
width per storage, no closure and no instance object) and that the loops read the packed keys with no `box`/`unbox`.

The loops of the kernel are named: the counting pass (`countLoop`, which reads the keys), the prefix pass
(`prefixLoop`) and the stable fill (`bucketFillLoop`, which reads the keys, reads and advances the cursors and writes
the permutation in place). At `UInt32` and `UInt64` keys they pass the hot-path preset with nothing exempted, and have
no `box`, no closure, no allocation and no `Nat` operation, except the pair that the fill returns once at its exit (the
only `ctor` of the loop). The first probe has the output entries in 32-bit words
(`n = 40`), the second in 64-bit words (`n = 2 ^ 40`: the type of a table that could not be built here, only its code
is read).
-/

namespace NumLean.Tests.BucketIR

open NumLean NumLean.CodegenCheck NumLean.Tests.DispatchCheck

@[noinline] def bucketTablesProbe (keys : IndexArray 40) (nBuckets : Nat) (h : keys.Bounded nBuckets) :
    IndexArray 40 × IndexArray 40 × IndexArray (nBuckets + 1) :=
  Tensor.Internal.bucketTables nBuckets keys h

@[noinline] def bucketTablesProbe64 (keys : IndexArray (2 ^ 40)) (nBuckets : Nat) (h : keys.Bounded nBuckets) :
    IndexArray (2 ^ 40) × IndexArray (2 ^ 40) × IndexArray (nBuckets + 1) :=
  Tensor.Internal.bucketTables nBuckets keys h

/-- The loops of the kernels that the dispatch `probe` calls, by name: each of the counting pass, the prefix pass and
the fill reads the keys at both packed widths (`ureadUInt32`, `ureadUInt64`) or only counts (`prefixLoop` reads the
counts), and passes the hot-path preset with nothing exempted, with no `Nat` operation, `box`, closure or allocation. -/
meta def checkLoops (probe : Lean.Name) : Lean.CoreM Unit := do
  let mut ds : Array Lean.Name := #[]
  for kernel in ← storageCallees probe do
    for d in ← reachableSpecs kernel #[] (isColdCopy [``Tensor.Internal.bucketTablesFormula]) do
      unless ds.contains d do ds := ds.push d
  let named (prefixStr : String) : Array Lean.Name :=
    ds.filter fun d => (d.toString.splitOn "._at_.").head! == prefixStr
  let counts := named "NumLean.Tensor.Internal.countLoop"
  let prefixes := named "NumLean.Tensor.Internal.prefixLoop"
  let fills := named "NumLean.Tensor.Internal.bucketFillLoop"
  for (what, loops) in [("the counting pass", counts), ("the stable fill", fills)] do
    unless loops.size ≥ 3 do
      throwError "{probe}: expected {what} in a copy per storage of the keys, found {loops}"
  -- the prefix pass sums the counts of the output type: one copy, whatever the storage of the keys
  unless prefixes.size ≥ 1 do
    throwError "{probe}: expected the prefix pass, found none"
  -- the counting pass and the fill read the keys: at 32 and at 64 bits, and in a third copy at `Nat`
  for (what, loops) in [("the counting pass", counts), ("the stable fill", fills)] do
    let mut u32 := 0
    let mut u64 := 0
    for d in loops do
      let t ← irOf d
      if containsStr t "ureadUInt32" then u32 := u32 + 1
      if containsStr t "ureadUInt64" then u64 := u64 + 1
    unless u32 ≥ 1 && u64 ≥ 1 do
      throwError "{probe}: expected {what} reading the packed keys at both widths, found {loops}"
  for d in counts ++ prefixes ++ fills do
    let t ← irOf d
    -- the loops over `Nat` keys (`Array.uget`) are the cold storage; the packed ones are held to the preset
    unless containsStr t "Array.uget" && !containsStr t "ureadUInt32" && !containsStr t "ureadUInt64" do
      -- the fill returns its two stores as a pair once, at its exit: the one exemption, and it is one `ctor`
      let isFill := fills.contains d
      if isFill then
        let pairs := (t.splitOn "ctor_0[Prod.mk]").length - 1
        unless pairs == 1 do
          throwError "{d}: expected the pair of the exit as the only allocation, found {pairs}"
      assertHotPath d (allow := if isFill then ["ctor_0[Prod.mk]"] else []) (family := false)
      assertIRLacks d ["box ", "unbox ", "Nat.", "app ", "pap ", "IndexInteger.mk", "alloc"]

run_meta do
  -- the permutation is written in place in the output type: 32-bit words in the first probe, 64-bit in the second
  for (probe, write) in [(``bucketTablesProbe, "NumLean.Bytes.uwriteUInt32"),
      (``bucketTablesProbe64, "NumLean.Bytes.uwriteUInt64")] do
    assertIRLacks probe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
    assertIRHas probe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64", write,
      "NumLean.Tensor.Internal.countLoop", "NumLean.Tensor.Internal.prefixLoop",
      "NumLean.Tensor.Internal.bucketFillLoop", "USize.add"] (family := true)
    -- the exemptions of the shape check are the cold instructions before the loops and the pair that the fill
    -- returns at its exit; `checkLoops` holds each named loop to the stricter preset
    checkDispatch probe ``Tensor.Internal.bucketTablesFormula (coldSize ++ ["Nat.mul", "ctor_0[Prod.mk]"])
    checkLoops probe

end NumLean.Tests.BucketIR
