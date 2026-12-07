/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean
public meta import NumLean.Meta.CodegenCheck

/-!
# Code-generation check of `AdaptiveFloat.grow`, `sum`, `neg`, `scale`, `mul` at `Float64`

`grow` is the Grow-Expansion loop (one `twoSum` per component). At `Float64` it must compile to a
loop over packed `Float64` reads with no float boxing, no closure and no constructor; the only
allowed instructions are the cold entry and the `Buffer.push` work. `sum` and `scale` and `mul`
are composed from it with `foldComps`, and `neg` is a `Buffer.mapInPlace`: the same must hold
there, with `foldComps.loop` and `grow.loop` specialised. The module defines the kernels because
`assertHotPath` sees the family of the current module only.
-/

namespace NumLean.Tests.AdaptiveFloatIR

open NumLean NumLean.CodegenCheck

@[noinline] def growF64 (e : @& AdaptiveFloat Float64) (b : Float64) : AdaptiveFloat Float64 :=
  AdaptiveFloat.grow e b

run_meta do
  assertHotPath ``growF64 (allow := [
    -- entry (cold, once): the number of components `size / 8`, the capacity `(size / 8 + 1) * 8`
    "Nat.shiftRight", "Nat.add",
    -- `Buffer.push` (per output component): the element count `size / n` and offset `(size / n) * n`
    "Nat.div", "Nat.mul",
    -- entry (cold, once): the output buffer
    "ByteArray.emptyWithCapacity"])
  -- not vacuous: the specialised loop is in the family, with the inline `twoSum` operations
  assertIRHas ``growF64 ["grow.loop", "spec_0"] (family := true)
  unless (← countIn ``growF64 "Float.add") ≥ 2 && (← countIn ``growF64 "Float.sub") ≥ 4 do
    throwError "growF64: the twoSum operations are not inline in the loop"
  assertIRLacks ``growF64 ["IEEEBinary.twoSum"] (family := true)

@[noinline] def sumF64 (e f : @& AdaptiveFloat Float64) : AdaptiveFloat Float64 :=
  AdaptiveFloat.sum e f

@[noinline] def negF64 (e : AdaptiveFloat Float64) : AdaptiveFloat Float64 :=
  AdaptiveFloat.neg e

@[noinline] def scaleF64 (e : @& AdaptiveFloat Float64) (b : Float64) : AdaptiveFloat Float64 :=
  AdaptiveFloat.scale e b

@[noinline] def mulF64 (e f : @& AdaptiveFloat Float64) : AdaptiveFloat Float64 :=
  AdaptiveFloat.mul e f

/-! The compiler shares one specialisation of `grow.loop` at `Float64` between the kernels, and
names it after the first kernel that needs it, `growF64`. Its code (the `twoSum` operations inline,
no boxing) is checked above, in the family of `growF64`; `growF64` must therefore stay the first
kernel. The families of the following kernels hold their own `foldComps.loop` specialisation (`mulF64`
shares those of `sumF64` and `scaleF64` too), and the checks below say that the shared loops are
called, that no generic `grow`, `sum`, `scale`,
`foldComps`, `twoSum` or `twoProd` is left, and that nothing is boxed. -/

run_meta do
  assertHotPath ``sumF64 (allow := [
    -- the fast path `e.size = 0` (once per `sum`; per component of `f` in `mul`)
    "Nat.decEq",
    -- entry of `grow` (once per component of `f`): the number of components `size / 8`, the
    -- capacity `(size / 8 + 1) * 8` of the output buffer
    "Nat.shiftRight", "Nat.add", "Nat.mul",
    -- entry of `grow` (once per component of `f`): the output buffer
    "ByteArray.emptyWithCapacity"])
  -- not vacuous: the loop over `f` is specialised and calls the specialised `grow.loop`
  assertIRHas ``sumF64 ["foldComps.loop", "grow.loop"] (family := true)
  assertIRLacks ``sumF64 ["AdaptiveFloat.grow ", "AdaptiveFloat.foldComps ", "IEEEBinary.twoSum"]
    (family := true)

run_meta do
  assertHotPath ``scaleF64 (allow := [
    -- entry of `grow` (twice per component of `e`): the number of components `size / 8`, the
    -- capacity `(size / 8 + 1) * 8` of the output buffer
    "Nat.shiftRight", "Nat.add", "Nat.mul",
    -- entry of `grow` (twice per component of `e`): the output buffer
    "ByteArray.emptyWithCapacity"])
  assertIRHas ``scaleF64 ["foldComps.loop", "grow.loop"] (family := true)
  -- `twoProd` is inline: its fused multiply-add is in the loop
  unless (← countIn ``scaleF64 "Float.fma") ≥ 1 do
    throwError "scaleF64: the ROps.fma of twoProd is not inline in the loop"
  assertIRLacks ``scaleF64
    ["AdaptiveFloat.grow ", "AdaptiveFloat.foldComps ", "IEEEBinary.twoSum", "IEEEBinary.twoProd"]
    (family := true)

run_meta do
  assertHotPath ``mulF64 (allow := [
    -- the fast path `acc.size = 0` of `sum` (once per component of `f`): the number of
    -- components `size / 8` of the accumulator, compared with `0`
    "Nat.shiftRight", "Nat.decEq"])
  -- not vacuous: the loop over `f` is specialised, and calls the specialised loops of `sumF64`
  -- and `scaleF64` (shared, as the one of `grow.loop`)
  assertIRHas ``mulF64 ["foldComps.loop", "scaleF64.spec", "sumF64.spec"] (family := true)
  assertIRLacks ``mulF64
    ["AdaptiveFloat.grow ", "AdaptiveFloat.foldComps ", "AdaptiveFloat.sum ",
      "AdaptiveFloat.scale ", "IEEEBinary.twoSum", "IEEEBinary.twoProd"] (family := true)

run_meta do
  -- `neg` is one in-place map over the packed buffer: the entry computes the element count
  assertHotPath ``negF64 (allow := ["Nat.shiftRight", "Nat.mul"])
  assertIRLacks ``negF64 ["AdaptiveFloat.neg "] (family := true)

/-! The determinant of a `3 × 3` matrix of `AdaptiveFloat Float64`: the operations `+ - *` of
`Scalar/AdaptiveFloat/Ops.lean` specialise to the loops above, so no float is boxed in the family. -/

@[noinline] def detF64₃ (A : @& (AdaptiveFloat Float64)^⟦3, 3⟧) : AdaptiveFloat Float64 :=
  A.det

run_meta do
  -- the determinant allocates the entries' buffers (constructors, `Nat` sizes), but no float is
  -- boxed or unboxed anywhere in its family
  let vs ← hotPathViolations ``detF64₃
  let bad := vs.filter fun v => (v.splitOn "of a float").length > 1
  unless bad.isEmpty do throwError "detF64₃: a float is boxed:\n{bad}"
  -- not vacuous: the specialised loops of the scalar operations are in the family
  assertIRHas ``detF64₃ ["foldComps.loop"] (family := true)

end NumLean.Tests.AdaptiveFloatIR
