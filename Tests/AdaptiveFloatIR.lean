module

public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean
public meta import NumLean.Meta.CodegenCheck

/-!
# Code-generation check of `AdaptiveFloat.grow` at `Float64`

`grow` is the Grow-Expansion loop (one `twoSum` per component). At `Float64` it must compile to a
loop over packed `Float64` reads with no float boxing, no closure and no constructor; the only
allowed instructions are the cold entry and the `Buffer.push` work. The module defines the kernel
because `assertHotPath` sees the family of the current module only.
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

end NumLean.Tests.AdaptiveFloatIR
