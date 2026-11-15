module

public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean
public meta import NumLean.Meta.CodegenCheck

/-!
# IR of the host `Tensor.map`

The Phase 1 example `fun v => 2 * ROps.sin v + ROps.exp v` through `Tensor.map` at `Float64^[1024]`
(and `Tensor.mapSum` of `ROps.exp (v - m)`), checked on the final IR of the module that defines the
kernel (`NumLean.CodegenCheck`):

* no `KernelExpr` value is built anywhere in the family (the function and its `_spec`/`_redArg`
  copies): the host runs `f` and ignores the tree (plan rule 5);
* there is no closure application (`app`) and no partial application (`pap`), and no float is boxed
  or unboxed: `f` is specialized into the loops, which call `Float.sin`/`Float.exp` directly;
* the layout test of `Buffer.tensorMap` (`layoutCount`, `layoutContiguous`, offset) is a few `USize`
  comparisons on the constant `Layout.id` once per call, outside the loops;
* the whole-storage layout runs `Buffer.mapInPlace` (`mapUIdx.loop`, the exclusive input is updated
  in place) or, for a shared input, writes into fresh uninitialised memory (`ofUFn.loop`).

The only instructions allowed by the hot-path preset are the two `Nat` operations that size the
fresh buffer of the shared case, `Nat.shiftRight` (byte size to element count) and `Nat.mul`
(element count to byte size): one each per call, in the function body, never in a loop.
-/

namespace NumLean.Tests.TensorKernelIR

open NumLean NumLean.Tensor NumLean.CodegenCheck

/-- Owned argument: the in-place path (`isExclusiveUnsafe`) and the fresh-memory path (shared). -/
@[noinline] def mapSinExp (x : Float64^[1024]) : Float64^[1024] :=
  x.map fun v => 2 * ROps.sin v + ROps.exp v

/-- Borrowed argument: the input is shared with the caller, so the call `inc`s it. The terms are
swapped so that the compiler's specializations are not shared with `mapSinExp` (the family of a
declaration is found by name). -/
@[noinline] def mapBorrowed (x : @& Float64^[1024]) : Float64^[1024] :=
  x.map fun v => ROps.exp v + 2 * ROps.sin v

/-- A map-reduction with a captured scalar; it writes nothing. -/
@[noinline] def mapSumExp (x : @& Float64^[1024]) (m : Float64) : Float64 :=
  x.mapSum fun v => ROps.exp (v - m)

run_meta do
  for decl in [``mapSinExp, ``mapBorrowed] do
    -- Cold calls: sizing the fresh buffer of the shared case, once per call outside the loops.
    assertHotPath decl (allow := ["Nat.shiftRight", "Nat.mul"])
    -- No tree, in the function or its `_spec`/`_redArg` copies.
    assertIRLacks decl ["KernelExpr"] (family := true)
    -- The loops call the scalar `sin` and `exp` directly.
    assertIRHas decl ["Float.sin", "Float.exp"] (family := true)
    -- Both paths of `Buffer.mapInPlace` are specialized loops: in place and fresh memory.
    assertIRHas decl ["Buffer.mapUIdx.loop", "Buffer.ofUFn.loop", "isExclusiveUnsafe"]
      (family := true)
    -- The `Nat` operations are in the function body only: one of each per call.
    unless (← countIn decl "Nat.shiftRight") == 1 && (← countIn decl "Nat.mul") == 1 do
      throwError "{decl}: expected exactly one Nat.shiftRight and one Nat.mul in the family"

run_meta do
  -- The reduction has nothing cold at all.
  assertHotPath ``mapSumExp
  assertIRLacks ``mapSumExp ["KernelExpr"] (family := true)
  assertIRHas ``mapSumExp ["Float.exp", "Float.sub", "Float.add"] (family := true)

end NumLean.Tests.TensorKernelIR
