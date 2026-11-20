module

public import NumLean.Sparse
public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public meta import Tests.IR.DispatchCheck

/-!
# IR check of `Tensor.gatherAt`

`Tensor.Internal.gatherAt` is the template of `Storage/Internal/IndexArray/WithStorage.lean` on one array: the size rule
and one `withStorage` on the storage of the indices, whose function is one call of `gatherAtArray`. At
`Float64` the three branches run the gather kernel in a copy for their width (`UInt32`, `UInt64` and the
`Array Nat`), with no closure and no instance object. `checkDispatch` asserts the shape: one size test (the
literal size of the indices folds it into a closed constant), the formula once in the cold branch, three
specialised kernels, the loops of the 32-bit and 64-bit indices reading the packed words with no `box`.

What the loops may do beyond the hot-path preset is the set-up of the kernel's `hfit` test before the loop
(the comparisons of `nX`, `n * nX`, `m` and `n` with `USize.size`, the size of the result and its one
allocation): none of it runs per entry, and it is not a loop instruction. The probe asserts the loops with
nothing exempted but `coldSize`.

The second probe calls the tier-1 `Tensor.gatherAt`, which is `@[inline]` and so is specialised into the
caller at `Float64`: its family is the same as the first, which is what an importer of the generic
operation gets.
-/

namespace NumLean.Tests.GatherIR

open NumLean NumLean.CodegenCheck NumLean.Tests.DispatchCheck

@[noinline] def gatherProbe (xs : Tensor Float64 (Fin 100)) (idx : IndexArray 50)
    (h : idx.Bounded 100) : Tensor Float64 (Fin 50) :=
  Tensor.Internal.gatherAt xs idx h

run_meta do
  assertIRLacks ``gatherProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``gatherProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.Bytes.ureadFloat"] (family := true)
  checkDispatch ``gatherProbe ``Tensor.Internal.gatherAtFormula

/-- The tier-1 operation, called from another module's point of view: the generic definition is specialised
at `Float64` in the caller. -/
@[noinline] def gatherTier1Probe (xs : Tensor Float64 (Fin 100)) (idx : IndexArray 50)
    (h : idx.Bounded 100) : Tensor Float64 (Fin 50) :=
  xs.gatherAt idx h

run_meta do
  assertIRLacks ``gatherTier1Probe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  -- the kernels that the caller calls are the specialised copies at `Float64` (the specialisation cache may
  -- share them with `gatherProbe`), whose loops read the packed indices and the `Float64` entries
  checkDispatch ``gatherTier1Probe ``Tensor.Internal.gatherAtFormula
  let kernels := (calleesOf (← bodyOf (← bodyDecl ``gatherTier1Probe))).filter fun c =>
    containsStr c.toString ".spec_" && !containsStr c.toString "gatherAtFormula" &&
      !containsStr c.toString "_closed_"
  unless kernels.size == 3 do throwError "gatherTier1Probe: expected three kernels, found {kernels}"
  -- the loop over the components of a block is shared between the copies by the specialisation cache, so
  -- the loops of the three kernels are read together
  let mut text := ""
  for k in kernels do
    let base := if k.getString! == "_redArg" then k.getPrefix else k
    for d in ← loopsOf base do text := text ++ (← irOf d.name)
  unless containsStr text "ureadFloat" do
    throwError "the loops of the kernels of gatherTier1Probe do not read `Float64` entries:\n{text}"

end NumLean.Tests.GatherIR
