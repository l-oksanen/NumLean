/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.LookupMap.CompDispatch
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public meta import Tests.IR.DispatchCheck

/-!
# IR checks of the composition kernel of two index tables

`Tensor.LookupMap.Internal.comp` is the two-input form of `Storage/Internal/IndexArray/WithStorage.lean`: a
`withStorage` on the outer table whose function is one call of `compInner`, a `withStorage` on the inner table
whose function is one call of `compArray` (the kernel `compKernel` with its fall back to the formula). The family
has no closure and no instance object.

`checkNestedDispatch` (`Tests/IR/DispatchCheck.lean`) asserts the shape: one size test per input (folded into a
closed constant here, since the probe has literal sizes), the formula `compFormula` once in each cold branch,
three inner dispatches and nine kernel copies, none shared. In each copy the loop `compLoop` reads the packed
words of the width of each storage (the inner table at the position `p`, the outer table at the position read),
with no `box`/`unbox`, and passes the hot-path preset. It pushes with `Buffer.pushAt` (through
`IndexInteger.pushAt`), a `USize` offset and no `Nat` arithmetic, so the loops need no exemption. -/

namespace NumLean.Tests.LookupMapIR

open NumLean NumLean.CodegenCheck NumLean.Tests.DispatchCheck

@[noinline] def compProbe (outer : IndexArray 40) (inner : IndexArray 30) (h : inner.Bounded 40) :
    IndexArray 30 :=
  Tensor.LookupMap.Internal.comp outer inner h

run_meta do
  assertIRLacks ``compProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``compProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.Tensor.LookupMap.Internal.compLoop"] (family := true)
  checkNestedDispatch ``compProbe ``Tensor.LookupMap.Internal.compFormula (sizeCalls := [])

end NumLean.Tests.LookupMapIR
