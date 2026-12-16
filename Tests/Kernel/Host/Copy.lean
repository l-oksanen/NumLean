/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Kernel.Host.CsimpSwaps
public import Tests.Kernel.Host.AxpySelfGerUtil
public import Tests.Util

/-!
# `copySlice` of the host against NumLean's loop

`run`, at `Float32` and `Float64`, bit for bit: `Ops.copySlice` (the launch of `updN .set`, always),
`Host.copySliceAuto` with the threshold `0`, and `TensorType.copySlice` of the instance (whose code is the dispatch
by `@[csimp]`) against NumLean's loop `ArrayType.copySlice`, on: a transpose, a strided source into a contiguous
destination, a block of a larger matrix, two contiguous layouts, shapes with an axis of extent `0` or `1`, a shape of
three axes; and the verdict of the launches is not `semantics`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.Copy

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang.Host.SelfGer NumLean.Tests.Util

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- One case. -/
@[specialize] def case [KernelOps R] [TensorType Rs] {n m : Nat} {q : Rank} {shape : Shape q} (label prec : String)
    (bits : R → UInt64) (src : R^[n]) (srcMap : Layout shape h(n))
    (dst : R^[m]) (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) : IO Unit := do
  let want := (ArrayType.copySlice src srcMap dst dstMap hdst).toVector.toList.map bits
  check s!"copySlice {label} {prec}: the launch" <|
    (KernelLang.Ops.copySlice src srcMap dst dstMap hdst).toVector.toList.map bits == want
  check s!"copySlice {label} {prec}: the dispatch" <|
    (Host.copySliceAuto 0 src srcMap dst dstMap hdst).toVector.toList.map bits == want
  -- the choice for a copy that is large enough for a team (one axis too: the launch, not the loop). The copy here is small and runs on
  -- one thread; copies on a team: `teamOps` of `Par.lean`
  check s!"copySlice {label} {prec}: the dispatch, the choice of a large copy" <|
    (Host.copySliceAuto 0 src srcMap dst dstMap hdst (fun _ => true)).toVector.toList.map bits == want
  check s!"copySlice {label} {prec}: the instance" <|
    (TensorType.copySlice (Ks := Rs) src srcMap dst dstMap hdst).toVector.toList.map bits == want
  check s!"copySlice {label} {prec}: the kernel has compiled code" (← hasCode (KernelOps.compiled (R := R) (Rs := Rs) (Rt := Rt) (k := updN.built .set (Layout.grid2 srcMap dstMap).dims.length)))

/-- The cases at one precision. -/
@[specialize] def cases [KernelOps R] [TensorType Rs] (prec : String) (ofFloat : Float → R) (bits : R → UInt64) :
    IO Unit := do
  for (a, b) in [(3, 5), (17, 9), (1, 7), (7, 1), (64, 33), (0, 4), (4, 0)] do
    let src : R^[(h(a, b)).numel] := mk ofFloat _ 3
    let rm : Layout h(a, b) h((h(a, b)).numel) := FinHTupleMap.rowMajorMap h(a, b)
    let cm : Layout h(a, b) h((h(a, b)).numel) := FinHTupleMap.colMajorMap h(a, b)
    have hrm : rm.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
    have hcm : cm.Injective := (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    let l := s!"{a}x{b}"
    case (Rs := Rs) s!"transpose {l}" prec bits src cm (mk ofFloat _ 5) rm hrm
    case (Rs := Rs) s!"transpose back {l}" prec bits src rm (mk ofFloat _ 5) cm hcm
    case (Rs := Rs) s!"contig {l}" prec bits src rm (mk ofFloat _ 5) rm hrm
    let srcB : R^[(h(a + 3, 2 * b)).numel] := mk ofFloat _ 3
    case (Rs := Rs) s!"block {l}" prec bits srcB (block (a + 3) (2 * b) a b 1 0 (by omega) (by omega))
      (mk ofFloat _ 5) rm hrm
  let n := 37
  let srcS : R^[2 * n + 1] := mk ofFloat _ 3
  let dC : Layout h(n) h(n + 4) := Layout.contiguous1D 2 (by omega)
  have hdC : dC.Injective := FinHTupleMap.Lemmas.injective_contiguous1D _ _
  case (Rs := Rs) "strided" prec bits srcS (FinHTupleMap.strided1D 0 2 (by omega)) (mk ofFloat (n + 4) 5) dC hdC
  let s3 : R^[(h(4, 6, 5)).numel] := mk ofFloat _ 11
  have h3 : (FinHTupleMap.colMajorMap h(4, 6, 5)).Injective := (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
  case (Rs := Rs) "three axes" prec bits s3 (FinHTupleMap.rowMajorMap h(4, 6, 5)) (mk ofFloat _ 2)
    (FinHTupleMap.colMajorMap h(4, 6, 5)) h3

def run : IO Unit := do
  cases (Rs := Buffer Float32) "f32" Float.toFloat32 (fun x => x.toBits.toUInt64)
  cases (Rs := Buffer Float64) "f64" id Float.toBits
  IO.println "copySlice: the compiled copy equals NumLean's loop bit for bit"

end NumLean.Tests.KernelLang.Host.Copy
