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

`run`, at `Float32` and `Float64`, bit for bit: `Host.Ops.copySlice` (the compiled launch of `updN .set`, always),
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

/-- The test of a launch of the compiled code of `k`. -/
@[specialize] def testOf {k : Kernel} (c : Host.Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (o m : Nat) : Host.Verdict :=
  match k, c, params, ins with
  | _, ⟨c, rfl⟩, params, ins => c.test params ins gdims o m

/-- One case. -/
@[specialize] def case [TensorType Rs] {n m : Nat} {q : Rank} {shape : Shape q} (label prec : String)
    (bits : R → UInt64) (F : Host.Family (fun r => (updN .set r).toKernel) R) (src : R^[n]) (srcMap : Layout shape h(n))
    (dst : R^[m]) (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) : IO Unit := do
  let want := (ArrayType.copySlice src srcMap dst dstMap hdst).toVector.toList.map bits
  check s!"copySlice {label} {prec}: the launch" <|
    (Host.Ops.copySlice F src srcMap dst dstMap hdst).toVector.toList.map bits == want
  check s!"copySlice {label} {prec}: the dispatch" <|
    (Host.copySliceAuto F 0 src srcMap dst dstMap hdst).toVector.toList.map bits == want
  -- every copy on the team of all the cores (one axis too: the launch, not the loop)
  check s!"copySlice {label} {prec}: the dispatch on the team `cores`" <|
    (Host.copySliceAuto F 0 src srcMap dst dstMap hdst (fun _ => 0x10000)).toVector.toList.map bits == want
  check s!"copySlice {label} {prec}: the instance" <|
    (TensorType.copySlice (Ks := Rs) src srcMap dst dstMap hdst).toVector.toList.map bits == want
  match F (Layout.grid2 srcMap dstMap).dims.length with
  | none => throw <| IO.userError s!"copySlice {label} {prec}: no compiled member"
  | some c =>
    let v := testOf c ((0 : R), Env.ints (Layout.ints2 srcMap dstMap) _) (AnyBuf.ofTensor dst, (AnyBuf.ofTensor src, ()))
      (Layout.grid2 srcMap dstMap).dims 0 m
    check s!"copySlice {label} {prec}: the launch runs the compiled code (verdict {repr v})" (v != .semantics)

/-- The cases at one precision. -/
@[specialize] def cases [TensorType Rs] (prec : String) (ofFloat : Float → R) (bits : R → UInt64)
    (F : Host.Family (fun r => (updN .set r).toKernel) R) : IO Unit := do
  for (a, b) in [(3, 5), (17, 9), (1, 7), (7, 1), (64, 33), (0, 4), (4, 0)] do
    let src : R^[(h(a, b)).numel] := mk ofFloat _ 3
    let rm : Layout h(a, b) h((h(a, b)).numel) := FinHTupleMap.rowMajorMap h(a, b)
    let cm : Layout h(a, b) h((h(a, b)).numel) := FinHTupleMap.colMajorMap h(a, b)
    have hrm : rm.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
    have hcm : cm.Injective := (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    let l := s!"{a}x{b}"
    case (Rs := Rs) s!"transpose {l}" prec bits F src cm (mk ofFloat _ 5) rm hrm
    case (Rs := Rs) s!"transpose back {l}" prec bits F src rm (mk ofFloat _ 5) cm hcm
    case (Rs := Rs) s!"contig {l}" prec bits F src rm (mk ofFloat _ 5) rm hrm
    let srcB : R^[(h(a + 3, 2 * b)).numel] := mk ofFloat _ 3
    case (Rs := Rs) s!"block {l}" prec bits F srcB (block (a + 3) (2 * b) a b 1 0 (by omega) (by omega))
      (mk ofFloat _ 5) rm hrm
  let n := 37
  let srcS : R^[2 * n + 1] := mk ofFloat _ 3
  let dC : Layout h(n) h(n + 4) := Layout.contiguous1D 2 (by omega)
  have hdC : dC.Injective := FinHTupleMap.Lemmas.injective_contiguous1D _ _
  case (Rs := Rs) "strided" prec bits F srcS (FinHTupleMap.strided1D 0 2 (by omega)) (mk ofFloat (n + 4) 5) dC hdC
  let s3 : R^[(h(4, 6, 5)).numel] := mk ofFloat _ 11
  have h3 : (FinHTupleMap.colMajorMap h(4, 6, 5)).Injective := (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
  case (Rs := Rs) "three axes" prec bits F s3 (FinHTupleMap.rowMajorMap h(4, 6, 5)) (mk ofFloat _ 2)
    (FinHTupleMap.colMajorMap h(4, 6, 5)) h3

def run : IO Unit := do
  cases (Rs := Buffer Float32) "f32" Float.toFloat32 (fun x => x.toBits.toUInt64) updN.set.host32
  cases (Rs := Buffer Float64) "f64" id Float.toBits updN.set.host64
  IO.println "copySlice: the compiled copy equals NumLean's loop bit for bit"

end NumLean.Tests.KernelLang.Host.Copy
