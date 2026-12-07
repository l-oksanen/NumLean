/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Complex.Ops.GemmFusedLemmas
public meta import NumLean.Kernel.Complex.Ops.GemmFusedLemmas
public import Tests.Kernel.Complex.Util
public meta import Tests.Kernel.Complex.Util

/-!
# The batched complex matrix product with fused sums on host tensors

`cgemmRegBF` (`Complex/Lib/GemmFused.lean`) and the operations `cgemmNewFused`, `cgemmFused`
(`Complex/Ops/GemmFused.lean`) run by the interpreter on host tensors, against the specification computed in
Lean: every entry is `alpha` times `Cx.fusedDot` of its terms (`Cx.Fused.entry`), **bit for bit** on data that
rounds; the kernel with small blocks (several groups, partial tiles of `k`), every conjugation flag, the three
tiles of `Cx.fusedTile` (`1`, `2`, `4` entries per work item), a strided layout and `beta`. Then the test of a
launch, and the axioms of the theorems (the entries and the rounding bounds).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Cx.GemmFused

open NumLean.KernelLang NumLean.KernelLang.Ops NumLean NumLean.Tensor NumLean.Tests.KernelLang
  NumLean.Tests.KernelLang.Cx

/-- The specification of the fused product of row-major buffers of pairs, entry by entry. -/
def spec (conjA conjB : Bool) (nb I J K : Nat) (A B : AnyBuf Float64 (.vec 2)) (al : SmallTensor Float64 h(2)) :
    Complex64^[nb * (I * J)] :=
  Tensor.ofFn fun e => Cx.ofPair (Cx.mul al (Cx.Fused.entry conjA conjB A.view B.view I J K (e.val / (I * J))
    (e.val / J % I) (e.val % J) K))

/-- The fused kernel with `wy x wx` work items of `tm x tn` entries and tiles of `bk`, as host pairs. -/
def regBFSmall (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (nb I J K : Nat)
    (A B : AnyBuf Float64 (.vec 2)) (al : SmallTensor Float64 h(2)) : Tensor Float64 (Fin (nb * (I * J) * 2)) :=
  (cgemmRegBF conjA conjB wy wx tm tn bk).runNew (Cx.RegB.params I J K ((I + wy * tm - 1) / (wy * tm)) al)
    (A, (B, ())) [nb * ((I + wy * tm - 1) / (wy * tm)), (J + wx * tn - 1) / (wx * tn)] (nb * (I * J) * 2)
    (Cx.RegBF.Lemmas.independent conjA conjB wy wx tm tn bk hbk I J K _ al _ _ _ _ _)

/-- The fused kernel with small blocks is the specification, bit for bit. -/
def regBFSmallOK (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (nb I J K : Nat) : Bool :=
  let pa := AnyBuf.ofTensorArr (Cx.toPairs (R := Float64) (t64 (nb * I * K) (c64 5)))
  let pb := AnyBuf.ofTensorArr (Cx.toPairs (R := Float64) (t64 (nb * K * J) (c64 61)))
  let al : SmallTensor Float64 h(2) := Cx.mk 1.1 0.7
  same64 (Cx.ofPairs (K := Complex64) (Cx.pairsOfFlat (regBFSmall conjA conjB wy wx tm tn bk hbk nb I J K pa pb al)))
    (spec conjA conjB nb I J K pa pb al)

#guard regBFSmallOK false false 2 3 2 2 3 (by decide) 2 9 13 7
#guard regBFSmallOK true false 3 2 1 3 4 (by decide) 1 10 11 9
#guard regBFSmallOK false true 2 2 2 1 5 (by decide) 3 5 6 11
#guard regBFSmallOK true true 1 1 3 2 2 (by decide) 2 7 4 5

/-- `cgemmNewFused` and `cgemmFused` on `Complex64` against the specification on the gathered operands, bit for bit:
the fresh product, and the update with `beta` through the destination layout. -/
def gemmOK {rb ri rj rk : Rank} (bs : Shape rb) (is : Shape ri) (js : Shape rj) (ks : Shape rk)
    (conjA conjB : Bool) (wide : Bool) (colA : Bool) : Bool :=
  let an := (bs.prod (is.prod ks)).numel
  let bn := (bs.prod (ks.prod js)).numel
  let A := t64 an (c64 5)
  let B := t64 bn (c64 61)
  let alpha : Complex64 := ⟨1.1, 0.7⟩
  let amap : Layout (bs.prod (is.prod ks)) h(an) := if colA then Layout.colMajor _ else Layout.rowMajor _
  let bmap : Layout (bs.prod (ks.prod js)) h(bn) := Layout.rowMajor _
  let P := cgemmNewFused conjA conjB alpha A amap B bmap (if wide then DeviceTune.c64 else DeviceTune.c32)
  let Q : Complex64^[(bs.prod (is.prod js)).numel] := Tensor.ofFn fun e =>
    Cx.ofPair (Cx.mul (Cx.toPair alpha) (Cx.Fused.entry conjA conjB (Internal.gview (R := Float64) A amap)
      (Internal.gview (R := Float64) B bmap) is.numel js.numel ks.numel (e.val / (is.numel * js.numel))
      (e.val / js.numel % is.numel) (e.val % js.numel) ks.numel))
  -- the update with `beta` into a row-major destination: `P + beta * C`, entry by entry on pairs
  let cn := (bs.prod (is.prod js)).numel
  let C := t64 cn (c64 97)
  let beta : Complex64 := ⟨-0.3, 2.1⟩
  let cmap : Layout (bs.prod (is.prod js)) h(cn) := Layout.rowMajor _
  let U := cgemmFused conjA conjB alpha (some beta) A amap B bmap C cmap
    (FinHTupleMap.Lemmas.injective_rowMajorMap _) (if wide then DeviceTune.c64 else DeviceTune.c32)
  let V : Complex64^[cn] := Tensor.ofFn fun e =>
    Cx.ofPair (Cx.muladd (Cx.toPair Q[e]) (Cx.toPair beta) (Cx.toPair C[e]))
  same64 P Q && same64 U V

-- the tiles of `16` (one entry per work item): small products, a batch, every flag, a strided operand
#guard gemmOK h(2) h(3) h(4) h(2) false false false false
#guard gemmOK h(2) h(17) h(33) h(19) true false false true
#guard gemmOK h(1) h(16) h(16) h(16) false true true false
#guard gemmOK h(3) h(18) h(5) h(35) true true true true
-- `2 x 2` entries per work item: `64` blocks of `32 x 32` (`Cx.fusedTile`)
#guard Cx.fusedTile DeviceTune.c32 16 64 64 = 2
#guard gemmOK h(16) h(40) h(33) h(10) true false false false
-- `4 x 4` entries per work item: `64` blocks of `64 x 64`
#guard Cx.fusedTile DeviceTune.c32 64 3 5 = 4
#guard gemmOK h(64) h(3) h(5) h(10) false true false false
-- with `wide` the tiles of `16`
#guard Cx.fusedTile DeviceTune.c64 64 3 5 = 1

/-! ### The test of a launch -/

/-- A buffer of `n` pairs of zeros. -/
def zeroPairs (n : Nat) : Tensor (SmallTensor Float32 h(2)) (Fin n) := Tensor.replicate 0

/-- The test of the launch of `Cx.regBFused t` on operands of `na` and `nbB` entries, into an output of `no` reals. -/
def regBFOK (t : Nat) (conjA conjB : Bool) (nb I J K na nbB no : Nat) : Bool :=
  (cgemmRegBFt t conjA conjB).launchInBounds
    (Cx.RegB.params I J K (Cx.blocks (16 * t) I) (0 : SmallTensor Float32 h(2)))
    (AnyBuf.ofTensorArr (zeroPairs na), (AnyBuf.ofTensorArr (zeroPairs nbB), ()))
    [nb * Cx.blocks (16 * t) I, Cx.blocks (16 * t) J] [no] true

#guard regBFOK 4 false false 1 512 512 512 (512 * 512) (512 * 512) (2 * 512 * 512)
#guard regBFOK 2 true false 2 70 130 19 (2 * 70 * 19) (2 * 19 * 130) (2 * 2 * 70 * 130)
#guard regBFOK 1 false true 3 33 17 40 (3 * 33 * 40) (3 * 40 * 17) (2 * 3 * 33 * 17)
#guard !regBFOK 4 true false 2 70 130 19 (2 * 70 * 19 - 1) (2 * 19 * 130) (2 * 2 * 70 * 130)
#guard !regBFOK 2 true false 2 70 130 19 (2 * 70 * 19) (2 * 19 * 130) (2 * 2 * 70 * 130 - 1)

/-! ### The axioms of the theorems -/

/--
info: 'NumLean.KernelLang.Cx.RegBF.Lemmas.evalGroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Cx.RegBF.Lemmas.evalGroup

/--
info: 'NumLean.KernelLang.Cx.RegBF.Lemmas.independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Cx.RegBF.Lemmas.independent

/--
info: 'NumLean.KernelLang.Ops.Lemmas.cgemmNewFused_error_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.cgemmNewFused_error_le

/--
info: 'NumLean.KernelLang.Ops.Lemmas.cgemmFused_error_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.cgemmFused_error_le

/--
info: 'NumLean.KernelLang.Cx.Lemmas.lawfulRoundingComplexTensorRingOpsLanes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Cx.Lemmas.lawfulRoundingComplexTensorRingOpsLanes

end NumLean.Tests.KernelLang.Cx.GemmFused
