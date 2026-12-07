/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.Kernel.Codegen.Floor
public meta import Tests.Kernel.Codegen.Floor

/-!
# Launches of kernels with preconditions: `floorIn` compiled, bit for bit

The launches of `Host/Compiled.lean` that take a proof of the launch obligation (`Kernel.CallsPre`), on kernels
that call `Lib.floorIn` (`NumLean/Kernel/Lib/Floor.lean`):

* **the compiled conversion is the floor**, bit for bit at `Float32` and `Float64` (`run`): `floorIn[0, 16]`
  (`LibOp.truncI32`) on `0`, `-0`, exact integers, `16 − ulp`, subnormals, halves; `floorIn[0, 2^31]` on
  `2^31 − ulp` and large integers; `floorIn[-2^31, 2^31]` (`LibOp.floorI32`) on `−0.5`, `−1`, `−1 + ulp`, `−2^31`,
  negative subnormals and the same positive inputs. Each launch is `runAtPre` with the proof from
  `X.callsPre_of_loads` (every element of the input satisfies the precondition, decided once), and the verdict
  of its test is checked to run the C (`i32In`: the C itself ran, the group does not allow the semantics);
* **`tileK 16`** (`Tests/Kernel/Codegen/Floor.lean`, an argument computed in the kernel) **launched with `runPre`**
  and a proof of `Kernel.CallsPre` from a lemma about its body (`tileK_callsPre`): the verdict of the real test
  (`proved := true`) is `.i32In`, the result is the semantics;
* **the other proof-taking launches** (`checkInPlaceFamily`): `Code.runInPlacePre` on `trunc16`, and
  `Family.runPre`, `Family.runInPlacePre` on the member `1` of the family `floorFam` (`floorIn[0, 32]`), with the
  in-place proof `floorLoad_inPlace` and the obligation `floorLoad_callsPre`;
* **a kernel with a precondition on the pool of threads** (`checkPar`): `floorPar` (`parallel := true`) by
  `Code.runPre` and `Code.runInPlacePre` with the team words `1`, `2`, `7`, the bits of the semantics for each;
* **`runAtIn` on a kernel with a precondition** (`tileIdx`: `tile[floorIn[0, 16](xs[idx[gid]] * s)]`, an argument
  computed through an index table): the obligation from `tileIdx_callsPre`, the in-bounds proofs decided; `.i64In`;
* **`runAtIn` on `csrBad`** (gap 21 of SciLeanAMR, `NUMLEAN_GAPS.md`: a CSR row loop that `Kernel.boundsWhen`
  cannot bound): the in-bounds proofs decided by running the launch (`Machine/InBoundsDecidable.lean`), the C runs
  without bounds tests (`.i64In`, where `runAt` runs `.i64`), the result is the semantics;
* at elaboration: the statements `X.hasPre_eq` and `X.callsPre_of_loads` that `@[kernel_extern]` emits, the
  message of a launch without a proof (`Host.Plan.whySemantics`).

The stop of a launch without a proof through `runAt` (and the semantics under `NUMLEAN_ALLOW_SEMANTICS=1`) is the
case `pre` of `Tests/Kernel/Host/SemanticsStop.lean`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.Floor

open NumLean NumLean.KernelLang NumLean.Tensor NumLean.Tests.KernelLang.Codegen.Floor

/-! ## The kernels -/

/-- `floorIn[lo, hi]` on a load of the input. -/
def floorLoad (lo hi : Int) : ElemKernel .real := kernel% [xs] =>
  return real(floorIn[↑(lo), ↑(hi)](xs[gid]))

/-- `floorIn[0, 16]` on a load: the truncation `LibOp.truncI32`. -/
@[kernel_extern] def trunc16 : ElemKernel .real := floorLoad 0 16

/-- `floorIn[0, 2^31]` on a load: the truncation at the largest range. -/
@[kernel_extern] def truncBig : ElemKernel .real := floorLoad 0 2147483648

/-- `floorIn[-2^31, 2^31]` on a load: the floor by a conversion and a correction, `LibOp.floorI32`. -/
@[kernel_extern] def floorWide : ElemKernel .real := floorLoad (-2147483648) 2147483648

/-- `floorIn[-2^31, 2^31]` on a load, **`parallel := true`**: a launch with a team word above `1` runs its groups on
the pool of threads (`Host/Extern/Par.lean`), a proof-taking launch included. -/
@[kernel_extern (parallel := true)] def floorPar : ElemKernel .real := floorLoad (-2147483648) 2147483648

/-- A family: the member `r` is `floorIn[0, 16 · 2^r]` on a load (members `0, 1` compiled). -/
@[kernel_extern (members := 1)] def floorFam (r : Nat) : ElemKernel .real := floorLoad 0 (16 * 2 ^ r)

/-- **A table-driven cell lookup**: the entry of `tile` at `⌊xs[idx[gid]] · s⌋ ∈ [0, 16)`; the argument of the
call is computed from a load through an index table (no `callsPre_of_loads`). -/
@[kernel_extern] def tileIdx : ElemKernel .real := kernel% (s : real) [xs, idx : int, tile] =>
  return tile[floorIn[0, 16](xs[idx[gid]] * s)]

/-- **A CSR row loop** (`csrBad` of SciLeanAMR's `spike/block:SciLeanAMRSpike/Repro.lean`, gap 21a): the analysis
does not know that `ptr` is non-decreasing, so `Kernel.boundsWhen` asks `erange(ptr) ≤ 3` and the launch keeps
its bounds tests. -/
@[kernel_extern] def csrBad : Kernel := kernel% [x, ptr : int] -> [y] shared [t[4]] items 4 =>
  let g0 := ptr[gid]
  let g1 := ptr[gid + 1]
  for q in [0 : (g1 - g0 + 3) / 4] do
    let g := g0 + lid + q * 4
    if g < g1 then
      t[lid] := x[g]
  syncgroup
  y[gid * 4 + lid] := t[lid]

/-! ## What `@[kernel_extern]` emits -/

/-- info: NumLean.Tests.KernelLang.Host.Floor.trunc16.hasPre_eq : trunc16.kernel.hasPre = true -/
#guard_msgs in #check trunc16.hasPre_eq

/-- info: NumLean.Tests.KernelLang.Host.Floor.csrBad.hasPre_eq : csrBad.kernel.hasPre = false -/
#guard_msgs in #check csrBad.hasPre_eq

/-- info: NumLean.Tests.KernelLang.Host.Floor.trunc16.callsPre_of_loads {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type}
  [SmallTensorOps R fun {r} => Rt] (params : Env R trunc16.kernel.sig.params) (bufs : Bufs R trunc16.kernel.sig.bufs)
  (gdims : List ℕ)
  (h0 :
    ∀ (j : ℤ),
      ROps.IsFinite ((Bufs.get Var.here bufs).read j) ∧
        0 ≤ ROps.floorInt ((Bufs.get Var.here bufs).read j) ∧ ROps.floorInt ((Bufs.get Var.here bufs).read j) < 16) :
  trunc16.kernel.CallsPre params bufs gdims -/
#guard_msgs in #check trunc16.callsPre_of_loads

-- `tileK` computes the argument (`xs[gid] * s`): no `callsPre_of_loads`
#guard (tileK 16).toKernel.preLoads.isNone

/-! ## The test of a launch with and without a proof -/

-- with the proof (`proved := true`) the real test of `tileK 16`: 32-bit integers, no bounds tests
#guard (Host.Plan.of (tileK 16).toKernel).test (tileK 16).toKernel ((0.25 : Float), ()) (tileIns 64) [64] 0 64
  true == .i32In

-- without it: the semantics, and the reason names the launches that take a proof
/-- info: the kernel calls primitives with preconditions (floorIn), whose calls the test of a launch does not check: launch it with a proof of `Kernel.CallsPre` (`runAtPre`, `runPre`, `runInPlacePre`, or `runAtIn` with the proofs of the bounds too) -/
#guard_msgs in #eval IO.println ((Host.Plan.of (tileK 16).toKernel).whySemantics (tileK 16).toKernel
  ((0.25 : Float), ()) (tileIns 64) [64] 0 64)

/-! ## The launch obligation of `tileK` -/

section

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The launch obligation of `tileK B`**: every point `xs[g] * s` of the launch has its floor in `[0, B)`. -/
theorem tileK_callsPre (B : Int) (params : Env R (tileK B).toKernel.sig.params)
    (bufs : Bufs R (tileK B).toKernel.sig.bufs) (gdims : List Nat)
    (h : ∀ g < axesSize gdims,
      let ξ := ((Bufs.get .here bufs).read (g : Int)) * params.1
      ROps.IsFinite ξ ∧ 0 ≤ ROps.floorInt ξ ∧ ROps.floorInt ξ < B) :
    (tileK B).toKernel.CallsPre params bufs gdims :=
  ElemKernel.Lemmas.callsPre_toKernel _ fun g hg =>
    ⟨fun j => match j with | ⟨0, _⟩ => ⟨trivial, trivial⟩, h g hg⟩

/-- The launch obligation of `floorLoad lo hi`: every loaded element `xs[g]` of the launch satisfies the
precondition (for every `lo`, `hi`: the family members included). -/
theorem floorLoad_callsPre (lo hi : Int) (params : Env R (floorLoad lo hi).toKernel.sig.params)
    (bufs : Bufs R (floorLoad lo hi).toKernel.sig.bufs) (gdims : List Nat)
    (h : ∀ g < axesSize gdims, let x := (Bufs.get .here bufs).read (g : Int)
      ROps.IsFinite x ∧ lo ≤ ROps.floorInt x ∧ ROps.floorInt x < hi) :
    (floorLoad lo hi).toKernel.CallsPre params bufs gdims :=
  ElemKernel.Lemmas.callsPre_toKernel _ fun g hg => ⟨fun ⟨0, _⟩ => trivial, h g hg⟩

/-- The launch obligation of `tileIdx`: every point `xs[idx[g]] · s` has its floor in `[0, 16)`. -/
theorem tileIdx_callsPre (params : Env R tileIdx.toKernel.sig.params) (bufs : Bufs R tileIdx.toKernel.sig.bufs)
    (gdims : List Nat)
    (h : ∀ g < axesSize gdims,
      let ξ := (Bufs.get .here bufs).read ((Bufs.get (.there .here) bufs).read (g : Int)) * params.1
      ROps.IsFinite ξ ∧ 0 ≤ ROps.floorInt ξ ∧ ROps.floorInt ξ < 16) :
    tileIdx.toKernel.CallsPre params bufs gdims :=
  ElemKernel.Lemmas.callsPre_toKernel _ fun g hg => ⟨fun ⟨0, _⟩ => ⟨trivial, trivial⟩, h g hg⟩

omit [SmallTensorOps R Rt] in
/-- `floorLoad lo hi` may store into its input: its work item `g` loads the input at `g` only. -/
theorem floorLoad_inPlace [SmallTensorOps R Rt] (lo hi : Int) (params : Env R (floorLoad lo hi).toKernel.sig.params)
    (bufs : Bufs R (floorLoad lo hi).toKernel.sig.bufs) (gdims : List Nat) (m : Nat) :
    (floorLoad lo hi).toKernel.InPlace params bufs gdims 0 m :=
  ElemKernel.Lemmas.inPlace_of_own _ params bufs gdims 0 m fun _ ⟨0, _⟩ => ⟨trivial, fun _ => rfl⟩

end

/-! ## The launches -/

/-- The bits of a tensor of `Float32`. -/
def bits32 {m : Nat} (t : Float32^[m]) : List UInt32 := (List.finRange m).map fun i => t[i].toBits

/-- The bits of a tensor of `Float64`. -/
def bits64 {m : Nat} (t : Float64^[m]) : List UInt64 := (List.finRange m).map fun i => t[i].toBits

/-- A tensor from a list. -/
def vecOf {X Xs : Type} [HasDefaultFlatRepr X Xs] [ArrayType Xs X] (xs : List X) : Tensor X (Fin xs.length) :=
  Tensor.ofFn fun i => xs[i]

/-- The inputs of `trunc16` at one precision, from their bits: `0`, `-0`, the integers `1, 2, 7, 15`, `16 − ulp`,
the smallest and the largest subnormal, the smallest normal, `0.5`, `15.5`. -/
def in16 (f64 : Bool) : List UInt64 :=
  if f64 then
    [0, 0x8000000000000000, (1 : Float64).toBits, (2 : Float64).toBits, (7 : Float64).toBits,
      (15 : Float64).toBits, (16 : Float64).toBits - 1, 1, 0x000FFFFFFFFFFFFF, 0x0010000000000000,
      (0.5 : Float64).toBits, (15.5 : Float64).toBits]
  else
    ([0, 0x80000000, (1 : Float32).toBits, (2 : Float32).toBits, (7 : Float32).toBits, (15 : Float32).toBits,
      (16 : Float32).toBits - 1, 1, 0x007FFFFF, 0x00800000, (0.5 : Float32).toBits,
      (15.5 : Float32).toBits].map (·.toUInt64))

/-- The inputs of `truncBig`: `0`, `-0`, `2^31 − ulp`, `2^30`, `10^9`, `12345.5`, a subnormal. -/
def inBig (f64 : Bool) : List UInt64 :=
  if f64 then
    [0, 0x8000000000000000, (2147483648 : Float64).toBits - 1, (1073741824 : Float64).toBits,
      (1000000000 : Float64).toBits, (12345.5 : Float64).toBits, 1]
  else
    ([0, 0x80000000, (2147483648 : Float32).toBits - 1, (1073741824 : Float32).toBits,
      (1000000000 : Float32).toBits, (12345.5 : Float32).toBits, 1].map (·.toUInt64))

/-- The inputs of `floorWide`: `−0.5`, `−1`, `−1 + ulp`, `−2^31`, `0`, `-0`, the smallest negative and positive
subnormal, `−2^31 + 0.5` (at `Float64`), `2^31 − ulp`, `−3.5`, `3.5`, `−10^9`. -/
def inWide (f64 : Bool) : List UInt64 :=
  if f64 then
    [(-0.5 : Float64).toBits, (-1 : Float64).toBits, (-1 : Float64).toBits - 1, (-2147483648 : Float64).toBits, 0,
      0x8000000000000000, 0x8000000000000001, 1, (-2147483647.5 : Float64).toBits,
      (2147483648 : Float64).toBits - 1, (-3.5 : Float64).toBits, (3.5 : Float64).toBits,
      (-1000000000 : Float64).toBits]
  else
    ([(-0.5 : Float32).toBits, (-1 : Float32).toBits, (-1 : Float32).toBits - 1, (-2147483648 : Float32).toBits, 0,
      0x80000000, 0x80000001, 1, (2147483648 : Float32).toBits - 1, (-3.5 : Float32).toBits,
      (3.5 : Float32).toBits, (-1000000000 : Float32).toBits].map (·.toUInt64))

/-- The precondition of `floorIn lo hi` of one value. -/
abbrev PreIn {R : Type} [ROps R] (lo hi : Int) (x : R) : Prop :=
  ROps.IsFinite x ∧ lo ≤ ROps.floorInt x ∧ ROps.floorInt x < hi

/-- Fails with a message. -/
def fail (m : String) : IO Unit := throw <| IO.userError s!"Host.Floor: {m}"

/-- **One launch of a `floorLoad` kernel at `Float64`**: `runAtPre` with the proof from `callsPre_of_loads`, its
verdict (`expect`), and the bits against the reference semantics. -/
def check64 (name : String) (lo hi : Int) (expect : Host.Verdict) (c : Host.Code (floorLoad lo hi).toKernel Float64)
    (hpre : ∀ (params : Env Float64 (floorLoad lo hi).toKernel.sig.params)
      (bufs : Bufs Float64 (floorLoad lo hi).toKernel.sig.bufs) (gdims : List Nat),
      (∀ j : Int, PreIn lo hi ((Bufs.get .here bufs).read j)) → (floorLoad lo hi).toKernel.CallsPre params bufs gdims)
    (input : List UInt64) : IO Unit := do
  let ys := input.map Float.ofBits
  let xs := vecOf ys
  let n := ys.length
  let ins : Ins Float64 (floorLoad lo hi).toKernel.sig.bufs := (AnyBuf.ofTensor xs, ())
  if h : PreIn lo hi (0 : Float64) ∧ ∀ i : Fin n, PreIn lo hi xs[i] then
    let hp := hpre () (Ins.views _ ins) [n] (AnyBuf.Lemmas.forall_read_ofTensor xs h.1 h.2)
    -- the test of the compiled kernel is this test (`Host.Compiled.Lemmas.test_eq`)
    let v := (Host.Plan.of (floorLoad lo hi).toKernel).test (floorLoad lo hi).toKernel () ins [n] 0 n true
    unless v == expect do fail s!"{name} at Float64: the verdict is {repr v}, not {repr expect}"
    let init : Float64^[n] := Tensor.ofFn fun _ => 0
    let got := c.runAtPre () ins [n] 0 init hp
    let want := (floorLoad lo hi).toKernel.evalTensorAt () ins [n] 0 init
    unless bits64 got == bits64 want do
      fail s!"{name} at Float64: the compiled launch is not the semantics:\n{bits64 got}\n{bits64 want}"
  else fail s!"{name} at Float64: an input does not satisfy the precondition"

/-- One launch of a `floorLoad` kernel at `Float32` (as `check64`). -/
def check32 (name : String) (lo hi : Int) (expect : Host.Verdict) (c : Host.Code (floorLoad lo hi).toKernel Float32)
    (hpre : ∀ (params : Env Float32 (floorLoad lo hi).toKernel.sig.params)
      (bufs : Bufs Float32 (floorLoad lo hi).toKernel.sig.bufs) (gdims : List Nat),
      (∀ j : Int, PreIn lo hi ((Bufs.get .here bufs).read j)) → (floorLoad lo hi).toKernel.CallsPre params bufs gdims)
    (input : List UInt64) : IO Unit := do
  let ys := input.map fun b => Float32.ofBits b.toUInt32
  let xs := vecOf ys
  let n := ys.length
  let ins : Ins Float32 (floorLoad lo hi).toKernel.sig.bufs := (AnyBuf.ofTensor xs, ())
  if h : PreIn lo hi (0 : Float32) ∧ ∀ i : Fin n, PreIn lo hi xs[i] then
    let hp := hpre () (Ins.views _ ins) [n] (AnyBuf.Lemmas.forall_read_ofTensor xs h.1 h.2)
    -- the test of the compiled kernel is this test (`Host.Compiled.Lemmas.test_eq`)
    let v := (Host.Plan.of (floorLoad lo hi).toKernel).test (floorLoad lo hi).toKernel () ins [n] 0 n true
    unless v == expect do fail s!"{name} at Float32: the verdict is {repr v}, not {repr expect}"
    let init : Float32^[n] := Tensor.ofFn fun _ => 0
    let got := c.runAtPre () ins [n] 0 init hp
    let want := (floorLoad lo hi).toKernel.evalTensorAt () ins [n] 0 init
    unless bits32 got == bits32 want do
      fail s!"{name} at Float32: the compiled launch is not the semantics:\n{bits32 got}\n{bits32 want}"
  else fail s!"{name} at Float32: an input does not satisfy the precondition"

/-- **`tileK 16` launched with `runPre`** over `n` points `i / 4` with `s = 1` (cells `0 … 15`): the real test
with the proof gives `.i32In`, and the result is the semantics. -/
def checkTile : IO Unit := do
  let n := 64
  let ins := tileIns n
  let params : Env Float64 (tileK 16).toKernel.sig.params := ((1 : Float64), ())
  let gdims := [n]
  if h : ∀ g < axesSize gdims, PreIn 0 16 (((Bufs.get .here (Ins.views _ ins)).read (g : Int)) * params.1) then
    let hp := tileK_callsPre 16 params (Ins.views _ ins) gdims h
    let v := tileK16.host64.1.test params ins gdims 0 n true
    unless v == .i32In do fail s!"tileK 16: the verdict with the proof is {repr v}, not i32In"
    let init : Float64^[n] := Tensor.ofFn fun _ => 0
    let got := tileK16.host64.runPre params ins gdims init
      (ElemKernel.Lemmas.independent_toKernel _ _ _ _ _) hp
    let want := (tileK 16).toKernel.evalTensor params ins gdims init
    unless bits64 got == bits64 want do fail "tileK 16: runPre is not the semantics"
  else fail "tileK 16: a point does not satisfy the precondition"

/-- **The other proof-taking launches at run time**, at `Float64`, on the inputs of `trunc16`: the update in place
`Code.runInPlacePre` (`trunc16`), the launch and the update in place of a member of a family (`Family.runPre`,
`Family.runInPlacePre`, member `1` of `floorFam`: `floorIn[0, 32]`). Each is the semantics bit for bit, and the
verdict of the test with the proof runs the C (`i32In`). -/
def checkInPlaceFamily : IO Unit := do
  let ys := (in16 true).map Float.ofBits
  let xs := vecOf ys
  let n := ys.length
  let gdims := [n]
  let ins : Ins Float64 (floorLoad 0 16).toKernel.sig.bufs := (AnyBuf.ofTensor xs, ())
  let want := (floorLoad 0 16).toKernel.evalTensorAt () ins gdims 0 xs
  if h : ∀ g < axesSize gdims, PreIn 0 16 ((Bufs.get .here (Ins.views _ ins)).read (g : Int)) then
    -- `Code.runInPlacePre`
    let v := (Host.Plan.of (floorLoad 0 16).toKernel).test (floorLoad 0 16).toKernel () ins gdims 0 n true
    unless v == .i32In do fail s!"runInPlacePre: the verdict is {repr v}, not i32In"
    let got := trunc16.host64.runInPlacePre () ins gdims .here
      (ElemKernel.Lemmas.independent_toKernel _ _ _ _ _) (floorLoad_inPlace 0 16 _ _ _ _)
      (floorLoad_callsPre 0 16 () (Ins.views _ ins) gdims h)
    unless bits64 got == bits64 want do fail "runInPlacePre is not the semantics"
    -- `Family.runPre`, `Family.runInPlacePre` on the member `1`
    have h1 : ∀ g < axesSize gdims, PreIn 0 (16 * 2 ^ 1) ((Bufs.get .here (Ins.views _ ins)).read (g : Int)) :=
      fun g hg => ⟨(h g hg).1, (h g hg).2.1, by have := (h g hg).2.2; omega⟩
    let hp1 := floorLoad_callsPre 0 (16 * 2 ^ 1) () (Ins.views _ ins) gdims h1
    let v1 := (Host.Plan.of (floorFam 1).toKernel).test (floorFam 1).toKernel () ins gdims 0 n true
    unless v1 == .i32In do fail s!"floorFam 1: the verdict is {repr v1}, not i32In"
    let init : Float64^[n] := Tensor.ofFn fun _ => 0
    let gotF := floorFam.host64.runPre 1 () ins gdims init (ElemKernel.Lemmas.independent_toKernel _ _ _ _ _) hp1
    let gotFI := floorFam.host64.runInPlacePre 1 () ins gdims .here
      (ElemKernel.Lemmas.independent_toKernel _ _ _ _ _) (floorLoad_inPlace 0 (16 * 2 ^ 1) _ _ _ _) hp1
    unless bits64 gotF == bits64 want && bits64 gotFI == bits64 want do
      fail "Family.runPre / runInPlacePre is not the semantics"
  else fail "runInPlacePre: an input does not satisfy the precondition"

/-- The inputs of `tileIdx` over `n` points: `xs[i] = i / 4` (`i < 64`), the index table `idx[g] = 63 − g`, the
tile `0, …, 15`. -/
def tileIdxIns : Ins Float64 tileIdx.toKernel.sig.bufs :=
  (AnyBuf.ofTensor (Tensor.ofFn fun i : Fin 64 => (i.val.toFloat / 4 : Float)),
    (AnyBuf.ofInt32 (Tensor.ofFn fun i : Fin 64 => Int32.ofNat (63 - i.val)),
      (AnyBuf.ofTensor (Tensor.ofFn fun i : Fin 16 => (i.val.toFloat : Float)), ())))

/-- **`runAtIn` on a kernel with a precondition and a computed, table-driven argument** (`tileIdx`): the launch
obligation from `tileIdx_callsPre` (a fact about `xs[idx[g]] · s`, decided once), the in-bounds proofs decided by
running the launch; the C runs without bounds tests (`.i64In`) and is the semantics. -/
def checkTileIdx : IO Unit := do
  let n := 64
  let gdims := [n]
  let params : Env Float64 tileIdx.toKernel.sig.params := ((1 : Float64), ())
  let ins := tileIdxIns
  let k := tileIdx.toKernel
  let init : Float64^[n] := Tensor.ofFn fun _ => 0
  let vIn := (tileIdx.host64.1.test params ins gdims 0 n true).to64.withIn
  unless vIn == .i64In do fail s!"tileIdx: the verdict of runAtIn is {repr vIn}, not i64In"
  if h : ∀ g < axesSize gdims, PreIn 0 16
      ((Bufs.get .here (Ins.views _ ins)).read ((Bufs.get (.there .here) (Ins.views _ ins)).read (g : Int)) *
        params.1) then
    if hl : ∀ g < axesSize gdims,
        k.body.GuardedLoadsInBounds k.groupSize gdims params (Ins.views _ ins) g () k.initState then
      if hs : ∀ g < axesSize gdims,
          k.body.StoresInBounds k.sharedSizes (Host.osizes 0 (n / (k.sig.outs.map Ty.width).getD 0 1)) k.groupSize gdims
            params (Ins.views _ ins) g () k.initState then
        let got := tileIdx.host64.runAtIn params ins gdims 0 init
          (tileIdx_callsPre params (Ins.views _ ins) gdims h) hl hs
        let want := k.evalTensorAt params ins gdims 0 init
        unless bits64 got == bits64 want do fail "tileIdx: runAtIn is not the semantics"
      else fail "tileIdx: a store is out of bounds"
    else fail "tileIdx: a load is out of bounds"
  else fail "tileIdx: a point does not satisfy the precondition"

/-- The inputs of `csrBad`: `x = 0, 1, …, 10`, the row pointers `[0, 3, 3, 8, 11]` (rows of 3, 0, 5 and 3
entries, the third over two iterations of the loop). -/
def csrIns : Ins Float64 csrBad.sig.bufs :=
  (AnyBuf.ofTensor (Tensor.ofFn fun i : Fin 11 => (i.val.toFloat : Float64)),
    (AnyBuf.ofInt32 (Tensor.ofFn fun i : Fin 5 => Int32.ofNat #[0, 3, 3, 8, 11][i.val]!), ()))

/-- **`runAtIn` on `csrBad`**: `runAt` keeps the bounds tests (`.i64`); with the in-bounds proofs, decided by
running the launch, the C runs without them (`.i64In`); both are the semantics. -/
def checkCsr : IO Unit := do
  let gdims := [4]
  let m := 16
  let init : Float64^[m] := Tensor.ofFn fun _ => 0
  let c := csrBad.host64
  -- `runAt` branches on exactly this verdict (`let v := (c.test …).to64; if v = .semantics then slowAt … else
  -- trustedCallOfLaunch v …`): `.i64` means that it ran the C with its bounds tests, not the semantics
  let v := (c.1.test () csrIns gdims 0 m).to64
  unless v == .i64 do fail s!"csrBad: the verdict of runAt is {repr v}, not i64"
  if v == .semantics then fail "csrBad: runAt runs the semantics"
  let vIn := (c.1.test () csrIns gdims 0 m true).to64.withIn
  unless vIn == .i64In do fail s!"csrBad: the verdict of runAtIn is {repr vIn}, not i64In"
  let k := csrBad
  if hl : ∀ g < axesSize gdims,
      k.body.GuardedLoadsInBounds k.groupSize gdims () (Ins.views _ csrIns) g () k.initState then
    if hs : ∀ g < axesSize gdims,
        k.body.StoresInBounds k.sharedSizes (Host.osizes 0 (m / (k.sig.outs.map Ty.width).getD 0 1)) k.groupSize gdims ()
          (Ins.views _ csrIns) g () k.initState then
      let got := c.runAtIn () csrIns gdims 0 init (Kernel.Lemmas.callsPre_of_hasPre _ csrBad.hasPre_eq) hl hs
      let plain := c.runAt () csrIns gdims 0 init
      let want := k.evalTensorAt () csrIns gdims 0 init
      unless bits64 got == bits64 want && bits64 plain == bits64 want do
        fail s!"csrBad: runAtIn is not the semantics:\n{bits64 got}\n{bits64 want}"
    else fail "csrBad: a store is out of bounds"
  else fail "csrBad: a load is out of bounds"

/-- **A kernel with a precondition on the pool of threads**: `Code.runPre` and `Code.runInPlacePre` of `floorPar`
(`parallel := true`) on `2^16` points `(i − 2^15) · 37.25` with the team words `1`, `2`, `7`: the bits of the
semantics for every team, and the verdict of the test with the proof runs the C (`i64In`). -/
def checkPar : IO Unit := do
  let n := 65536
  let ys : List Float64 := (List.range n).map fun i => (i.toFloat - 32768) * 37.25
  let xs := vecOf ys
  let gdims := [ys.length]
  let ins : Ins Float64 (floorLoad (-2147483648) 2147483648).toKernel.sig.bufs := (AnyBuf.ofTensor xs, ())
  let want := (floorLoad (-2147483648) 2147483648).toKernel.evalTensorAt () ins gdims 0 xs
  if h : ∀ g < axesSize gdims, PreIn (-2147483648) 2147483648 ((Bufs.get .here (Ins.views _ ins)).read (g : Int)) then
    let hp := floorLoad_callsPre (-2147483648) 2147483648 () (Ins.views _ ins) gdims h
    let v := (Host.Plan.of floorPar.toKernel).test floorPar.toKernel () ins gdims 0 ys.length true
    unless v == .i64In do fail s!"floorPar: the verdict is {repr v}, not i64In"
    let init : Float64^[ys.length] := Tensor.ofFn fun _ => 0
    for team in [1, 2, 7] do
      let got := floorPar.host64.runPre () ins gdims init (ElemKernel.Lemmas.independent_toKernel _ _ _ _ _) hp team
      let gotI := floorPar.host64.runInPlacePre () ins gdims .here
        (ElemKernel.Lemmas.independent_toKernel _ _ _ _ _) (floorLoad_inPlace _ _ _ _ _ _) hp team
      unless bits64 got == bits64 want && bits64 gotI == bits64 want do
        fail s!"floorPar: runPre / runInPlacePre with the team {team} is not the semantics"
  else fail "floorPar: an input does not satisfy the precondition"

/-- **The test** (see the module documentation). -/
def run : IO Unit := do
  check64 "floorIn[0, 16]" 0 16 .i32In trunc16.host64 trunc16.callsPre_of_loads (in16 true)
  check32 "floorIn[0, 16]" 0 16 .i32In trunc16.host32 trunc16.callsPre_of_loads (in16 false)
  check64 "floorIn[0, 2^31]" 0 2147483648 .i64In truncBig.host64 truncBig.callsPre_of_loads (inBig true)
  check32 "floorIn[0, 2^31]" 0 2147483648 .i64In truncBig.host32 truncBig.callsPre_of_loads (inBig false)
  check64 "floorIn[-2^31, 2^31]" (-2147483648) 2147483648 .i64In floorWide.host64 floorWide.callsPre_of_loads
    (inWide true)
  check32 "floorIn[-2^31, 2^31]" (-2147483648) 2147483648 .i64In floorWide.host32 floorWide.callsPre_of_loads
    (inWide false)
  checkTile
  checkInPlaceFamily
  checkPar
  checkTileIdx
  checkCsr
  IO.println ("Host.Floor: floorIn compiled = semantics bit for bit at Float32 and Float64 (runAtPre, verdicts " ++
    "i32In / i64In); tileK 16 by runPre (i32In); runInPlacePre, Family.runPre, Family.runInPlacePre (i32In); " ++
    "floorPar (parallel) by runPre, runInPlacePre on teams 1, 2, 7 (i64In); " ++
    "tileIdx by runAtIn (i64In); csrBad by runAtIn (i64In, runAt i64)")

end NumLean.Tests.KernelLang.Host.Floor
