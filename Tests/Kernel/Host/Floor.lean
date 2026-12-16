/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.Kernel.Codegen.Floor
public import Tests.Kernel.Host.Util
public meta import Tests.Kernel.Codegen.Floor

/-!
# Launches of kernels with preconditions: `floorIn` compiled, bit for bit

The launches of `KernelOps` that take a proof of the launch obligation (`Kernel.CallsPre`: `launchPre`), by the host's
`KernelOps`, on kernels that call `Lib.floorIn` (`NumLean/Kernel/Lib/Floor.lean`):

* **the compiled conversion is the floor**, bit for bit at `Float32` and `Float64` (`run`): `floorIn[0, 16]`
  (`LibOp.truncI32`) on `0`, `-0`, exact integers, `16 − ulp`, subnormals, halves; `floorIn[0, 2^31]` on
  `2^31 − ulp` and large integers; `floorIn[-2^31, 2^31]` (`LibOp.floorI32`) on `−0.5`, `−1`, `−1 + ulp`, `−2^31`,
  negative subnormals and the same positive inputs. The proof is from `floorLoad_callsPre` (every element of the input satisfies
  the precondition, decided once), each launch into a fresh output and in place (`floorLoad_inPlace`), and the verdict of its
  test is checked to run the C without bounds tests;
* **an argument computed in the kernel**: `tileK 16` (`Tests/Kernel/Codegen/Floor.lean`), with a lemma about its body
  (`tileK_callsPre`), and `tileIdx` (`tile[floorIn[0, 16](xs[idx[gid]] * s)]`, through an index table: the C keeps its bounds
  tests);
* **on the pool of threads** (`checkPar`): `2^16` points, enough work for a team;
* **`csrBad`** (gap 21 of SciLeanAMR, `NUMLEAN_GAPS.md`: a CSR row loop that `Kernel.boundsWhen` cannot bound): every access is
  inside (decided by running the launch, `Machine/InBoundsDecidable.lean`), the C keeps its bounds tests, the result is the
  semantics;
* at elaboration: the message of a launch without a proof (`Host.whySemantics`).

The stop of a launch without a proof (and the semantics under `NUMLEAN_ALLOW_SEMANTICS=1`) is the case `pre` of
`Tests/Kernel/Host/SemanticsStop.lean`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.Floor

open NumLean NumLean.KernelLang NumLean.Tensor NumLean.Tests.KernelLang.Codegen.Floor
open NumLean.Tests.KernelLang.Host (PrecOps Tally p32 p64 same check)

/-! ## The kernels -/

/-- `floorIn[lo, hi]` on a load of the input. -/
def floorLoad (lo hi : Int) : ElemKernel .real := kernel% [xs] =>
  return real(floorIn[↑(lo), ↑(hi)](xs[gid]))

/-- **A table-driven cell lookup**: the entry of `tile` at `⌊xs[idx[gid]] · s⌋ ∈ [0, 16)`; the argument of the
call is computed from a load through an index table. -/
def tileIdx : ElemKernel .real := kernel% (s : real) [xs, idx : int, tile] =>
  return tile[floorIn[0, 16](xs[idx[gid]] * s)]

/-- **A CSR row loop** (`csrBad` of SciLeanAMR's `spike/block:SciLeanAMRSpike/Repro.lean`, gap 21a): the analysis
does not know that `ptr` is non-decreasing, so `Kernel.boundsWhen` asks `erange(ptr) ≤ 3` and the launch keeps
its bounds tests. -/
def csrBad : Kernel := kernel% [x, ptr : int] -> [y] shared [t[4]] items 4 =>
  let g0 := ptr[gid]
  let g1 := ptr[gid + 1]
  for q in [0 : (g1 - g0 + 3) / 4] do
    let g := g0 + lid + q * 4
    if g < g1 then
      t[lid] := x[g]
  syncgroup
  y[gid * 4 + lid] := t[lid]

-- the obligation of `floorLoad` is a fact about the loaded elements, that of `tileK`, which computes the argument, is not
#guard (floorLoad 0 16).toKernel.preLoads.isSome
#guard (tileK 16).toKernel.preLoads.isNone
#guard !csrBad.hasPre

-- a launch without the proof: the reason names the launches that take one
/-- info: the kernel calls primitives with preconditions (floorIn), whose calls the test of a launch does not check: launch it with a proof of `Kernel.CallsPre` (`KernelOps.launchPre`, `launchNewPre`) -/
#guard_msgs in #eval IO.println (Host.whySemantics (tileK 16).toKernel ((0.25 : Float), ()) (tileIns 64) [64] [64] false)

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

/-- A tensor from a list. -/
def vecOf {X Xs : Type} [HasDefaultFlatRepr X Xs] [ArrayType Xs X] (xs : List X) : Tensor X (Fin xs.length) :=
  Tensor.ofFn fun i => xs[i]

/-- The inputs of `floorIn[0, 16]` at one precision, from their bits: `0`, `-0`, the integers `1, 2, 7, 15`, `16 − ulp`,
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

/-- The inputs of `floorIn[0, 2^31]`: `0`, `-0`, `2^31 − ulp`, `2^30`, `10^9`, `12345.5`, a subnormal. -/
def inBig (f64 : Bool) : List UInt64 :=
  if f64 then
    [0, 0x8000000000000000, (2147483648 : Float64).toBits - 1, (1073741824 : Float64).toBits,
      (1000000000 : Float64).toBits, (12345.5 : Float64).toBits, 1]
  else
    ([0, 0x80000000, (2147483648 : Float32).toBits - 1, (1073741824 : Float32).toBits,
      (1000000000 : Float32).toBits, (12345.5 : Float32).toBits, 1].map (·.toUInt64))

/-- The inputs of `floorIn[-2^31, 2^31]`: `−0.5`, `−1`, `−1 + ulp`, `−2^31`, `0`, `-0`, the smallest negative and positive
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

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] [HasHostScalar R Rs]

/-- **One launch with the proof of its obligation** (`KernelOps.launchPre`) of a per-element kernel, from the contents `init`
of a tensor or, with `j`, into the buffer `j`: the verdict of its test, interpreted and by the entry, is `expect`, and the bits
are those of the reference semantics. -/
def checkPre (X : PrecOps R) (name : String) (k : ElemKernel .real) (expect : Host.Verdict)
    (params : Env R k.toKernel.sig.params) (ins : Ins R k.toKernel.sig.bufs) (n : Nat)
    (hp : k.toKernel.CallsPre params (Ins.views _ ins) [n])
    (j : Option { j : Var k.toKernel.sig.bufs .real //
      k.toKernel.InPlace params (Ins.views _ ins) [n] j.idx (ins.get j).size } := none) : IO Unit := do
  let some hs := HasHostScalar.hostScalar (R := R) (Rs := Rs) | fail "no host scalar"
  let init : R^[n] := Tensor.ofFn fun _ => X.ofFloat 0
  let v := Host.verdict k.toKernel params ins [n] [n] true
  let w := JitCore.entryVerdict (Host.Jit.Prepared.ofKernelMemo k.toKernel) hs params ins [n] (ms := [n]) (init, ()) true
  unless v == expect && w == JitCore.verdictWord v do
    fail s!"{name} at {X.name}: the verdict is {repr v}, that of the entry {w}, expected {repr expect}"
  let got : Outs R [n] := (KernelOps.launchPre k.toKernel params ins [n] [.fresh n] (init, ())
    (ElemKernel.Lemmas.independent_toKernel k params (Ins.views _ ins) [n] n) ⟨trivial, List.nodup_nil⟩ hp).val
  same X name got.1 (k.toKernel.evalTensorAt params ins [n] 0 init)
  if let some ⟨j, hj⟩ := j then
    let got : Outs R [(ins.get j).size] := (KernelOps.launchPre k.toKernel params ins [n] [.buf j] ()
      (ElemKernel.Lemmas.independent_toKernel k params (Ins.views _ ins) [n] _) ⟨⟨hj, trivial⟩, by simp [OutDecl.bufIdxs]⟩ hp).val
    same X s!"{name}, in place" got.1 (k.toKernel.evalTensorAt params ins [n] 0 (ins.get j).tensor)

/-- **The launches of `floorLoad lo hi`** on the entries `ys`, into a fresh output and in place. -/
def checkLoad (lo hi : Int) (X : PrecOps R) [DecidablePred (PreIn (R := R) lo hi)] (ys : List R) : IO Unit := do
  let n := ys.length
  let xs := vecOf ys
  let ins : Ins R (floorLoad lo hi).toKernel.sig.bufs := (AnyBuf.ofTensor xs, ())
  if h : ∀ g < axesSize [n], PreIn lo hi ((Bufs.get .here (Ins.views _ ins)).read (g : Int)) then
    checkPre X s!"floorIn[{lo}, {hi}]" (floorLoad lo hi) .i64In () ins n (floorLoad_callsPre lo hi () (Ins.views _ ins) [n] h)
      (some ⟨.here, floorLoad_inPlace lo hi _ _ _ _⟩)
  else fail s!"floorIn[{lo}, {hi}] at {X.name}: an input does not satisfy the precondition"

end

/-- **`tileK 16`** over `64` points `i / 4` with `s = 1` (cells `0 … 15`). -/
def checkTile : IO Unit := do
  let ins := tileIns 64
  let params : Env Float64 (tileK 16).toKernel.sig.params := ((1 : Float64), ())
  if h : ∀ g < axesSize [64], PreIn 0 16 (((Bufs.get .here (Ins.views _ ins)).read (g : Int)) * params.1) then
    checkPre p64 "tileK 16" (tileK 16) .i64In params ins 64 (tileK_callsPre 16 params (Ins.views _ ins) [64] h)
  else fail "tileK 16: a point does not satisfy the precondition"

/-- The inputs of `tileIdx` over `n` points: `xs[i] = i / 4` (`i < 64`), the index table `idx[g] = 63 − g`, the
tile `0, …, 15`. -/
def tileIdxIns : Ins Float64 tileIdx.toKernel.sig.bufs :=
  (AnyBuf.ofTensor (Tensor.ofFn fun i : Fin 64 => (i.val.toFloat / 4 : Float)),
    (AnyBuf.ofInt32 (Tensor.ofFn fun i : Fin 64 => Int32.ofNat (63 - i.val)),
      (AnyBuf.ofTensor (Tensor.ofFn fun i : Fin 16 => (i.val.toFloat : Float)), ())))

/-- **`tileIdx`**: the launch obligation is a fact about `xs[idx[g]] · s`, decided once. -/
def checkTileIdx : IO Unit := do
  let params : Env Float64 tileIdx.toKernel.sig.params := ((1 : Float64), ())
  let ins := tileIdxIns
  if h : ∀ g < axesSize [64], PreIn 0 16
      ((Bufs.get .here (Ins.views _ ins)).read ((Bufs.get (.there .here) (Ins.views _ ins)).read (g : Int)) *
        params.1) then
    checkPre p64 "tileIdx" tileIdx .i64In params ins 64 (tileIdx_callsPre params (Ins.views _ ins) [64] h)
  else fail "tileIdx: a point does not satisfy the precondition"

/-- The inputs of `csrBad`: `x = 0, 1, …, 10`, the row pointers `[0, 3, 3, 8, 11]` (rows of 3, 0, 5 and 3
entries, the third over two iterations of the loop). -/
def csrIns : Ins Float64 csrBad.sig.bufs :=
  (AnyBuf.ofTensor (Tensor.ofFn fun i : Fin 11 => (i.val.toFloat : Float64)),
    (AnyBuf.ofInt32 (Tensor.ofFn fun i : Fin 5 => Int32.ofNat #[0, 3, 3, 8, 11][i.val]!), ()))

/-- **`csrBad`**: every load and store is inside its buffer, decided by running the launch; the analysis cannot bound it, so the
launch keeps the bounds tests (`.i64`). -/
def checkCsr : IO Unit := do
  let k := csrBad
  if ∀ g < axesSize [4], k.body.GuardedLoadsInBounds k.groupSize [4] () (Ins.views _ csrIns) g () k.initState then
    unless ∀ g < axesSize [4], k.body.StoresInBounds k.sharedSizes (Host.elemsDown (k.sig.outs.map Ty.width) [16]) k.groupSize
        [4] () (Ins.views _ csrIns) g () k.initState do
      fail "csrBad: a store is out of bounds"
  else fail "csrBad: a load is out of bounds"
  check (← Tally.new) p64 "csrBad" k () csrIns [4] (m := 16) (Tensor.ofFn fun _ => 0) true (expect := some .i64)

/-- **On the pool of threads**: `floorIn[-2^31, 2^31]` on `2^16` points `(i − 2^15) · 37.25`. -/
def checkPar : IO Unit :=
  checkLoad (-2147483648) 2147483648 p64 ((List.range 65536).map fun i => (i.toFloat - 32768) * 37.25)

/-- **The test** (see the module documentation). -/
def run : IO Unit := do
  let f32 (input : List UInt64) : List Float32 := input.map fun b => Float32.ofBits b.toUInt32
  checkLoad 0 16 p64 ((in16 true).map Float.ofBits)
  checkLoad 0 16 p32 (f32 (in16 false))
  checkLoad 0 2147483648 p64 ((inBig true).map Float.ofBits)
  checkLoad 0 2147483648 p32 (f32 (inBig false))
  checkLoad (-2147483648) 2147483648 p64 ((inWide true).map Float.ofBits)
  checkLoad (-2147483648) 2147483648 p32 (f32 (inWide false))
  checkTile
  checkTileIdx
  checkPar
  checkCsr
  IO.println ("Host.Floor: floorIn compiled = semantics bit for bit at Float32 and Float64 (KernelOps.launchPre, fresh and in " ++
    "place, one thread and a team); tileK 16 and tileIdx with a computed argument; csrBad with its bounds tests")

end NumLean.Tests.KernelLang.Host.Floor
