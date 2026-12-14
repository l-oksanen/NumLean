/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Benchmarks.Kernel.Host.Common
public import Benchmarks.Kernel.Host.LaunchProto
public import Benchmarks.Kernel.Host.LaunchProtoUse.Extern
public import Benchmarks.Kernel.Host.LaunchProtoUse.Kernels
public import Benchmarks.Kernel.Host.LaunchProtoUse.Registered

/-!
# The prototype of the kernel launch: its measurements

Not a test: `lake build hostLaunchProtoBench && taskset -c CPU .lake/build/bin/hostLaunchProtoBench [launch] [REPS]`.
One thread, `Float64`. The numbers are in `docs/design/kernel-launch.md`.

`launch`: the three launches of `LaunchProtoUse/Kernels.lean` at `n = 1, 1000, 10^6`, today and by the prototype.

* `operands`: `X.launch64`, the launch of `@[kernel_extern]` on the operands themselves (no tuple);
* `extern`: the launch of `@[kernel_extern]` on the tuples at a concrete scalar (`ElemKernel.runHost`, `Code.runNewPre`);
* `typed`, `typed generic`: the call site of `Tensor.ofFnK`, concrete, and generic with `@[jit_precompile Float64]`;
* `jit`: the same launch by the `KernelOps` of the host, today's launch of generic code (for `value` the launch that
  SciLeanAMR writes by hand: `Host.Jit.Prepared.launchOr` with the proof of the precondition);
* `entry`: the same launch by the `KernelOps` of the prototype (`LaunchProto/Launch.lean`).

Every row of a kernel has the bits of the first one (`bits`).
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.LaunchProto

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.Benchmarks.Host

/-! ### `bz` -/

/-- The parameters of the kernel of `bz`. -/
@[inline] def bzParams (nx ny : Nat) (ax ay : Float) : Env Float bz.ofFnK_1.sig.params := ((ny : Int), ax, (nx : Int), ay, ())

/-- The buffers of the kernel of `bz`. -/
@[inline] def bzIns {nx ny : Nat} (Ex Ey Bz : Float^[nx, ny]) : Ins Float bz.ofFnK_1.sig.bufs :=
  (AnyBuf.ofTensor (flatT Bz), AnyBuf.ofTensor (flatT Ey), AnyBuf.ofTensor (flatT Ex), ())

@[noinline] def bzOperands {nx ny : Nat} (ax ay : Float) (Ex Ey Bz : Float^[nx, ny]) : Float^[nx, ny] :=
  (bzK.launch64 (ny : Int) ax (nx : Int) ay (flatT Bz) (flatT Ey) (flatT Ex) nx ny
    (Tensor.replicate 0 : Float^[h(nx, ny).numel])).reindex rfl
@[noinline] def bzExtern {nx ny : Nat} (ax ay : Float) (Ex Ey Bz : Float^[nx, ny]) : Float^[nx, ny] :=
  bzK.runHost bzK.host64 (bzParams nx ny ax ay) (bzIns Ex Ey Bz) (Fin nx × Fin ny)
@[noinline] def bzTyped {nx ny : Nat} (ax ay : Float) (Ex Ey Bz : Float^[nx, ny]) : Float^[nx, ny] := bz ax ay Ex Ey Bz
@[noinline] def bzJit {nx ny : Nat} (ax ay : Float) (Ex Ey Bz : Float^[nx, ny]) : Float^[nx, ny] :=
  bz.ofFnK_1.run (bzParams nx ny ax ay) (bzIns Ex Ey Bz) (Fin nx × Fin ny)
@[noinline] def bzEntry {nx ny : Nat} (ax ay : Float) (Ex Ey Bz : Float^[nx, ny]) : Float^[nx, ny] :=
  letI := protoOps Float
  bz.ofFnK_1.run (bzParams nx ny ax ay) (bzIns Ex Ey Bz) (Fin nx × Fin ny)

/-- `bzEntry` with the proof that a per-element kernel stores to all of its output: no zeros are written first. -/
@[noinline] def bzEntryCovered {nx ny : Nat} (ax ay : Float) (Ex Ey Bz : Float^[nx, ny]) : Float^[nx, ny] :=
  letI := protoOps Float
  (bz.ofFnK_1.toKernel.runNewCovered (bzParams nx ny ax ay) (bzIns Ex Ey Bz) [nx, ny] _
    (ElemKernel.Lemmas.independent_toKernel bz.ofFnK_1 _ _ _ _)
    (ElemKernel.Lemmas.covers_toKernel bz.ofFnK_1 _ _ _)).reindex (J := Fin nx × Fin ny) (by
      simp [axesSize, Ty.outWidth])

/-! ### `upd` -/

@[noinline] def updOperands {n : Nat} (a : Float) (o s : Int) (x : @& Float^[n]) (y : Float^[n]) : Float^[n] :=
  updN.axpy.m1.launchIn64 a o s o s y x n
@[noinline] def updExtern {n : Nat} (l : @& Layout h(n) h(n)) (hl : l.Injective) (a : Float) (x : @& Float^[n])
    (y : Float^[n]) : Float^[n] := Host.tensorRingOps64.tensorAxpy a x l y l hl
@[noinline] def updJit {n : Nat} (l : @& Layout h(n) h(n)) (hl : l.Injective) (a : Float) (x : @& Float^[n])
    (y : Float^[n]) : Float^[n] := updLaunch inferInstance a x l y l hl
@[noinline] def updEntry {n : Nat} (l : @& Layout h(n) h(n)) (hl : l.Injective) (a : Float) (x : @& Float^[n])
    (y : Float^[n]) : Float^[n] := updLaunch (protoOps Float) a x l y l hl

/-! ### `value` -/

/-- The data of a launch of `pointValue 2`: `n` points in one block of `64 × 64` cells. -/
structure ValueData (n : Nat) where
  /-- The parameters. -/
  params : Env Float PointParams
  /-- The buffers. -/
  ins : Ins Float PointBufs

/-- The data. -/
def ValueData.mk' (n : Nat) : ValueData n :=
  let x : Float^[n * 2] := Tensor.ofFn fun i => 64.0 * (Float.ofNat ((i.val * 7919 + 13) % 4001)) / 4002.0
  let perm : Int32^[n] := Tensor.ofFn fun i => Int32.ofNat i.val
  let blk : Int32^[n] := Tensor.ofFn fun _ => 0
  let res : Int32^[1] := Tensor.ofFn fun _ => 64
  let toff : Int32^[1] := Tensor.ofFn fun _ => 0
  let zero2 : Float^[2] := Tensor.replicate 0
  let one1 : Float^[1] := Tensor.replicate 1
  let tiles : Float^[68 * 68] := Host.mk id (68 * 68) 3
  { params := (0, 1, 3, 1.0, 1.0, ())
    ins := (AnyBuf.ofTensor x, AnyBuf.ofInt32 perm, AnyBuf.ofInt32 blk, AnyBuf.ofTensor zero2, AnyBuf.ofTensor one1,
      AnyBuf.ofTensor zero2, AnyBuf.ofInt32 res, AnyBuf.ofInt32 toff, AnyBuf.ofTensor one1, AnyBuf.ofTensor tiles, ()) }

/-- The launch obligation of the data. -/
abbrev ValueData.Pre {n : Nat} (D : ValueData n) : Prop :=
  (pointValue 2 cellBound).toKernel.CallsPre D.params (Ins.views PointBufs D.ins) [n]

/-- The fact about the points that gives it, which is decided. -/
abbrev ValueData.Fits {n : Nat} (D : ValueData n) : Prop :=
  ∀ g < n, ∀ a : Fin 2, FloorPre 0 cellBound (xiOf 2 (Ins.views PointBufs D.ins).1 (Ins.views PointBufs D.ins).2.1
    (Ins.views PointBufs D.ins).2.2.1 (Ins.views PointBufs D.ins).2.2.2.1 (Ins.views PointBufs D.ins).2.2.2.2.1
    (Ins.views PointBufs D.ins).2.2.2.2.2.1 D.params.2.2.2.1 D.params.2.2.2.2.1 D.params.1 g a)

@[noinline] def valueExtern {n : Nat} (D : @& ValueData n) (h : D.Pre) : Float^[n] :=
  let y := valueK2.host64.runPre D.params D.ins [n] (Tensor.replicate 0 : Float^[n])
    (ElemKernel.Lemmas.independent_toKernel (pointValue 2 cellBound) D.params (Ins.views PointBufs D.ins) [n] _) h
  y

/-- The launch that SciLeanAMR writes by hand. -/
@[noinline] def valueJit {n : Nat} (D : @& ValueData n) (h : D.Pre) : Float^[n] :=
  match TensorKernelOps.hostScalar (Ks := Buffer Float) (K := Float) with
  | none => Tensor.replicate 0
  | some hs =>
    (Host.Jit.Prepared.ofKernelMemo (pointValue.built 2)).launchOr hs D.params D.ins [n] 0 10 (Tensor.replicate 0 : Float^[n])
      (fun e => absurd rfl e) true (fun _ => h) 1 (absurd · (Nat.lt_irrefl 1))
      (fun _ => (pointValue.built 2).evalTensorAt D.params D.ins [n] 0 (Tensor.replicate 0)) rfl
@[noinline] def valueEntry {n : Nat} (D : @& ValueData n) (h : D.Pre) : Float^[n] :=
  valueLaunch 2 (protoOps Float) D.params D.ins n h

/-! ### Parts of the launch of `bz` -/

/-- The tuples of a launch of `bz` alone, and the list of the extents. -/
@[noinline] def bzTuples {nx ny : Nat} (ax ay : Float) (Ex Ey Bz : Float^[nx, ny]) :
    Env Float bz.ofFnK_1.sig.params × Ins Float bz.ofFnK_1.sig.bufs × List Nat :=
  (bzParams nx ny ax ay, bzIns Ex Ey Bz, [nx, ny])

/-- `bzEntry` on tuples that are there. -/
@[noinline] def bzEntryOn (nx ny : Nat) (params : @& Env Float bz.ofFnK_1.sig.params)
    (ins : @& Ins Float bz.ofFnK_1.sig.bufs) : Float^[nx, ny] :=
  letI := protoOps Float
  bz.ofFnK_1.run params ins (Fin nx × Fin ny)

/-! ### The rows -/

/-- The time of a call: at a small size the best of many short loops, so that a moment without other programs on
the core is enough; `reps` loops of `25` ms otherwise. -/
@[specialize] def time {α : Type} (reps n : Nat) (init : α) (f : α → α) : IO Float := do
  let (t, _, _) ← if n ≤ 1000 then timeCall (reps * 40) init f (calib := 2e5) (budget := 5e5) else timeCall reps init f
  pure t

/-- The bits of a tensor. -/
def bits {n : Nat} (x : Float^[n]) : Array UInt64 := (Array.finRange n).map fun i => x[i].toBits

/-- A row: the name, the time, whether the bits are those of the first row of the kernel. -/
def row (kernel path : String) (n : Nat) (t : Float) (same : Bool) : IO Unit :=
  IO.println s!"| {kernel} | {path} | {n} | {showNs t} | {if same then "equal" else "DIFFER"} |"

/-- The rows of `bz` on `nx × ny` points. -/
def bzRows (reps nx ny : Nat) : IO Unit := do
  let t (s : Nat) : Float^[nx, ny] := (mk id (h(nx, ny).numel) s : Float^[h(nx, ny).numel]).reindex rfl
  let ex := t 1
  let ey := t 2
  let bz0 := t 3
  let b (f : Float → Float → Float^[nx, ny] → Float^[nx, ny] → Float^[nx, ny] → Float^[nx, ny]) :=
    bits (flatT (f 0.1 0.2 ex ey bz0))
  let ref := b bzOperands
  let go (nm : String) (f : Float → Float → Float^[nx, ny] → Float^[nx, ny] → Float^[nx, ny] → Float^[nx, ny]) : IO Unit := do
    let tm ← time reps (nx * ny) bz0 (f 0.1 0.2 ex ey)
    row "bz" nm (nx * ny) tm (b f == ref)
  go "operands" bzOperands
  go "extern" bzExtern
  go "typed" bzC
  go "typed generic" bzTyped
  go "jit" bzJit
  go "entry" bzEntry
  go "entry, covered" bzEntryCovered
  if nx * ny ≤ 1000 then
    let params := bzParams nx ny 0.1 0.2
    let ins := bzIns ex ey bz0
    let tm ← time reps (nx * ny) (0 : Nat) fun s => s + (bzTuples 0.1 (Float.ofNat s) ex ey bz0).2.2.length
    row "bz" "the tuples alone" (nx * ny) tm true
    let tm ← time reps (nx * ny) (params, 0.0) fun (p, s) => (p, s + first id (flatT (bzEntryOn nx ny p ins)))
    row "bz" "entry, tuples given" (nx * ny) tm true

/-- The rows of `upd` on `n` entries. -/
def updRows (reps n : Nat) : IO Unit := do
  let x : Float^[n] := mk id n 1
  let y : Float^[n] := mk id n 2
  let l : Layout h(n) h(n) := Layout.rowMajor h(n)
  have hl : l.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap h(n)
  let o : Int := (← IO.rand 0 0)
  let s : Int := 1 + (← IO.rand 0 0)
  let ref := bits (updOperands 0.5 o s x y)
  let go (nm : String) (f : Float^[n] → Float^[n]) : IO Unit := do
    let tm ← time reps n y f
    row "upd" nm n tm (bits (f y) == ref)
  go "operands" (updOperands 0.5 o s x)
  go "extern" (updExtern l hl 0.5 x)
  go "jit" (updJit l hl 0.5 x)
  go "entry" (updEntry l hl 0.5 x)

/-- The rows of `value` on `n` points. -/
def valueRows (reps n : Nat) : IO Unit := do
  let D := ValueData.mk' n
  if hf : D.Fits then
    have h : D.Pre := Lemmas.pointValue_callsPre 2 cellBound D.params (Ins.views PointBufs D.ins) [n]
      (fun g hg a => hf g (by simpa [axesSize] using hg) a)
    let D : { D : ValueData n // D.Pre } := ⟨D, h⟩
    let ref := bits (valueExtern D.1 D.2)
    let go (nm : String) (f : (D : ValueData n) → D.Pre → Float^[n]) : IO Unit := do
      -- the data are part of the state, so that the compiler does not take the launch out of the loop
      let tm ← time reps n (D, (0.0 : Float)) fun (D, s) => (D, s + first id (f D.1 D.2))
      row "value" nm n tm (bits (f D.1 D.2) == ref)
    go "extern" fun D h => valueExtern D h
    go "jit" fun D h => valueJit D h
    go "entry" fun D h => valueEntry D h
  else IO.println "value: a point is not in its block"

/-! ### 32-bit against 64-bit integers in the body (`hostLaunchProtoBench width`) -/

/-- A gather through a buffer of integers: `x[idx[gid]]`. -/
def gatherIdx : ElemKernel .real := kernel% [x, idx : int] => return x[idx[gid]]

/-- A scatter through a buffer of integers, in place of `y`: `y[idx[gid]] := x[gid]`. -/
def scatterIdx : StoreKernel where
  sig := { params := [], bufs := [.real, .real, .int] }
  count := .ret (.litInt 1)
  dest := .ret (.load (.there (.there .here)) .gid)
  val := (kernel% (slot loc : int) [y, x, idx : int] => return x[gid]).body

/-- An update through a buffer of integers, in place of `y`: `y[idx[gid]] := y[idx[gid]] + x[gid]`. -/
def scatterAddIdx : StoreKernel where
  sig := { params := [], bufs := [.real, .real, .int] }
  count := .ret (.litInt 1)
  dest := .ret (.load (.there (.there .here)) .gid)
  val := (kernel% (slot loc : int) [y, x, idx : int] => return y[loc] + x[gid]).body

/-- One launch of the entry `e` into the storage `out`, which is no input (`inp` the greatest word) or the input `0`,
and the verdict of its test. -/
@[noinline] unsafe def runEntry {α β : Type} (e : USize) (bytes : USize) (params : @& α) (ins : β) (n : Nat) (inp : USize)
    (out : ByteArray) : ByteArray :=
  finish (prepare e (newBytes bytes) params ins [n] n.toUSize 0) ins out inp 0

/-- The rows of a kernel: the same launch by the body with 64-bit and with 32-bit integers, at a target of the C
compiler, in turn (the best of two rounds of `reps`). -/
unsafe def widthRow {β : Type} (p : KernelLang.Prec) (reps n : Nat) (nm : String) (k : Kernel) (ins : β) (inp : USize) (out : ByteArray) : IO Unit := do
  for t in ["", "avx2,fma"] do
    let get (w : IntW) : IO USize := Host.Jit.resolve nm p t (Entry.text k p t w)
    let e64 ← get .i64
    let e32 ← get .i32
    if e64 == 0 || e32 == 0 then throw <| IO.userError s!"{nm}: no entry"
    let bytes := (Entry.ctxBytes k).toUSize
    let v := verdict (prepare e32 (newBytes bytes) () ins [n] n.toUSize 0)
    let go (e : USize) : IO Float := time reps n out fun o => runEntry e bytes () ins n inp o
    let a ← go e64
    let b ← go e32
    let a := min a (← go e64)
    let b := min b (← go e32)
    let same := runEntry e64 bytes () ins n inp out == runEntry e32 bytes () ins n inp out
    IO.println s!"| {nm} | {if t.isEmpty then "default" else t} | {n} | {if v == 2 then "no" else "yes"} | {showNs a} | {showNs b} | {fmt2 (a / b)} | {if same then "equal" else "DIFFER"} |"

/-- All rows of `width`. `spread`: the indices are a permutation that jumps through the memory, else neighbours
swapped in pairs. -/
unsafe def widthRows (reps n : Nat) (spread : Bool) : IO Unit := do
  let idx : Int32^[n] := Tensor.ofFn fun i => Int32.ofNat (if spread then i.val * 7919 % n else if i.val ^^^ 1 < n then i.val ^^^ 1 else i.val)
  let at_ := if spread then "spread" else "near"
  let none_ : USize := 0xFFFFFFFFFFFFFFFF
  do
    let y : Float^[n] := Host.mk id n 2
    let X : AnyBuf Float .real := AnyBuf.ofTensor (Host.mk id n 1 : Float^[n])
    let Y : AnyBuf Float .real := AnyBuf.ofTensor y
    for (b, I) in [("", AnyBuf.ofInt32Ranged (R := Float) idx), (", any index", AnyBuf.ofInt32 (R := Float) idx)] do
      widthRow .f64 reps n s!"f64 gather {at_}{b}" gatherIdx.toKernel (X, I, ()) none_ (unsafeCast y)
      widthRow .f64 reps n s!"f64 scatter {at_}{b}" scatterIdx.toKernel (Y, X, I, ()) none_ (unsafeCast y)
      widthRow .f64 reps n s!"f64 scatter-add {at_}{b}" scatterAddIdx.toKernel (Y, X, I, ()) none_ (unsafeCast y)
  let y : Float32^[n] := Host.mk Float.toFloat32 n 2
  let X : AnyBuf Float32 .real := AnyBuf.ofTensor (Host.mk Float.toFloat32 n 1 : Float32^[n])
  let Y : AnyBuf Float32 .real := AnyBuf.ofTensor y
  for (b, I) in [("", AnyBuf.ofInt32Ranged (R := Float32) idx), (", any index", AnyBuf.ofInt32 (R := Float32) idx)] do
    widthRow .f32 reps n s!"f32 gather {at_}{b}" gatherIdx.toKernel (X, I, ()) none_ (unsafeCast y)
    widthRow .f32 reps n s!"f32 scatter {at_}{b}" scatterIdx.toKernel (Y, X, I, ()) none_ (unsafeCast y)
    widthRow .f32 reps n s!"f32 scatter-add {at_}{b}" scatterAddIdx.toKernel (Y, X, I, ()) none_ (unsafeCast y)

/-- The time of the first and of the second launch of each kernel in this process (`hostLaunchProtoBench first`): the
first prints the text of the kernel and looks it up. -/
def first : IO Unit := do
  let t (s : Nat) : Float^[2, 2] := (Host.mk id (h(2, 2).numel) s : Float^[h(2, 2).numel]).reindex rfl
  let x : Float^[4] := Host.mk id 4 1
  let l : Layout h(4) h(4) := Layout.rowMajor h(4)
  have hl : l.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap h(4)
  let run {n : Nat} (nm : String) (f : Float → Float^[n]) : IO Unit := do
    for i in [0:2] do
      let t0 ← IO.monoNanosNow
      let s := (bits (f (0.5 + i.toFloat))).size
      let t1 ← IO.monoNanosNow
      IO.println s!"{nm}, launch {i + 1}: {(t1 - t0) / 1000} us ({s})"
  run "bz" fun a => flatT (bzEntry a 0.2 (t 1) (t 2) (t 3))
  run "upd" fun a => updEntry l hl a x x
  let D := ValueData.mk' 4
  if hf : D.Fits then
    have h : D.Pre := Lemmas.pointValue_callsPre 2 cellBound D.params (Ins.views PointBufs D.ins) [4]
      (fun g hg a => hf g (by simpa [axesSize] using hg) a)
    run "value" fun a => if a < 0 then valueExtern D h else valueEntry D h

/-- **The registered entries serve the launches** (`hostLaunchProtoBench check`, run with `NUMLEAN_JIT=off`): launches
so large that the interpreter would stop the program, with the bits of other compiled code or of a loop, and no kernel
that the JIT compiled or loaded. Fails (exit code `1`) otherwise. -/
def check : IO Unit := do
  let n := 200000
  let bad ← IO.mkRef false
  let say (nm : String) (ok : Bool) : IO Unit := do
    IO.println s!"{nm}: {if ok then "equal" else "DIFFER"}"
    unless ok do bad.set true
  let t (s : Nat) : Float^[400, 500] := (Host.mk id (h(400, 500).numel) s : Float^[h(400, 500).numel]).reindex rfl
  say "bz" (bits (flatT (bzEntry 0.1 0.2 (t 1) (t 2) (t 3))) == bits (flatT (bzC 0.1 0.2 (t 1) (t 2) (t 3))))
  let x : Float^[n] := Host.mk id n 1
  let y : Float^[n] := Host.mk id n 2
  let l : Layout h(n) h(n) := Layout.rowMajor h(n)
  have hl : l.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap h(n)
  say "upd" (bits (updEntry l hl 0.5 x y) == bits (updExtern l hl 0.5 x y))
  let D := ValueData.mk' n
  if hf : D.Fits then
    have h : D.Pre := Lemmas.pointValue_callsPre 2 cellBound D.params (Ins.views PointBufs D.ins) [n]
      (fun g hg a => hf g (by simpa [axesSize] using hg) a)
    say "value" (bits (valueEntry D h) == bits (valueExtern D h))
  else
    IO.println "value: a point is not in its block"
    bad.set true
  say "composed" (bits (composed (protoOps Float) x) ==
    (Array.finRange n).map fun i => (x[i] * 2.0 + (x[i] + 1.0)).toBits)
  let compiled ← Host.Jit.count 0
  let loaded ← Host.Jit.count 1
  IO.println s!"compiled {compiled}, loaded {loaded}"
  if (← bad.get) || compiled != 0 || loaded != 0 then
    throw <| IO.userError "check: a launch differs, or an entry was not registered"

end NumLean.Benchmarks.Host.LaunchProto

open NumLean.Benchmarks.Host.LaunchProto in
def main (args : List String) : IO Unit := do
  let reps := (args.tail.head?.bind String.toNat?).getD 10
  if args.head? == some "one" then
    for _ in [0:3] do bzRows reps 1 1; updRows reps 1; valueRows reps 1
    return
  if args.head? == some "width" then
    IO.println "| kernel | target | n | bounds tests | 64-bit | 32-bit | 64 / 32 | bits |\n|---|---|---|---|---|---|---|---|"
    for n in [1000, 1000000] do for spread in [false, true] do unsafe widthRows reps n spread
    return
  if args.head? == some "first" then
    first
    return
  if args.head? == some "check" then
    check
    return
  if args.head? == some "bz" then
    bzRows reps 10 100; bzRows reps 1000 1000
    return
  let load := (← IO.FS.readFile "/proc/loadavg").trimAscii
  IO.println s!"load {load}\n| kernel | path | n | time | bits |\n|---|---|---|---|---|"
  for (nx, ny) in [(1, 1), (10, 100), (1000, 1000)] do bzRows reps nx ny
  for n in [1, 1000, 1000000] do updRows reps n
  for n in [1, 1000, 1000000] do valueRows reps n
