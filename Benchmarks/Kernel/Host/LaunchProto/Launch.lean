/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Benchmarks.Kernel.Host.LaunchProto.Text

/-!
# The launch through the entry of a kernel

Prototype (`docs/design/kernel-launch.md`): `protoOps`, a `KernelOps R` whose launches of one output hand the tuples of
the launch to the entry of the kernel (`Entry.text`, `LaunchProto/Text.lean`), found in the table of the process
(registered by the module that compiled it, `LaunchProto/Precompile.lean`) or compiled by the JIT. What the entry does
not serve runs as today (`Host.Jit.launchWith`, `Host.Jit.launchNewWith`). It overrides `launchPre` and `launchNewPre`:
a kernel with preconditions runs its compiled code with the proof.

Trusted, as `Host.Jit.Prepared.launch` is: the entry of the text of `k` reads the arguments of the launch from the
tuples of Lean's runtime and its verdict is that of `Host.Plan.test` or safer.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.LaunchProto

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.KernelLang.Host

/-! ### The calls of the entry -/

/-- An array of `n` bytes without contents. -/
@[extern c inline "lean_alloc_sarray(1, #1, #1)"]
unsafe opaque newBytes (n : USize) : ByteArray

/-- The phase `0` of the entry `e`: the context, its second word the verdict, its third the entry. -/
@[extern c inline "({ lean_object* hk_x = #4; uint64_t* hk_y = (uint64_t*)lean_sarray_cptr(hk_x); uint64_t hk_a[6] = { (uint64_t)(size_t)hk_y, (uint64_t)(size_t)#5, (uint64_t)(size_t)#6, (uint64_t)(size_t)#7, #8, #9 }; hk_y[2] = #3; hk_y[1] = ((size_t (*)(size_t, size_t, size_t))#3)((size_t)hk_a, 0, 0); hk_x; })"]
unsafe opaque prepare {α β : Type} (e : USize) (ctx : ByteArray) (params : @& α) (ins : @& β) (gdims : @& List Nat)
  (m o : USize) : ByteArray

/-- A context with the verdict `0`: the launch is not run by compiled code. -/
unsafe def noCtx : ByteArray := ByteArray.mk (Array.replicate 24 0)

/-- The verdict that `prepare` left. -/
@[extern c inline "((uint8_t)((const uint64_t*)lean_sarray_cptr(#1))[1])"]
unsafe opaque verdict (ctx : @& ByteArray) : UInt8

/-- The phase `1` of the entry of the context and the run of the body: the output `out` (owned), which is the storage of the
buffer `inp` of the tuple `ins` (owned) or of none (`inp` the greatest word). The reference that `ins` holds to the
storage of the output is dropped when no one else sees the tuple, so an update in place does not copy. -/
@[extern c inline "({ lean_object* hk_i = #3; lean_object* hk_o = #4; size_t hk_j = #5;
  if (hk_j != ~(size_t)0) { lean_object* hk_t = hk_i; size_t hk_e = 1;
    for (size_t hk_k = 0; hk_k < hk_j; hk_k++) { hk_e &= lean_is_exclusive(hk_t); hk_t = lean_ctor_get(hk_t, 1); }
    lean_object* hk_b = lean_ctor_get(hk_t, 0); hk_e &= lean_is_exclusive(hk_t) & lean_is_exclusive(hk_b);
    if (hk_e && lean_ctor_get(hk_b, 2) == hk_o) { lean_ctor_set(hk_b, 2, lean_box(0)); lean_dec(hk_o); } }
  hk_o = lean_sarray_ensure_exclusive(hk_o); uint64_t* hk_c = (uint64_t*)lean_sarray_cptr(#2);
  uint64_t hk_a[5] = { (uint64_t)(size_t)hk_c, (uint64_t)(size_t)lean_sarray_cptr(hk_o), hk_j, hk_c[1] == 2, #6 };
  uint8_t (*hk_f)(size_t, size_t, size_t) = (uint8_t (*)(size_t, size_t, size_t))((size_t (*)(size_t, size_t, size_t))hk_c[2])((size_t)hk_a, 1, 0);
  hk_f((size_t)(hk_c + 3), 0, (size_t)hk_c[0]); lean_dec(hk_i); hk_o; })"]
unsafe opaque finish {β : Type} (ctx : @& ByteArray) (ins : β) (out : ByteArray) (inp o : USize) : ByteArray

/-! ### The entry of a kernel object -/

/-- What a launch keeps about a kernel object. -/
structure Prepared where
  /-- The kernel. -/
  kern : Kernel
  /-- The entries by precision, and the marks of the precisions without one. -/
  cell : Jit.Cell
  /-- The bytes of the context of a launch. -/
  ctx : USize
  /-- The kernel calls a primitive with a precondition. -/
  pre : Bool

/-- **The entry of the kernel at a precision**: a body that a module registered for the target of the CPU, else one
registered for the default target, else the JIT. `0`: none. -/
@[noinline] unsafe def resolveEntry (c : Prepared) (p : Prec) : BaseIO USize := do
  let t := Jit.theTarget ()
  -- the pieces once for the two targets; the reasons against an entry only on a miss (a registration has none)
  let body := Entry.bodyPiece c.kern p
  let entry := Entry.entryPiece c.kern p Entry.symHole
  let find (t : String) : BaseIO (String × USize) := do
    let txt := Entry.textOf body entry t
    return (txt, ← Jit.find (Jit.tableKey (Jit.hashText txt) t) txt)
  let b ← do
    let (txt, b) ← find t
    if b != 0 then pure b else
    let b0 ← if t.isEmpty then pure 0 else do pure (← find "").2
    if b0 != 0 then pure b0
    else if !(Entry.issues c.kern).isEmpty then pure 0
    else match ← (Jit.resolve "(the entry of a kernel)" p t txt).toBaseIO with
      | .ok b => pure b
      | .error _ => pure 0
  if b != 0 then c.cell.set (Jit.precSlot p) b else c.cell.set (Jit.precSlot p + 4) Jit.noBody
  return b

/-- The entry of a kernel at a precision: one load once resolved. -/
@[inline] unsafe def Prepared.entry (c : Prepared) (p : Prec) : USize :=
  let b := c.cell.peek (Jit.precSlot p)
  if b != 0 then b else
  if c.cell.peek (Jit.precSlot p + 4) == Jit.noBody then 0 else unsafeBaseIO (resolveEntry c p)

/-- What is kept about a kernel object, made once. -/
@[noinline] unsafe def prepared (k : Kernel) : Prepared :=
  Jit.memoForImpl k 0x50524F544F fun _ =>
    { kern := k, cell := Jit.Cell.new "entry" k, ctx := (Entry.ctxBytes k).toUSize, pre := k.hasPre }

/-- The test of a launch: the context that the entry filled, with its verdict. -/
@[noinline, nospecialize] unsafe def begin_ {α β : Type} (k : Kernel) (p : Prec) (params : @& α) (ins : @& β)
    (gdims : @& List Nat) (m o : USize) (proved : Bool) : ByteArray :=
  let c := prepared k
  let e := if c.pre && !proved then 0 else c.entry p
  if e == 0 then noCtx else prepare e (newBytes c.ctx) params ins gdims m o

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **A launch by the entry of the kernel**, `slow ()` when there is none or the test of the launch refuses it. `unsafe`:
nothing here asks for what the entry assumes (the proof of the preconditions when `proved`, stores that do not depend
on their order, an output that is stored to entirely when `out` gives memory without contents). -/
@[inline] unsafe def launchOr (hs : HostScalar R Rs) (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (inp : USize) {m : Nat} (out : Unit → Tensor R (Fin m))
    (proved : Bool) (slow : Unit → Tensor R (Fin m)) : Tensor R (Fin m) :=
  let ctx := begin_ k (Jit.precOf hs.prec) params ins gdims m.toUSize 0 proved
  if verdict ctx == 0 then slow () else
  unsafeCast (finish ctx ins (unsafeCast (out ()) : ByteArray) inp 0)

/-- The storage of a fresh output: without contents when the launch stores to all of it (`covered`). An `m` whose
number of bytes could wrap around takes the fill, which fails to allocate. -/
@[inline] unsafe def fresh (hs : HostScalar R Rs) (covered : Bool) (m : Nat) : Tensor R (Fin m) :=
  if covered && m < 0x1000000000000000 then
    unsafeCast (newBytes (m * (match hs.prec with | .f32 => 4 | .f64 => 8)).toUSize)
  else Tensor.replicate 0

/-! ### The backend

The two safe functions, `launchP` and `launchNewP`, are by definition the launches of `Host.Jit`, and ask for every
proof that their compiled code relies on. -/

/-- The run-time body of `launchP`. -/
@[inline] unsafe def launchPImpl (o : Option (HostScalar R Rs)) (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) (proved : Bool)
    (_hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) : Outs R (OutDecl.sizes ins ds) :=
  match o with
  | none => Jit.dfltLaunch k params ins gdims ds inits h hs
  | some hsc =>
    match ds, inits, h, hs with
    | [.fresh m], (init, ()), h, hs =>
      (launchOr hsc k params ins gdims 0xFFFFFFFFFFFFFFFF (fun _ => init) proved
        (fun _ => (Jit.launchWith o k params ins gdims [.fresh m] (init, ()) h hs).1), ())
    | [.buf j], (), h, hs =>
      (launchOr hsc k params ins gdims j.idx.toUSize (fun _ => (ins.get j).tensor) proved
        (fun _ => (Jit.launchWith o k params ins gdims [.buf j] () h hs).1), ())
    | ds, inits, h, hs => Jit.launchWith o k params ins gdims ds inits h hs

/-- **The launch**, with the proof of the preconditions when `proved`. Trusted: its compiled code `launchPImpl`, which
runs the entry of the kernel, computes it (`docs/design/kernel-launch.md`, decision 3). -/
@[implemented_by launchPImpl]
def launchP (o : Option (HostScalar R Rs)) (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) (proved : Bool)
    (_hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) : Outs R (OutDecl.sizes ins ds) :=
  Jit.launchWith o k params ins gdims ds inits h hs

/-- The run-time body of `launchNewP`. -/
@[inline] unsafe def launchNewPImpl (o : Option (HostScalar R Rs)) (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (ms : List Nat) (covered : Bool)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (hc : covered = true → k.Covers params (Ins.views k.sig.bufs ins) gdims ms) (proved : Bool)
    (_hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) : Outs R ms :=
  match o with
  | none => Jit.dfltLaunchNew k params ins gdims ms covered h hc
  | some hsc =>
    match ms, h, hc with
    | [m], h, hc =>
      (launchOr hsc k params ins gdims 0xFFFFFFFFFFFFFFFF (fun _ => fresh hsc covered m) proved
        (fun _ => (Jit.launchNewWith o k params ins gdims [m] covered h hc).1), ())
    | ms, h, hc => Jit.launchNewWith o k params ins gdims ms covered h hc

/-- **The launch into fresh outputs**, with the proof of the preconditions when `proved`. Trusted as `launchP`. -/
@[implemented_by launchNewPImpl]
def launchNewP (o : Option (HostScalar R Rs)) (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (ms : List Nat) (covered : Bool)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (hc : covered = true → k.Covers params (Ins.views k.sig.bufs ins) gdims ms) (proved : Bool)
    (_hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) : Outs R ms :=
  Jit.launchNewWith o k params ins gdims ms covered h hc

theorem Lemmas.launchP_eq (o : Option (HostScalar R Rs)) (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) (proved : Bool)
    (hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) :
    launchP o k params ins gdims ds inits h hs proved hp = k.evalAll params ins gdims (OutDecl.outs ins ds inits) :=
  (Jit.Lemmas.launchWith_eq o k params ins gdims ds inits h hs).trans
    (KernelOps.launch_eq (self := instKernelOpsDefault) k params ins gdims ds inits h hs)

theorem Lemmas.launchNewP_eq (o : Option (HostScalar R Rs)) (k : Kernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) (ms : List Nat) (covered : Bool)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (hc : covered = true → k.Covers params (Ins.views k.sig.bufs ins) gdims ms) (proved : Bool)
    (hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) :
    launchNewP o k params ins gdims ms covered h hc proved hp = k.evalAll params ins gdims (Outs.zeros ms) :=
  (Jit.Lemmas.launchNewWith_eq o k params ins gdims ms covered h hc).trans
    (KernelOps.launchNew_eq (self := instKernelOpsDefault) k params ins gdims ms covered h hc)

/-- **The backend of the prototype** at the host scalar `o` (not an instance). -/
@[instance_reducible] def opsAt (o : Option (HostScalar R Rs)) : KernelOps R where
  launch k params ins gdims ds inits h hs := launchP o k params ins gdims ds inits h hs false (absurd · Bool.false_ne_true)
  launch_eq k params ins gdims ds inits h hs := Lemmas.launchP_eq o k params ins gdims ds inits h hs false _
  launchNew k params ins gdims ms covered h hc :=
    launchNewP o k params ins gdims ms covered h hc false (absurd · Bool.false_ne_true)
  launchNew_eq k params ins gdims ms covered h hc := Lemmas.launchNewP_eq o k params ins gdims ms covered h hc false _
  launchPre k params ins gdims ds inits h hs hp :=
    ⟨launchP o k params ins gdims ds inits h hs true fun _ => hp, Lemmas.launchP_eq o k params ins gdims ds inits h hs true _⟩
  launchNewPre k params ins gdims ms covered h hc hp :=
    ⟨launchNewP o k params ins gdims ms covered h hc true fun _ => hp,
      Lemmas.launchNewP_eq o k params ins gdims ms covered h hc true _⟩

/-- The backend of the prototype at the scalar of a model. -/
@[instance_reducible] def protoOps (R : Type) {Rs : Type} [RealModelOps R Rs] : KernelOps R :=
  opsAt (TensorKernelOps.hostScalar (Ks := Rs) (K := R))

end NumLean.Benchmarks.Host.LaunchProto
