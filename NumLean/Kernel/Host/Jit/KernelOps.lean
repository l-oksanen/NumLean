/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Jit.Launch
public import NumLean.Interface.TensorKernel

/-!
# The host as a backend of code generic in the scalar: `KernelOps` through the JIT

`instKernelOpsHost`: the instance of `KernelOps R` for a scalar with `TensorKernelOps Rs R` (every model,
`RealModelOps R Rs`, has one). So code generic in the scalar that launches kernels (`Tensor.ofFnK`,
`ElemKernel.run`, `Kernel.run`, the operations of `Kernel/Ops/`) finds it, at every scalar.

**Logically it is the interpreter** (`instKernelOpsDefault`): its launches are those of the default instance by
definition, so a statement about generic code is the same at every scalar, and nothing logical mentions the
certificate of a host scalar.

**Its compiled code** (`launchImpl`, `launchNewImpl`, which `@[csimp]` puts in the place of the launches, by the
theorems `Lemmas.launch_eq_impl`, `Lemmas.launchNew_eq_impl`) reads the field `TensorKernelOps.hostScalar` of the
instance of the scalar: at a host scalar (`Float32`, `Float64`, with their certificates) a launch of one output
into a tensor of its own, or into the storage of an input buffer, runs the kernel compiled at run time (the
prepared kernel of the kernel object, `Host.Jit.Prepared.ofKernelMemo`, made once per object; its body compiled
at its first launch, or loaded from the disk cache, `Kernel/Host/Jit/`), through the test of the launch
(`Host.Jit.Prepared.launchOr`); the interpreter otherwise: another scalar (`ℝ`, a scalar of a user), several
outputs, a launch that the test refuses, no compiled code (`NUMLEAN_JIT=off`, no C compiler).

The instance has the priority `100`: below the instances of a backend (default priority), above the interpreter
(`low`). It is imported by the root `NumLean` and not by the modules of the host's own tensor algebra
(`Kernel/Host/Auto.lean`), whose code at the concrete scalars is unchanged.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Jit

open NumLean NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The launch of the interpreter (`instKernelOpsDefault`). -/
@[reducible] def dfltLaunch (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) : Outs R (OutDecl.sizes ins ds) :=
  KernelOps.launch (self := instKernelOpsDefault) k params ins gdims ds inits h hs

/-- The launch into fresh outputs of the interpreter (`instKernelOpsDefault`). -/
@[reducible] def dfltLaunchNew (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) (covered : Bool)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (hc : covered = true → k.Covers params (Ins.views k.sig.bufs ins) gdims ms) : Outs R ms :=
  KernelOps.launchNew (self := instKernelOpsDefault) k params ins gdims ms covered h hc

/-- **The launch of the host** (`KernelOps.launch` of `instKernelOpsHost`): the launch of the interpreter.
Its compiled code is `launchImpl` (`Lemmas.launch_eq_impl`). -/
def launch [TensorKernelOps Rs R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) : Outs R (OutDecl.sizes ins ds) :=
  dfltLaunch k params ins gdims ds inits h hs

/-- **The launch into fresh outputs of the host** (`KernelOps.launchNew` of `instKernelOpsHost`): the launch of
the interpreter. Its compiled code is `launchNewImpl` (`Lemmas.launchNew_eq_impl`). -/
def launchNew [TensorKernelOps Rs R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) (covered : Bool)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (hc : covered = true → k.Covers params (Ins.views k.sig.bufs ins) gdims ms) : Outs R ms :=
  dfltLaunchNew k params ins gdims ms covered h hc

/-- The output `0` of a launch by the JIT into the tensor `init` of its own (`Prepared.launchOr`), `slow` without
compiled code. Logically `slow ()`. -/
@[inline] def jitFresh (hsc : HostScalar R Rs) (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) (slow : Unit → Tensor R (Fin m))
    (hslow : slow () = k.evalTensorAt params ins gdims 0 init) : Tensor R (Fin m) :=
  (Prepared.ofKernelMemo k).launchOr hsc params ins gdims 0 k.sig.bufs.length init (fun e => absurd rfl e) false
    nofun 1 (absurd · (Nat.lt_irrefl 1)) slow hslow

/-- **The launch of the host at the host scalar `o`** (see the module documentation): at a host scalar, one output,
in a tensor of its own or in the storage of an input buffer of reals, by the JIT; the interpreter otherwise.
Logically the interpreter (`Lemmas.launchWith_eq`). -/
def launchWith (o : Option (HostScalar R Rs)) (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) : Outs R (OutDecl.sizes ins ds) :=
  match o with
  | none => dfltLaunch k params ins gdims ds inits h hs
  | some hsc =>
    match ds, inits, h, hs with
    | [.fresh m], (init, ()), h, hs =>
      (jitFresh hsc k params ins gdims init (fun _ => (dfltLaunch k params ins gdims [.fresh m] (init, ()) h hs).1)
        (congrArg Prod.fst (KernelOps.launch_eq (self := instKernelOpsDefault) k params ins gdims [.fresh m]
          (init, ()) h hs)), ())
    | [.buf j], (), h, hs =>
      ((Prepared.ofKernelMemo k).launchOr hsc params ins gdims 0 j.idx (ins.get j).tensor
        (fun _ => ⟨j, rfl, .rfl, hs.1.1⟩) false nofun 1 (absurd · (Nat.lt_irrefl 1))
        (fun _ => (dfltLaunch k params ins gdims [.buf j] () h hs).1)
        (congrArg Prod.fst (KernelOps.launch_eq (self := instKernelOpsDefault) k params ins gdims [.buf j] () h hs)),
        ())
    | ds, inits, h, hs => dfltLaunch k params ins gdims ds inits h hs

/-- **The launch into fresh outputs of the host at the host scalar `o`**: at a host scalar, one output, by the JIT
from the tensor of zeros; the interpreter otherwise. Logically the interpreter (`Lemmas.launchNewWith_eq`). -/
def launchNewWith (o : Option (HostScalar R Rs)) (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (ms : List Nat) (covered : Bool)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (hc : covered = true → k.Covers params (Ins.views k.sig.bufs ins) gdims ms) : Outs R ms :=
  match o with
  | none => dfltLaunchNew k params ins gdims ms covered h hc
  | some hsc =>
    match ms, h, hc with
    | [m], h, hc =>
      (jitFresh hsc k params ins gdims (Tensor.replicate 0)
        (fun _ => (dfltLaunchNew k params ins gdims [m] covered h hc).1)
        (congrArg Prod.fst (KernelOps.launchNew_eq (self := instKernelOpsDefault) k params ins gdims [m] covered h
          hc)), ())
    | ms, h, hc => dfltLaunchNew k params ins gdims ms covered h hc

/-- **The launch of the host at any host scalar is the interpreter.** -/
theorem Lemmas.launchWith_eq (o : Option (HostScalar R Rs)) (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) :
    launchWith o k params ins gdims ds inits h hs = dfltLaunch k params ins gdims ds inits h hs := by
  unfold launchWith
  rcases o with _ | hsc
  · rfl
  · rcases ds with _ | ⟨d, tl⟩
    · rfl
    · cases d <;> rcases tl with _ | _ <;> rfl

/-- **The launch into fresh outputs of the host at any host scalar is the interpreter.** -/
theorem Lemmas.launchNewWith_eq (o : Option (HostScalar R Rs)) (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (ms : List Nat) (covered : Bool)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (hc : covered = true → k.Covers params (Ins.views k.sig.bufs ins) gdims ms) :
    launchNewWith o k params ins gdims ms covered h hc = dfltLaunchNew k params ins gdims ms covered h hc := by
  unfold launchNewWith
  rcases o with _ | hsc
  · rfl
  · rcases ms with _ | ⟨m, _ | ⟨m', tl⟩⟩ <;> rfl

/-- The compiled code of `launch`: `launchWith` at the host scalar of the instance of `TensorKernelOps`. -/
@[inline] def launchImpl [TensorKernelOps Rs R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) : Outs R (OutDecl.sizes ins ds) :=
  launchWith (TensorKernelOps.hostScalar (Ks := Rs) (K := R)) k params ins gdims ds inits h hs

/-- The compiled code of `launchNew`: `launchNewWith` at the host scalar of the instance of `TensorKernelOps`. -/
@[inline] def launchNewImpl [TensorKernelOps Rs R] (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (ms : List Nat) (covered : Bool)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (hc : covered = true → k.Covers params (Ins.views k.sig.bufs ins) gdims ms) : Outs R ms :=
  launchNewWith (TensorKernelOps.hostScalar (Ks := Rs) (K := R)) k params ins gdims ms covered h hc

/-- **The compiled code of the launch of the host is the launch** (`@[csimp]`). -/
@[csimp] theorem Lemmas.launch_eq_impl : @launch = @launchImpl := by
  funext R Rs _ Rt _ _ _ _ k params ins gdims ds inits h hs
  exact (Lemmas.launchWith_eq _ k params ins gdims ds inits h hs).symm

/-- **The compiled code of the launch into fresh outputs of the host is the launch** (`@[csimp]`). -/
@[csimp] theorem Lemmas.launchNew_eq_impl : @launchNew = @launchNewImpl := by
  funext R Rs _ Rt _ _ _ _ k params ins gdims ms covered h hc
  exact (Lemmas.launchNewWith_eq _ k params ins gdims ms covered h hc).symm

/-- **The host as the backend of generic code** (see the module documentation): logically the interpreter
(`instKernelOpsDefault`), its compiled code the JIT at a host scalar. -/
instance (priority := 100) instKernelOpsHost [TensorKernelOps Rs R] : KernelOps R where
  launch := launch
  launch_eq k params ins gdims ds inits h hs :=
    KernelOps.launch_eq (self := instKernelOpsDefault) k params ins gdims ds inits h hs
  launchNew := launchNew
  launchNew_eq k params ins gdims ms covered h hc :=
    KernelOps.launchNew_eq (self := instKernelOpsDefault) k params ins gdims ms covered h hc

/-- **The host at a given host scalar**, as a `KernelOps` (not an instance): the launches `launchWith`,
`launchNewWith` at `o`. For the compiled code of NumLean's own instances at the host scalars (`Kernel/Host/Jit/Map.lean`),
which know their certificate; logically the interpreter. -/
@[instance_reducible] def kernelOpsAt (o : Option (HostScalar R Rs)) : KernelOps R where
  launch := launchWith o
  launch_eq k params ins gdims ds inits h hs :=
    (Lemmas.launchWith_eq o k params ins gdims ds inits h hs).trans
      (KernelOps.launch_eq (self := instKernelOpsDefault) k params ins gdims ds inits h hs)
  launchNew := launchNewWith o
  launchNew_eq k params ins gdims ms covered h hc :=
    (Lemmas.launchNewWith_eq o k params ins gdims ms covered h hc).trans
      (KernelOps.launchNew_eq (self := instKernelOpsDefault) k params ins gdims ms covered h hc)

end NumLean.KernelLang.Host.Jit
