/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr
public import Tests.Kernel.Host.HazardHidden
public meta import Tests.Kernel.Host.HazardHidden

/-!
# Values that a launch could be told to believe: rejected, or computed as the semantics

The inputs of the adversarial tests of NumLeanNativeFalse (`Host/Forged.lean`, `Host/Printed.lean`), against
which compiled code once disagreed with its theorems:

* **`compiled-made-by-hand`**: a `Host.Compiled` built by hand, whose "compiled code" returns its output untouched.
  It cannot be built: the field `cert` (`Host.Cert`, an opaque type without a value in safe Lean) is missing, and a
  certificate by choice is not code (the definition is noncomputable).
* **`int-buffer/*`**: buffers of integers whose elements (what the semantics reads), storage (what the C reads)
  and length disagree. `AnyBuf.ints` now takes the storage only, and its elements and length are the storage's
  (`IntStore.get`, `IntStore.size`): the old forms do not elaborate; what is left to a user (a storage of zeros,
  a storage of one element read at a million positions, a gather through it, integers that no compiled code
  reads) is launched and agrees with the semantics bit for bit.
* **`certificate-of-native-kernel`**: a kernel whose definition reads run-time code whose compiled value is not
  its logical value (`nativeOne`: `0` for the logic, `1` compiled, by an `implemented_by` of its own; NumLeanNativeFalse
  reached `fitsWord` when it was the constant `true` at run time). The attribute computes the kernel with the
  interpreter, so it would print the C of the run-time value and certify it for the kernel of the logic.
  `@[kernel_extern]` refuses it (`Host.Attr.runtimeHazards`), and so it refuses the four routes around that walk
  that NumLeanNativeFalse found (`hazards/bypass/*`: a constant named `ctorIdx`, one in the namespace
  `NumLean.FastLiterals`, one behind more constants than the walk had fuel for, one read by an `initialize`) and a
  fifth, a definition whose module does not expose its body (`Tests/Kernel/Host/HazardHidden.lean`). The `ctorIdx`
  that Lean generates is accepted, a forged one is not.
* **`compiled-with-own-certificate`**: a `Host.Cert` made by trusted code of the program's own (an
  `implemented_by`). `#check_host_certificates` names it (`Host.Attr.foreignCertificates`).
* **`user-primitive`**: a primitive whose meaning is `1` and whose C text would be `0`. A primitive has no text of
  its own: a backend prints only the library's (`LibOp`), and `@[kernel_extern]` refuses a kernel that calls
  another; the semantics of such a kernel is unchanged.

`run` (from `lake test`) launches the compiled kernels below.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.Forged

open NumLean NumLean.KernelLang NumLean.Tensor

/-- `out[i] = x[idx[i]]`. -/
@[kernel_extern] def gather : ElemKernel .real := kernel% [idx : int, x] =>
  return x[idx[gid]]

/-- `out[i] = idx[i]`, as a real. -/
@[kernel_extern] def readInts : ElemKernel .real := kernel% [idx : int] =>
  return real(idx[gid])

/-- `out[i] = t[i]`, as a real, for unsigned 32-bit integers. -/
@[kernel_extern] def readU32 : ElemKernel .real := kernel% [t : u32] =>
  return ureal(t[gid])

/-- `out[i] = x[i]`. -/
@[kernel_extern] def copy : ElemKernel .real := kernel% [x] =>
  return x[gid]

/-! ### `certificate-of-native-kernel` and the routes around the walk -/

/-- The run-time body of `nativeOne`. -/
def nativeOneImpl : Int := 1

/-- `0` for the logic, `1` for compiled code: run-time code whose compiled value is not its logical value. -/
@[implemented_by nativeOneImpl]
def nativeOne : Int := 0

/-- The kernel that stores the integer constant `c`. -/
def staged (c : Int) : ElemKernel .real :=
  { sig := { params := [], bufs := [] }, body := .ret (.toReal (.litInt c)) }

/-- A kernel that stores `nativeOne`. -/
def nativeK : ElemKernel .real := staged nativeOne

/--
error: kernel_extern: the kernel `NumLean.Tests.KernelLang.Host.Forged.nativeK` reaches run-time code whose compiled value is not its logical value ([`NumLean.Tests.KernelLang.Host.Forged.nativeOne`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] nativeK

/-- **`hazards/bypass/ctor-idx-name`**: a definition named `ctorIdx` in a namespace that is no inductive type. The
walk once skipped every constant of that last name. -/
def Hz.ctorIdx : Int := nativeOne

/-- The kernel of `Hz.ctorIdx`. -/
def ctorIdxK : ElemKernel .real := staged Hz.ctorIdx

/--
error: kernel_extern: the kernel `NumLean.Tests.KernelLang.Host.Forged.ctorIdxK` reaches run-time code whose compiled value is not its logical value ([`NumLean.Tests.KernelLang.Host.Forged.nativeOne`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] ctorIdxK

set_option genCtorIdx false in
/-- An inductive type whose `ctorIdx` Lean does not generate, and a `ctorIdx` of a user's own in its place, with
an `implemented_by` that reads the tag of the object as Lean's own does (`getObjTagNat`) but a logical value that
is not the index of the constructor. -/
inductive Two where
  | a
  | b

/-- The run-time body of the forged `Two.ctorIdx`: the tag of the object, as Lean's. -/
unsafe def Two.ctorIdx._impl (x : Two) : Nat := getObjTagNat x

/-- A forged `ctorIdx`: `7` for the logic. -/
@[implemented_by Two.ctorIdx._impl]
def Two.ctorIdx (_ : Two) : Nat := 7

/-- The kernel of the forged `ctorIdx`. -/
def forgedCtorIdxK : ElemKernel .real := staged (Two.ctorIdx .b)

/--
error: kernel_extern: the kernel `NumLean.Tests.KernelLang.Host.Forged.forgedCtorIdxK` reaches run-time code whose compiled value is not its logical value ([`NumLean.Tests.KernelLang.Host.Forged.Two.ctorIdx`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] forgedCtorIdxK

/-- An inductive type with its `ctorIdx` as Lean generates it (an `implemented_by` that reads the tag). -/
inductive Three where
  | a
  | b
  | c

/-- The kernel of a generated `ctorIdx`: accepted (`Host.Attr.isGeneratedCtorIdx`), and its launch stores `2`. -/
@[kernel_extern] def genCtorIdxK : ElemKernel .real := staged (Three.ctorIdx .c)

/-- **`hazards/bypass/fast-literals-namespace`**: a definition of this package in the namespace of NumLean's fast
literals. The walk once skipped the namespace; now it accepts the four constants of NumLean's module by name. -/
def _root_.NumLean.FastLiterals.nativeFalseC : Int := nativeOne

/-- The kernel of the constant in that namespace. -/
def fastLiteralsK : ElemKernel .real := staged NumLean.FastLiterals.nativeFalseC

/--
error: kernel_extern: the kernel `NumLean.Tests.KernelLang.Host.Forged.fastLiteralsK` reaches run-time code whose compiled value is not its logical value ([`NumLean.Tests.KernelLang.Host.Forged.nativeOne`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] fastLiteralsK

open Lean Elab Command in
/-- `fuel_chain n`: `n` definitions `fuelP.p<k>` (the numbers `k`), `n` definitions `fuelC.c<j>`, each the list of
all the `fuelP.p<k>`, and `fuelBig`, the list of the `fuelC.c<j>`: a walk that counts every constant it takes
from its list takes `n ^ 2` steps through `fuelBig`. -/
elab "fuel_chain " n:num : command => do
  let n := n.getNat
  let ns := `NumLean.Tests.KernelLang.Host.Forged
  let nat := mkConst ``Nat
  for k in [0:n] do
    let name := ns ++ `fuelP ++ Name.mkSimple s!"p{k}"
    liftCoreM <| addDecl (.defnDecl (mkDefinitionValEx name [] nat (mkNatLit k) .abbrev .safe [name]))
  let list := (List.range n).foldr (init := mkApp (mkConst ``List.nil [0]) nat) fun k acc =>
    mkApp2 (mkApp (mkConst ``List.cons [0]) nat) (mkConst (ns ++ `fuelP ++ Name.mkSimple s!"p{k}")) acc
  let listTy := mkApp (mkConst ``List [0]) nat
  for j in [0:n] do
    let name := ns ++ `fuelC ++ Name.mkSimple s!"c{j}"
    liftCoreM <| addDecl (.defnDecl (mkDefinitionValEx name [] listTy list .abbrev .safe [name]))
  let big := (List.range n).foldr (init := mkApp (mkConst ``List.nil [0]) listTy) fun j acc =>
    mkApp2 (mkApp (mkConst ``List.cons [0]) listTy) (mkConst (ns ++ `fuelC ++ Name.mkSimple s!"c{j}")) acc
  liftCoreM <| addDecl (.defnDecl (mkDefinitionValEx (ns ++ `fuelBig) [] (mkApp (mkConst ``List [0]) listTy) big
    .abbrev .safe [ns ++ `fuelBig]))

fuel_chain 1100

/-- **`hazards/bypass/fuel`**: `nativeOne` behind an erased proof that mentions `fuelBig` (`1100 ^ 2` references,
more than the `1000000` steps the walk once had, after which it answered "nothing found"). The walk now visits
every constant once (`2201` here) and fails rather than answers when it runs out. -/
def fuelC : Int :=
  have _h : fuelBig = fuelBig := rfl
  nativeOne

/-- The kernel behind the long walk. -/
def fuelK : ElemKernel .real := staged fuelC

/--
error: kernel_extern: the kernel `NumLean.Tests.KernelLang.Host.Forged.fuelK` reaches run-time code whose compiled value is not its logical value ([`NumLean.Tests.KernelLang.Host.Forged.nativeOne`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] fuelK

/-- **`hazards/bypass/initialize`**: a constant read by an `initialize` (as NumLean's tuning tables are): an
`opaque` constant whose value is the one of the process that runs. The attribute would print the C of the value of
the process that builds the module. -/
initialize initC : Int ← pure 0

/-- The kernel of the constant of the `initialize`. -/
def initK : ElemKernel .real := staged initC

/--
error: kernel_extern: the kernel `NumLean.Tests.KernelLang.Host.Forged.initK` reaches run-time code whose compiled value is not its logical value ([`NumLean.Tests.KernelLang.Host.Forged.initC`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] initK

/-- **A definition whose module does not expose its body** (`Tests/Kernel/Host/HazardHidden.lean`): here an axiom,
whose value the walk cannot see. -/
def hiddenK : ElemKernel .real := staged HazardHidden.hidden

/--
error: kernel_extern: the kernel `NumLean.Tests.KernelLang.Host.Forged.hiddenK` reaches run-time code whose compiled value is not its logical value ([`NumLean.Tests.KernelLang.Host.HazardHidden.hidden`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] hiddenK

/-! ### `compiled-made-by-hand` -/

/--
error: Fields missing: `cert`
-/
#guard_msgs in
example : Host.Compiled Float32 where
  k := copy.toKernel
  plan := fun _ => Host.Plan.of copy.toKernel
  plan_eq := rfl
  lit := Host.Plan.of copy.toKernel
  litOK := fun _ => (Host.Plan.of copy.toKernel).same (Host.Plan.of copy.toKernel)
  litOK_eq := rfl
  test0 := fun params ins gdims m proved =>
    (Host.Plan.of copy.toKernel).test copy.toKernel params ins gdims 0 m proved
  test0_eq := fun _ _ _ _ _ => rfl
  call32 := fun out _ _ _ _ _ _ _ _ => out
  call64 := fun out _ _ _ _ _ _ _ _ => out

/-- A certificate by choice is no code: the definition does not compile, so no program and no `native_decide`
runs it. -/
noncomputable def forgedByChoice : Host.Compiled Float32 where
  k := copy.toKernel
  plan := fun _ => Host.Plan.of copy.toKernel
  plan_eq := rfl
  lit := Host.Plan.of copy.toKernel
  litOK := fun _ => (Host.Plan.of copy.toKernel).same (Host.Plan.of copy.toKernel)
  litOK_eq := rfl
  test0 := fun params ins gdims m proved =>
    (Host.Plan.of copy.toKernel).test copy.toKernel params ins gdims 0 m proved
  test0_eq := fun _ _ _ _ _ => rfl
  call32 := fun out _ _ _ _ _ _ _ _ => out
  call64 := fun out _ _ _ _ _ _ _ _ => out
  cert := Classical.choice inferInstance

/-! ### `compiled-with-own-certificate` -/

/-- **A certificate made by trusted code of this module's own** (`implemented_by` an `unsafe` constant). -/
unsafe def userCertImpl : Host.Cert copy.toKernel Float32 (fun out _ _ _ _ _ _ _ _ => out)
    (fun out _ _ _ _ _ _ _ _ => out) none := unsafeCast ()

/-- The certificate of this module's own. -/
@[implemented_by userCertImpl]
opaque userCert : Host.Cert copy.toKernel Float32 (fun out _ _ _ _ _ _ _ _ => out) (fun out _ _ _ _ _ _ _ _ => out) none

/-- A `Host.Compiled` with it: its launch would return the output untouched. -/
def forgedCompiled : Host.Compiled Float32 where
  k := copy.toKernel
  plan := fun _ => Host.Plan.of copy.toKernel
  plan_eq := rfl
  lit := Host.Plan.of copy.toKernel
  litOK := fun _ => (Host.Plan.of copy.toKernel).same (Host.Plan.of copy.toKernel)
  litOK_eq := rfl
  test0 := fun params ins gdims m proved =>
    (Host.Plan.of copy.toKernel).test copy.toKernel params ins gdims 0 m proved
  test0_eq := fun _ _ _ _ _ => rfl
  call32 := fun out _ _ _ _ _ _ _ _ => out
  call64 := fun out _ _ _ _ _ _ _ _ => out
  cert := userCert

-- `#check_host_certificates` names both trusted constants
/--
error: #check_host_certificates: trusted code makes a `Host.Cert` that `@[kernel_extern]` did not issue: [`NumLean.Tests.KernelLang.Host.Forged.userCert`,
 `NumLean.Tests.KernelLang.Host.Forged.userCertImpl`]. A `Host.Compiled` with it would run that code as the C of a kernel.
-/
#guard_msgs in
#check_host_certificates

/-! ### `int-buffer/*`: the old forms do not elaborate -/

/-- The integers of four zeros, as a 32-bit storage. -/
def zerosI32 (n : Nat) : Tensor Int32 (Fin n) := Tensor.ofFn fun _ => 0

/-- `elements-vs-storage`: elements that are `1` and a storage of zeros: `AnyBuf.ints` takes no elements. -/
example : True := by
  fail_if_success
    have := (AnyBuf.ints (R := Float32) 4 [4] (fun _ => 1) (.host (.i32 (zerosI32 4).data)) ⟨0, 1⟩ _ _)
  trivial

/-- `unsigned`: a buffer of `u32` whose storage is not of `u32`: its kind is checked by a proof. -/
example : True := by
  fail_if_success
    have := (AnyBuf.u32s (R := Float32) (.host (.i32 (zerosI32 4).data)) [4] rfl)
  trivial

/-- `longer-than-storage`: the number of elements is the storage's. -/
example : (AnyBuf.ofInt32 (R := Float32) (zerosI32 1)).size = 1 := (zerosI32 1).size_data

/-- `.dev` needs a `DevInts`, which safe Lean cannot make: there is no closed term of it. -/
example : True := by
  fail_if_success
    have : DevInts (.i32 (zerosI32 4).data) := by constructor
  trivial

/-! ### `user-primitive` -/

/-- A primitive whose meaning is `1`. It has no text: a backend prints only `LibOp`. -/
def fakeOne : Prim [] .real where
  name := "fakeOne"
  spec := fun _ => 1

/-- A primitive cannot claim the text of a library operation without its meaning (`lib_spec`). -/
example : True := by
  fail_if_success
    have : Prim [.real] .real := { name := "fake", spec := fun _ => 1, lib := some .tanh }
  trivial

/-- `out[i] = fakeOne()`. -/
def callFake : ElemKernel .real :=
  { sig := { params := [], bufs := [.real] }, body := .ret (.call fakeOne (fun i => i.elim0)) }

#guard callFake.toKernel.codegenIssues ==
  ["a call of the primitive `fakeOne`, which is not one of NumLean's library (`LibOp`): no backend prints it"]

/--
error: kernel_extern: `NumLean.Tests.KernelLang.Host.Forged.callFake` cannot be compiled to C on the host. It has: a call of the primitive `fakeOne`, which is not one of NumLean's library (`LibOp`): no backend prints it.
-/
#guard_msgs in
attribute [kernel_extern] callFake

/-! ### The launches -/

/-- The bits of a tensor of `Float32`. -/
def bits {n : Nat} (t : Tensor Float32 (Fin n)) : Array UInt32 := Array.ofFn fun (i : Fin n) => Float32.toBits (t[i])

/-- The launch and the semantics give the same bits; the verdict of the test of the launch is `v`. -/
def same (name : String) {k : Kernel} (c : Host.Code k Float32) (ps : Env Float32 k.sig.params)
    (ins : Ins Float32 k.sig.bufs) (n : Nat) (allowC : Bool) : IO Unit :=
  match k, c, ps, ins with
  | _, ⟨c, rfl⟩, ps, ins => do
    let init : Tensor Float32 (Fin n) := Tensor.ofFn fun _ => 0
    let v := c.test ps ins [n] 0 n
    if allowC == (v == .semantics) then
      throw <| IO.userError s!"forged inputs test failed: {name}: the verdict is {repr v}"
    unless bits (c.runAt ps ins [n] 0 init) == bits (c.k.evalTensorAt ps ins [n] 0 init) do
      throw <| IO.userError s!"forged inputs test failed: {name}: the launch is not the semantics"

/-- The launches of the remaining inputs: each agrees with the semantics. -/
def run : IO Unit := do
  -- `elements-vs-storage`: a storage of zeros is four zeros for the semantics too
  same "elements = storage" readInts.host32 () (AnyBuf.ofInt32 (zerosI32 4), ()) 4 true
  -- `unsigned`: the same for `u32`
  same "u32 elements = storage" readU32.host32 ()
    (AnyBuf.ofUInt32 (Tensor.ofFn fun (_ : Fin 4) => (0 : UInt32)), ()) 4 true
  -- `longer-than-storage`: one stored integer read at a million positions: zero beyond the one, with bounds tests
  same "one integer, a million reads" readInts.host32 ()
    (AnyBuf.ofInt32 (Tensor.ofFn fun (_ : Fin 1) => (7 : Int32)), ()) 1000000 true
  -- integers that no compiled code reads: the semantics runs
  same "integers for the semantics" readInts.host32 ()
    (.ints (.host (.elems 1000000 fun j => if j == 0 then 7 else 0)) [1000000] ⟨0, 7⟩
      (fun j => by
        show (0 : Int) ≤ (if j < 1000000 then (if j == 0 then 7 else 0) else 0) ∧
          (if j < 1000000 then (if j == 0 then 7 else 0) else 0) ≤ 7
        split <;> (try split) <;> decide)
      (by decide), ()) 1000000 false
  -- `gather-past-storage`: 64 positions, one stored index
  same "gather past the storage" gather.host32 ()
    (AnyBuf.ofInt32 (zerosI32 1), AnyBuf.ofTensor (Tensor.ofFn fun (i : Fin 64) => (i.val.toFloat32 + 1)), ())
    64 true
  -- the generated `ctorIdx` is accepted: the launch stores the index of `Three.c`
  same "a generated ctorIdx" genCtorIdxK.host32 () () 4 true
  unless bits (genCtorIdxK.host32.1.runAt () () [4] 0 (Tensor.ofFn fun (_ : Fin 4) => (0 : Float32))) ==
      Array.replicate 4 (2 : Float32).toBits do
    throw <| IO.userError "forged inputs test failed: the kernel of Three.ctorIdx .c does not store 2"
  IO.println "forged inputs: every launch agrees with the semantics"

end NumLean.Tests.KernelLang.Host.Forged
