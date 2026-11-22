module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr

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
  its logical value (`fitsWord`: `decide …` for the logic, the constant `true` at run time). The attribute computes
  the kernel with the interpreter, so it would print the C of the run-time value and certify it for the kernel of
  the logic. `@[kernel_extern]` refuses it (`Host.Attr.runtimeHazards`).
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

/-! ### `certificate-of-native-kernel` -/

/-- A constant computed through `fitsWord` (the constant `true` at run time). Here its logical value happens to be
the run-time one; NumLeanNativeFalse builds a storage for which it is not (`Certified/NativeKernel.lean`), and the
attribute refuses the reach of such code whatever the value. -/
def nativeC : Int := if fitsWord (#[] : Array Unit) then 1 else 0

/-- A kernel that stores the constant `nativeC`. -/
def nativeK : ElemKernel .real := { sig := { params := [], bufs := [] }, body := .ret (.toReal (.litInt nativeC)) }

/--
error: kernel_extern: the kernel `NumLean.Tests.KernelLang.Host.Forged.nativeK` reaches run-time code whose compiled value is not its logical value ([`NumLean.fitsWord`]): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] nativeK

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
  test0 := fun params ins gdims m => (Host.Plan.of copy.toKernel).test copy.toKernel params ins gdims 0 m
  test0_eq := fun _ _ _ _ => rfl
  call32 := fun out _ _ _ _ _ _ _ => out
  call64 := fun out _ _ _ _ _ _ _ => out

/-- A certificate by choice is no code: the definition does not compile, so no program and no `native_decide`
runs it. -/
noncomputable def forgedByChoice : Host.Compiled Float32 where
  k := copy.toKernel
  plan := fun _ => Host.Plan.of copy.toKernel
  plan_eq := rfl
  lit := Host.Plan.of copy.toKernel
  litOK := fun _ => (Host.Plan.of copy.toKernel).same (Host.Plan.of copy.toKernel)
  litOK_eq := rfl
  test0 := fun params ins gdims m => (Host.Plan.of copy.toKernel).test copy.toKernel params ins gdims 0 m
  test0_eq := fun _ _ _ _ => rfl
  call32 := fun out _ _ _ _ _ _ _ => out
  call64 := fun out _ _ _ _ _ _ _ => out
  cert := Classical.choice inferInstance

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
  IO.println "forged inputs: every launch agrees with the semantics"

end NumLean.Tests.KernelLang.Host.Forged
