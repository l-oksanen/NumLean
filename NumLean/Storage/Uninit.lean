/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Buffer.BuildLemmas
public import NumLean.Interface.Host.Buffer

/-!
# `UninitStorage`: storage whose contents do not matter

A function of a buffer whose result does not depend on the contents of the buffer (it overwrites every element
before it reads one: a kernel launch that stores to every position of its output, `Kernel.Covers`) may run on
memory that is not initialised. Such memory is not a value, so it is handed to the function and never returned:

* `Buffer.withUninit m f hf`: `f` of a buffer of `m` elements, where `hf` says that `f` gives the same result for
  any two buffers of `m` elements. Logically `f` of `m * n` zero bytes; at run time `f` of a fresh allocation of
  `m * n` bytes that are not written (`Bytes.allocUninit`). **Trusted** (an `implemented_by`), see its docstring;
* `UninitStorage Ks K`: the class of storages that have it, with the law `withUninit_eq` (it is `f` of any buffer
  of `m` elements); the instance for `Buffer K`.

There are no other theorems here.
-/

@[expose] public section

namespace NumLean

namespace Buffer

variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

/-- Run-time body of `withUninit`: `f` of the `m * n` bytes of a fresh allocation, not written.

**Sound because** the bytes of that allocation, whatever they are, form a value of `ByteArray` of `m * n`
bytes, so the buffer `f` receives is `ofByteArray bs` for some `bs` of that size: a buffer of `m` elements of the
logic (every byte array of the size decodes to `m` elements, by `ByteRepr.read`). By `hf`, `f` of it is `f` of the
buffer of zero bytes, the logical definition. The run-time value is therefore the logical one whatever the bytes
are; the bytes only have to be stable while `f` runs (memory that no one else writes).

**What it rests on besides**: `hf` is a statement about the logical `f`, and the run-time value of `f` is its
logical value on every buffer only if every trusted declaration that `f` reaches computes its logical value. A
broken belief of the library is thereby turned into a read of the memory that was not initialised: `f` that is
constant for the logic only because of `fitsWord` of a storage that is not in memory (`true` at run time,
`false` for the logic, `Storage/HasFlatRepr.lean`) reads what an earlier allocation left there
(NumLeanNativeFalse `uninit/through-fits-word`, pinned in `Tests/Storage/CompiledAgreement.lean`). `withUninit`
adds no belief of its own: with every trusted declaration exact, its run-time value is its logical one. -/
@[inline] unsafe def withUninitImpl {α : Type} (m : Nat) (f : (xs : Buffer K) → xs.size = m → α)
    (_hf : ∀ xs ys hx hy, f xs hx = f ys hy) : α :=
  f (ofByteArray (Bytes.allocUninit (m * n))) lcProof

/-- **`f` of a buffer of `m` elements whose contents do not matter** (`hf`): logically `f` of `m * n` zero bytes,
at run time `f` of a fresh allocation that is not written (`withUninitImpl`, trusted). -/
@[implemented_by withUninitImpl]
def withUninit {α : Type} (m : Nat) (f : (xs : Buffer K) → xs.size = m → α)
    (_hf : ∀ xs ys hx hy, f xs hx = f ys hy) : α :=
  f (ofByteArray (Bytes.zeros (m * n))) (by simp [Nat.mul_div_cancel _ (Nat.pos_of_neZero n)])

end Buffer

/-- **A storage that runs a function whose result does not depend on the contents of its storage on memory that
is not initialised.** `withUninit m f hf` is `f` of any storage of `m` elements (`withUninit_eq`). -/
class UninitStorage (Ks : Type) (K : Type) [ArrayType Ks K] where
  /-- `f` of a storage of `m` elements whose contents do not matter. -/
  withUninit {α : Type} (m : Nat) (f : (xs : Ks) → ArrayType.size xs = m → α)
    (hf : ∀ xs ys hx hy, f xs hx = f ys hy) : α
  /-- It is `f` of any storage of `m` elements. -/
  withUninit_eq {α : Type} (m : Nat) (f : (xs : Ks) → ArrayType.size xs = m → α)
    (hf : ∀ xs ys hx hy, f xs hx = f ys hy) (xs : Ks) (hx : ArrayType.size xs = m) : withUninit m f hf = f xs hx

/-- A `Buffer` gives memory that is not initialised (`Buffer.withUninit`). -/
@[inline] instance {K : Type} {n : Nat} [ByteRepr K n] [NeZero n] : UninitStorage (Buffer K) K where
  withUninit m f hf := Buffer.withUninit m f hf
  withUninit_eq _ _ hf _ hx := hf _ _ _ hx

end NumLean
