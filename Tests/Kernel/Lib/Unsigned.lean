/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util

/-!
# Unsigned integers with modular arithmetic

* `wangHash`: a 32-bit integer hash of the work item index and a seed, as a uniform real in `[0, 1)`: the
  interpreter on host tensors against the same hash written on Lean's `UInt32`, bit for bit. `wangHash_evalAt` states the
  value in every model.
* `xorshift`: a 64-bit generator step with multiplications and shifts that overflow by design.
* `edges`: the operations that C leaves undefined (division and remainder by zero, shifts by the width or more)
  agree with Lean's.
* `scramble`: an index computed with unsigned arithmetic and converted back to `int`.

The same on device tensors, and the 64-bit integer width of the launch of `scramble`, are tested in
NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Unsigned

open NumLean.KernelLang NumLean NumLean.Tests.KernelLang

/-- Wang's 32-bit hash of `gid ^ seed`, scaled to `[0, 1)`. -/
def wangHash : ElemKernel .real := kernel% (seed : u32) =>
  let mut h : u32 := u32(gid) ^^^ seed
  h := (h ^^^ 61) ^^^ (h >>> 16)
  h := h * 9
  h := h ^^^ (h >>> 4)
  h := h * 668265261
  h := h ^^^ (h >>> 15)
  return ureal(h) * 2.3283064365386963e-10

/-- The same hash on Lean's `UInt32`. -/
def wangRef (seed : UInt32) (i : Nat) : UInt32 :=
  let h : UInt32 := UInt32.ofNat i ^^^ seed
  let h : UInt32 := (h ^^^ 61) ^^^ (h >>> (16 : UInt32))
  let h : UInt32 := h * 9
  let h : UInt32 := h ^^^ (h >>> (4 : UInt32))
  let h : UInt32 := h * 668265261
  h ^^^ (h >>> (15 : UInt32))

/-- One step of a 64-bit generator seeded by the index; the high half as a real. -/
def xorshift : ElemKernel .real := kernel% =>
  let mut s : u64 := u64(gid) * 6364136223846793005 + 1442695040888963407
  s := s ^^^ (s >>> 12)
  s := s ^^^ (s <<< 25)
  s := s ^^^ (s >>> 27)
  s := s * 2685821657736338717
  return ureal(narrow(s >>> 32))

def xorshiftRef (i : Nat) : UInt32 :=
  let s : UInt64 := UInt64.ofNat i * 6364136223846793005 + 1442695040888963407
  let s : UInt64 := s ^^^ (s >>> (12 : UInt64))
  let s : UInt64 := s ^^^ (s <<< (25 : UInt64))
  let s : UInt64 := s ^^^ (s >>> (27 : UInt64))
  let s : UInt64 := s * 2685821657736338717
  (s >>> (32 : UInt64)).toUInt32

/-- What C leaves undefined: `/ 0`, `% 0`, a shift by 37 (= 5 modulo 32), and comparisons. -/
def edges : ElemKernel .real := kernel% =>
  let a : u32 := u32(gid) * 2654435761 + 12345
  let z : u32 := a &&& 0
  let q := a / z
  let r := a % z
  let s := a <<< 37
  let t := a >>> 32
  let c : u32 := select(a < 2147483648, 1, 2)
  return ureal(q) + ureal(r) * 2.0 + ureal(s) * 3.0 + ureal(t) * 5.0 + ureal(c)

def edgesRef (i : Nat) : Float :=
  let a : UInt32 := UInt32.ofNat i * 2654435761 + 12345
  let z : UInt32 := a &&& 0
  let c : UInt32 := if a < 2147483648 then 1 else 2
  (a / z).toNat.toFloat + (a % z).toNat.toFloat * 2.0 + (a <<< (37 : UInt32)).toNat.toFloat * 3.0
    + (a >>> (32 : UInt32)).toNat.toFloat * 5.0 + c.toNat.toFloat

/-- A scrambled read: the index is computed with unsigned arithmetic. -/
def scramble : ElemKernel .real := kernel% [x] =>
  let k : u32 := (u32(gid) * 2654435761) % u32(len(x))
  return x[int(k)]

/-- In every model: the hash kernel is the reference hash as a real times `2^-32`. -/
theorem wangHash_evalAt {R : Type} [ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type}
    [NumLean.SmallTensorOps R Rt] (seed : UInt32) (i : Nat) (h : i < 4294967296) :
    wangHash.evalAt (R := R) (seed, ()) () i
      = litNatVal (wangRef seed i).toNat * litSciVal 23283064365386963 true 26 := by
  have e : UInt32.ofNat (((i : Nat) : Int) % 4294967296).toNat = UInt32.ofNat i := by
    congr 1
    omega
  simp only [wangHash, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, RBin.eval, Prim.Lemmas.eval_call,
    EArgs.eval, Lib.uxor, Lib.ushr, Lib.umul, Lib.u32, Lib.ureal, ubin, Expr.ulit, e]
  rfl

def seed : UInt32 := 0x9E3779B9

-- a 32-bit hash: host = the hash on `UInt32`, and its mean is near 1/2
#guard mism64 (host64 wangHash (seed, ()) () 400)
  (Array.ofFn fun (i : Fin 400) => (wangRef seed i.val).toNat.toFloat * 2.3283064365386963e-10) == 0
#guard ((host64 wangHash (seed, ()) () 400).foldl (· + ·) 0 / 400 - 0.5).abs < 0.05
-- a 64-bit generator: host = the generator on `UInt64`
#guard mism64 (host64 xorshift () () 400) (Array.ofFn fun (i : Fin 400) => (xorshiftRef i.val).toNat.toFloat) == 0
-- division by zero and wide shifts: host = Lean's unsigned operations
#guard mism64 (host64 edges () () 400) (Array.ofFn fun (i : Fin 400) => edgesRef i.val) == 0
-- an index computed in `u32` and converted to `int`: host = reference
#guard
  let n := 400
  let x : Float64^[n] := Tensor.ofFn fun i => Util.g64 5 i.val
  mism64 (host64 scramble () (AnyBuf.ofTensor x, ()) n)
    (Array.ofFn fun (i : Fin n) => x.data.toArray[((UInt32.ofNat i.val * 2654435761) % UInt32.ofNat n).toNat]!) == 0

end NumLean.Tests.KernelLang.Unsigned
