/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean
public meta import NumLean.Meta.CodegenCheck

@[expose] public section

namespace NumLean.Tests.HasFlatReprOfFlatFn

open NumLean NumLean.Tensor NumLean.CodegenCheck

/-! `HasFlatRepr.ofFlatFn` on a three-field `Float` structure whose `ofFlat` is unrolled (every
application of the component function is `inline`, with a literal index). The phantom parameter
`Ks` picks the storage: the same structure over `Buffer Float` and over `Array Float`. -/

structure V3 (Ks : Type) where
  x : Float
  y : Float
  z : Float

namespace V3

variable {Ks : Type}

@[inline] def getFlat (v : V3 Ks) : Fin 3 → Float
  | 0 => v.x
  | 1 => v.y
  | 2 => v.z

@[inline] def ofFlat (f : Fin 3 → Float) : V3 Ks :=
  ⟨inline (f ⟨0, by decide⟩), inline (f ⟨1, by decide⟩), inline (f ⟨2, by decide⟩)⟩

theorem getFlat_ofFlat (f : Fin 3 → Float) (i : Fin 3) : getFlat (ofFlat (Ks := Ks) f) i = f i := by
  fin_cases i <;> rfl

theorem ofFlat_getFlat (v : V3 Ks) : ofFlat (getFlat v) = v := rfl

instance [ArrayType Ks Float] : HasFlatRepr (V3 Ks) Ks 3 :=
  HasFlatRepr.ofFlatFn Ks getFlat ofFlat getFlat_ofFlat ofFlat_getFlat

instance [ArrayType Ks Float] : HasDefaultFlatRepr (V3 Ks) Ks where

end V3

/-! ### `Tensor` of it, over `Buffer Float` and `Array Float` -/

section Storage

variable (Ks : Type) [ArrayType Ks Float]

def mk (i : Nat) : V3 Ks :=
  ⟨i.toFloat, 10.0 * i.toFloat, 100.0 * i.toFloat⟩

def sample (n : Nat) : Tensor (V3 Ks) (Fin n) := Tensor.ofFn fun i => mk Ks i.val

/-- The three components of the element `i` are the ones that were stored. -/
def check (n : Nat) (t : Tensor (V3 Ks) (Fin n)) (f : Nat → Nat) : Bool :=
  (List.finRange n).all fun i =>
    t[i].x == (f i.val).toFloat && t[i].y == 10.0 * (f i.val).toFloat &&
      t[i].z == 100.0 * (f i.val).toFloat

end Storage

-- `Tensor.ofFn`
#guard check (Buffer Float) 5 (sample (Buffer Float) 5) id
#guard check (Array Float) 5 (sample (Array Float) 5) id
#guard ArrayType.size (sample (Buffer Float) 5).data == 15
#guard ArrayType.size (sample (Array Float) 5).data == 15

-- `set`, then `get` (the other elements are unchanged)
#guard
  let t := (sample (Buffer Float) 4).set (2 : Fin 4) (mk (Buffer Float) 7)
  (List.finRange 4).all fun i => t[i].x == (if i.val = 2 then 7.0 else i.val.toFloat) &&
    t[i].y == (if i.val = 2 then 70.0 else 10.0 * i.val.toFloat) &&
    t[i].z == (if i.val = 2 then 700.0 else 100.0 * i.val.toFloat)
#guard
  let t := (sample (Array Float) 4).set (2 : Fin 4) (mk (Array Float) 7)
  (List.finRange 4).all fun i => t[i].x == (if i.val = 2 then 7.0 else i.val.toFloat) &&
    t[i].y == (if i.val = 2 then 70.0 else 10.0 * i.val.toFloat) &&
    t[i].z == (if i.val = 2 then 700.0 else 100.0 * i.val.toFloat)

-- `push`
#guard check (Buffer Float) 5 ((sample (Buffer Float) 4).push (mk (Buffer Float) 4)) id
#guard check (Array Float) 5 ((sample (Array Float) 4).push (mk (Array Float) 4)) id
#guard check (Buffer Float) 1 ((Tensor.ofFn (fun (i : Fin 0) => mk (Buffer Float) i.val)).push
  (mk (Buffer Float) 0)) id

-- `replicate`
#guard check (Buffer Float) 3 (Tensor.replicate (mk (Buffer Float) 6)) (fun _ => 6)
#guard check (Array Float) 3 (Tensor.replicate (mk (Array Float) 6)) (fun _ => 6)

-- `HasFlatRepr.get`/`set` directly on a bare storage
def ks7 : Buffer Float := ArrayType.ofFn 7 fun i => i.val.toFloat

theorem size_ks7 : ArrayType.size ks7 = 7 := by simp [ks7]

def ks7' : Buffer Float :=
  HasFlatRepr.set ks7 3 (⟨-1.0, -2.0, -3.0⟩ : V3 (Buffer Float)) (by rw [size_ks7]; decide)

theorem size_ks7' : ArrayType.size ks7' = 7 := by simp [ks7', size_ks7]

#guard
  let v : V3 (Buffer Float) := HasFlatRepr.get ks7 2 (by rw [size_ks7]; decide)
  v.x == 2.0 && v.y == 3.0 && v.z == 4.0
#guard (List.finRange 7).all fun i => ArrayType.get ks7' i.val (by rw [size_ks7']; exact i.2) ==
  (if 3 ≤ i.val ∧ i.val < 6 then -((i.val - 2 : Nat).toFloat) else i.val.toFloat)

/-! ### Compiled code: one component read per field, no allocation, no closure -/

/-- `t[i].x + t[i].y`. -/
def sumXY {n : Nat} (t : Tensor (V3 (Buffer Float)) (Fin n)) (i : Fin n) : Float :=
  t[i].x + t[i].y

open Lean in
run_meta do
  assertIRLacks ``sumXY ["ctor_", ":= box ", ":= unbox ", "app ", "pap "] (family := true) (boxed := false)

end NumLean.Tests.HasFlatReprOfFlatFn
