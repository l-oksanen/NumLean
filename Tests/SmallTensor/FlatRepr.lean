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

namespace NumLean.Tests.SmallTensorFlatRepr

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.SmallTensor NumLean.CodegenCheck

/-! `HasFlatRepr` of `SmallTensor R s` (`NumLean/SmallTensor/Internal/HasFlatRepr.lean`): the one instance is
found at a variable shape; the storage operations of a `Tensor` of small tensors (`ofFn`, element
read, `set`, `push`, `replicate`, `getComp`) store the components row-major, at `Float` (`h(3)`,
`h(3, 3)` and the packed fallback `h(5, 5)`) and `Float32` (`h(3, 3)`); and the compiled read and
write of an element at a covered shape are straight-line code. -/

/-! ### Instance resolution at a variable shape -/

section Generic

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}
  {Ks : Type}

example [ArrayType Ks R] : HasFlatRepr (SmallTensor R s) Ks s.numel := inferInstance

-- the length is an `outParam`, found by the search
example [ArrayType Ks R] := (inferInstance : HasFlatRepr (SmallTensor R s) Ks _)

example [ArrayType Ks R] [HasDefaultFlatRepr R Ks] : HasDefaultFlatRepr (SmallTensor R s) Ks :=
  inferInstance

example [ArrayType Ks R] [HasDefaultFlatRepr R Ks] {I : Type} {nI : Nat} [IndexType I nI] :
    Type := Tensor (SmallTensor R s) I

/-- A generic element read of a tensor of small tensors. -/
example [ArrayType Ks R] [HasDefaultFlatRepr R Ks] {n : Nat} (t : Tensor (SmallTensor R s) (Fin n))
    (i : Fin n) (j : FinHTuple s) : R := t[i][j]

/-- The flat components are the components at the row-major multi-indices. -/
example [ArrayType Ks R] (x : SmallTensor R s) (k : Nat) (h : k < s.numel) :
    HasFlatRepr.getComp (Ks := Ks) x k h = x[unflatten ⟨k, h⟩] := by simp

end Generic

example : HasFlatRepr (Float^⟦3, 3⟧) (Buffer Float) 9 := inferInstance
example : HasFlatRepr (Float^⟦5, 5⟧) (Array Float) 25 := inferInstance
example : HasDefaultFlatRepr (Float32^⟦3, 3⟧) (Buffer Float32) := inferInstance

/-! ### Storage operations at one shape -/

-- The tests of one shape `s` of scalar `R` (`ofNat : Nat → R` converts a small number exactly),
-- in the namespace `name`: element `j` has row-major component `k` equal to `100 j + k`.
-- Not hygienic: the generated names are used by the guards.
set_option hygiene false in
macro "flat_repr_tests " name:ident R:term ", " ofNat:term ", " s:term ", " k:term : command => `(
namespace $name

abbrev X := SmallTensor $R $s

/-- The small tensor whose row-major component `k` is `100 j + k`. -/
def mk (j : Nat) : X :=
  SmallTensor.ofFn fun i => $ofNat (100 * j + i.val.rowMajorIndex $s)

/-- `x` is `mk j`, read through `get` at the row-major multi-indices. -/
def isMk (x : X) (j : Nat) : Bool :=
  (List.finRange $k).all fun k => x.get (unflatten k) == $ofNat (100 * j + k.val)

/-- `x` is `mk j`, read through `HasFlatRepr.getComp`. -/
def isMkComp (x : X) (j : Nat) : Bool :=
  (List.finRange $k).all fun k =>
    HasFlatRepr.getComp (Ks := Buffer $R) x k.val k.2 == $ofNat (100 * j + k.val)

/-- The storage of `t` holds element `i` at `i * numel s + k`, component `k` row-major, and element
`i` is `mk (f i)`. -/
def isRowMajor {n : Nat} (t : Tensor X (Fin n)) (f : Nat → Nat) : Bool :=
  ArrayType.size t.data == n * $k &&
    (List.finRange n).all fun i => (List.finRange $k).all fun k =>
      if h : i.val * $k + k.val < ArrayType.size t.data then
        ArrayType.get t.data (i.val * $k + k.val) h == $ofNat (100 * f i.val + k.val)
      else false

def t4 : Tensor X (Fin 4) := Tensor.ofFn fun i => mk i.val

-- `Tensor.ofFn`, then the element read and the storage order
#guard (List.finRange 4).all fun i => isMk t4[i] i.val && isMkComp t4[i] i.val
#guard isRowMajor t4 id

-- `set`, then the element read: the other elements are unchanged
#guard
  let t := t4.set (2 : Fin 4) (mk 9)
  let f := fun i => if i = 2 then 9 else i
  (List.finRange 4).all (fun i => isMk t[i] (f i.val)) && isRowMajor t f

-- `push`
#guard
  let t : Tensor X (Fin 5) := t4.push (mk 4)
  (List.finRange 5).all (fun i => isMk t[i] i.val) && isRowMajor t id

-- `replicate`
#guard
  let t : Tensor X (Fin 3) := Tensor.replicate (mk 6)
  (List.finRange 3).all (fun i => isMk t[i] 6) && isRowMajor t fun _ => 6

-- `getComp` of a small tensor
#guard isMkComp (mk 7) 7

end $name)

flat_repr_tests f64s3 Float, Nat.toFloat, h(3), 3
flat_repr_tests f64s33 Float, Nat.toFloat, h(3, 3), 9
flat_repr_tests f64s55 Float, Nat.toFloat, h(5, 5), 25
flat_repr_tests f32s33 Float32, (fun n => n.toUInt64.toFloat32), h(3, 3), 9

/-! ### Compiled code: the read and the write of an element at a covered shape -/

/-- The three components of element `i`: three loads and two additions. -/
def readSum3 {n : Nat} (t : Tensor (Float^⟦3⟧) (Fin n)) (i : Fin n) : Float :=
  t[i][0] + t[i][1] + t[i][2]

/-- Element `i` of a tensor of vectors replaced by `x`. -/
def writeVec3 {n : Nat} (t : Tensor (Float^⟦3⟧) (Fin n)) (i : Fin n)
    (x : Float^⟦3⟧) : Tensor (Float^⟦3⟧) (Fin n) :=
  t.set i x

/-- Element `i` of a tensor of `3 × 3` matrices replaced by `x`. -/
def writeMat33 {n : Nat} (t : Tensor (Float^⟦3, 3⟧) (Fin n)) (i : Fin n)
    (x : Float^⟦3, 3⟧) : Tensor (Float^⟦3, 3⟧) (Fin n) :=
  t.set i x

open Lean in
run_meta do
  let count (s needle : String) := (s.splitOn needle).length - 1
  -- the read: one constructor of loads, folded into three `ureadFloat`s at literal offsets
  assertIRLacks ``readSum3 ["ctor_", "box", "app ", "pap ", "_lam_", "HTuple."] (family := true)
    (boxed := false)
  assertIRHas ``readSum3 ["NumLean.Bytes.ureadFloat"] (family := true) (boxed := false)
  let ir ← irOfFamily ``readSum3 (boxed := false)
  unless count ir "NumLean.Bytes.ureadFloat" == 3 do
    throwError "readSum3: not three reads:\n{ir}"
  -- the write: the generated straight-line writer, one `uwriteFloat` per component, with no loop
  -- (`writeFlatLoop`, `jmp`, `case`), no closure and no call into `HTuple`
  for (d, comps) in [(``writeVec3, 3), (``writeMat33, 9)] do
    assertIRLacks d ["writeFlat", "jmp ", "case ", "_lam_", "app ", "pap ", "HTuple."]
      (family := true) (boxed := false)
    let ir ← irOfFamily d (boxed := false)
    unless count ir "NumLean.Bytes.uwriteFloat" == comps do
      throwError "{d}: not {comps} writes:\n{ir}"

end NumLean.Tests.SmallTensorFlatRepr
