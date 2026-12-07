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
# Store kernels: work items that write to computed locations

* `reverse`: a store kernel whose destination is a formula (`out[n - 1 - gid] := x[gid]`), with its independence
  proved for every launch (`reverse_independent`): what an author proves without a certified structure. Run on
  host tensors (the interpreter) against the reversed array, also with the input tensor as the initial contents.
* The stores in another order: two stores to one location depend on the order (`Stores.runArray`), and the stores
  of an independent launch do not (the theorem `Stores.Lemmas.run_perm`), seen on the host.

`StoreKernel.scatter` and `StoreKernel.rows` with the certified index structures `InjIdx` and `RowPtr` and their
checkers are not in the library yet and are not tested. The launch on device tensors against the specification
(where the output buffer comes from) is tested in NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Stores

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- `out[n - 1 - gid] := x[gid]` over `n = len(x)` work items: the destination is a formula. -/
def reverse : StoreKernel where
  sig := { params := [], bufs := [.real] }
  count := .ret (.litInt 1)
  dest := .ret (.ibin .sub (.ibin .sub (.len .here) (.litInt 1)) .gid)
  val := (kernel% (slot loc : int) [x] => return x[gid]).body

section

variable {R Rs : Type} [ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type}
  [NumLean.SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- The reversal is independent in every launch: the destination `len - 1 - gid` determines `gid`. This is the
whole proof an author writes for a kernel whose destinations are a formula. -/
theorem reverse_independent {n : Nat} (x : R^[n]) (m : Nat) :
    reverse.Independent () (Ins.views reverse.sig.bufs ((↑x, ()) : Ins R [.real])) n m := by
  apply StoreKernel.Lemmas.independent_of_inj
  intro i s i' s' _ hs _ hs' _ e
  have hc : ∀ j, reverse.countAt () (Ins.views reverse.sig.bufs ((↑x, ()) : Ins R [.real])) n j = 1 := fun _ => rfl
  have hd : ∀ j t, reverse.destAt () (Ins.views reverse.sig.bufs ((↑x, ()) : Ins R [.real])) n j t
      = (n : Int) - 1 - (j : Int) := fun _ _ => rfl
  rw [hc] at hs hs'
  rw [hd, hd] at e
  omega

/-- The reversal as a function on tensors, in every model (host, reals, device). -/
def reverseT [KernelOps R] {n : Nat} (x : R^[n]) (init : R^[n]) : R^[n] :=
  reverse.run () ((↑x, ()) : Ins R [.real]) n init (reverse_independent x n)

end

def run : IO Unit := do
  /- a formula for the destination, and an input that is the same tensor as init -/
  let nr := 300
  let xr : Float64^[nr] := Tensor.ofFn fun i => Util.g64 9 i.val
  let init : Float64^[nr] := Tensor.ofFn fun i => 100.0 + Util.g64 55 i.val
  let refR := xr.data.toArray.reverse
  check (mism64 (reverseT xr init).data.toArray refR == 0) "Stores: reverse: the host differs from the reversed array"
  let hr : Float64^[nr] := reverseT xr xr
  check (mism64 hr.data.toArray refR == 0)
    "Stores: reverse with init = input: the host differs from the reversed array"
  check (mism64 xr.data.toArray (Array.ofFn fun i : Fin nr => Util.g64 9 i.val) == 0)
    "Stores: reverse with init = input: the input was changed"
  /- the stores in another order: the theorem `Stores.Lemmas.run_perm`, seen on the host -/
  let stores := reverse.stores (R := Float64) () (Ins.views reverse.sig.bufs ((↑xr, ()) : Ins Float64 [.real])) nr
  check (stores.length == nr) s!"Stores: reverse issues {stores.length} stores"
  let fwd := Stores.runArray stores init.data.toArray
  let back := Stores.runArray stores.reverse init.data.toArray
  check (mism64 fwd refR == 0 && mism64 back refR == 0)
    "Stores: the stores of reverse in the reverse order give another array"
  -- and without independence the order matters: two work items that name the same location
  let clash : List (Int × Float64) := [(1, 10.0), (1, 20.0)]
  check ((Stores.runArray clash #[0.0, 0.0, 0.0]) != (Stores.runArray clash.reverse #[0.0, 0.0, 0.0]))
    "Stores: two stores to one location do not depend on the order"

#eval run

end NumLean.Tests.KernelLang.Stores
