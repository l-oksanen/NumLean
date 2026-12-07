/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Array.OfFn

/-!
# Families of kernels, built once

A family of kernels `X : Nat → Kernel` (a kernel per number of axes `r`) builds a new kernel object at every
call; why a launch wants one object, see `Kernel.built` (`Run/Launch.lean`). The kernels of the first ranks are
therefore built once, in a table, and the compiled `X` takes them from there. One helper does it for every
family:

* `Cached.table n f`: the values `f 0, …, f (n - 1)` as an array. A family declares its table as a closed
  constant, `def X.table : Array Kernel := Cached.table 9 X`, which the compiled code computes once, when the
  module is initialised;
* `Cached.get t f r`: the entry `r` of the table `t`, and `f r` past its end;
* `Cached.table2 m n f`, `Cached.get2 t f a b`: the same for a family of two numbers (`f a b` for `a < m`, `b < n`),
  or for a family over an enumeration and a number (the enumeration by its `ctorIdx`).

A family then has its cached form and the `@[csimp]` equation that makes the compiled code use it, proved by one
lemma of this file:

```lean
def X.table : Array Kernel := Cached.table 9 X
def X.cached (r : Nat) : Kernel := Cached.get X.table X r
@[csimp] theorem X.Lemmas.eq_cached : @X = @X.cached := Cached.Lemmas.eq_get 9 X
```

For a store kernel `X r` the cached object is its kernel `X.built r := (X r).toKernel`, the object a launch is
given (`StoreKernel.runInPlace … (K := X.built r)`); the store kernel itself is not cached (a launch passes `X r`
only to state the proofs, and the compiled code does not compute it).

* `LazyCached.table`, `LazyCached.get`: the same with entries computed when first read, for the families of the
  kernels of a tree (`Lib/MapLayout.lean` and the other map kernels).

Proof obligations kept here (the `@[csimp]` equations of the families): `Cached.Lemmas.eq_get`,
`Cached.Lemmas.get2_table2`, `LazyCached.Lemmas.get_table`.
-/

@[expose] public section

namespace NumLean.KernelLang

universe u

/-- **The first `n` values of a family**, `f 0, …, f (n - 1)`. A family names its table as a closed constant, so
that the compiled code computes it once. -/
def Cached.table {α : Type u} (n : Nat) (f : Nat → α) : Array α :=
  Array.ofFn (n := n) fun k => f k.val

/-- **`f r` from a table of the first values of `f`**: the entry `r` of `t`, and `f r` past its end. -/
@[inline] def Cached.get {α : Type u} (t : Array α) (f : Nat → α) (r : Nat) : α :=
  if h : r < t.size then t[r] else f r

/-- The values `f a b` for `a < m` and `b < n`: one table `Cached.table n (f a)` per `a`. -/
def Cached.table2 {α : Type u} (m n : Nat) (f : Nat → Nat → α) : Array (Array α) :=
  Array.ofFn (n := m) fun a => Cached.table n (f a.val)

/-- `f a b` from a table of `Cached.table2`, and `f a b` past its end. -/
@[inline] def Cached.get2 {α : Type u} (t : Array (Array α)) (f : Nat → Nat → α) (a b : Nat) : α :=
  if h : a < t.size then Cached.get t[a] (f a) b else f a b

/-! ### Proof obligations: the cached family is the family -/

/-- The entry of the table of `f` is the value of `f`. -/
theorem Cached.Lemmas.get_table {α : Type u} (n : Nat) (f : Nat → α) (r : Nat) :
    Cached.get (Cached.table n f) f r = f r := by
  unfold Cached.get Cached.table
  split
  · simp
  · rfl

/-- **A family is its cached form**: the `@[csimp]` equation of a family `X` with `X.cached r :=
Cached.get X.table X r` and `X.table := Cached.table n X` is `Cached.Lemmas.eq_get n X`. -/
theorem Cached.Lemmas.eq_get {α : Type u} (n : Nat) (f : Nat → α) :
    f = fun r => Cached.get (Cached.table n f) f r :=
  funext fun r => (Cached.Lemmas.get_table n f r).symm

/-- **A family of two numbers is its cached form** (the `@[csimp]` equation of a family of `Cached.table2`). -/
theorem Cached.Lemmas.get2_table2 {α : Type u} (m n : Nat) (f : Nat → Nat → α) (a b : Nat) :
    Cached.get2 (Cached.table2 m n f) f a b = f a b := by
  unfold Cached.get2 Cached.table2
  split
  · simp only [Array.getElem_ofFn]
    exact Cached.Lemmas.get_table n (f a) b
  · rfl

/-! ### `LazyCached`: a table of a family whose entries are computed when first read -/

/-- **The first `n` values of a family, each computed when it is first read**: the lazy counterpart of
`Cached.table`, which computes all its entries when the table is built. A family of the
kernels of a tree is built at a call site, where the tree is a closed term (then the table is computed once, at
the initialisation of the module) or a value of the call (a method of an instance that receives the tree): then
only the kernel of the rank that the launch reads is built. -/
def LazyCached.table {α : Type u} (n : Nat) (f : Nat → α) : Array (Thunk α) :=
  Array.ofFn (n := n) fun k => Thunk.mk fun _ => f k.val

/-- **`f r` from a lazy table of the first values of `f`**: the entry `r` of `t`, and `f r` past its end. The lazy
counterpart of `Cached.get`. -/
@[inline] def LazyCached.get {α : Type u} (t : Array (Thunk α)) (f : Nat → α) (r : Nat) : α :=
  if h : r < t.size then t[r].get else f r

/-- Proof obligation of the launches of a family: the entry of the lazy table of `f` is the value of `f` (the
counterpart of `Cached.Lemmas.get_table`). -/
theorem LazyCached.Lemmas.get_table {α : Type u} (n : Nat) (f : Nat → α) (r : Nat) :
    LazyCached.get (LazyCached.table n f) f r = f r := by
  unfold LazyCached.get LazyCached.table
  split
  · simp only [Array.getElem_ofFn]
    rfl
  · rfl

end NumLean.KernelLang
