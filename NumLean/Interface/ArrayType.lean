/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Data.Nat.Block

/-!
# `ArrayType`: unsized array storage

`ArrayType Ks K` says that `Ks` stores a sequence of elements of `K`. The storage is *unsized*: a
value `xs : Ks` has a `size xs : Nat`, a Prop-level fact, never a type index; indices carry bound
proofs (`get xs i (h : i < size xs)`, `uget xs (i : USize) (h : i.toNat < size xs)`). Sizes that
must be stable are stated on `Tensor`, where the size is in the type.

The laws are part of the class, with no `Ops`/`Lawful` split: they are about moving elements around, not
about arithmetic, and hold for every element type. They are stated against the specification view
`toArray : Ks → Array K`, which together with `ofArray` is a bijection (`toArray_ofArray`,
`ofArray_toArray`), so two storages are equal when their `toArray`s are (`ArrayType.ext_toArray`).
Instances: `Array K` (the specification storage, used at `ℝ` and `ℂ`) and `Buffer K` for every
`ByteRepr K`, listed in `NumLean/Interface/Host.lean`. The lemmas (`ext_toArray`, `size_set`, `get_set_eq`, …) are
in `NumLean/Interface/ArrayTypeLemmas.lean`.

The operations are the ones that have a fast `USize`/in-place implementation in `Buffer`: `get`,
`uget`, `set`, `uset`, `push`, `pop`, `append`, `swap`, `replicate`, `emptyWithCapacity`, `reserve`,
`copyRange` (replace a run of elements by a run of another storage: one `memcpy` for `Buffer`),
`ofFn` and the blockwise `ofFnBlocks`. `uset`, `set` and the other updates (`copyRange` included) are
in place when the storage is exclusive.

Storage and tensor operations are pure functions, so the compiler may evaluate a closed expression
wherever it likes: it may hoist it out of a monadic action (`pure (x + y)` inside a measured region
is computed before it), or evaluate a constant expression once at initialisation. A backend with
observable side effects (counters, queue profiling) must route the operands through the monad, for
example an `IO.Ref`, to fix the evaluation point. In-place updates happen only when the value is
exclusive at its last use.
-/

@[expose] public section

namespace NumLean

universe u w

namespace ArrayType

/-- The flat function of `ofFnBlocks`: element `k` is component `k % w` of the block value
`f (k / w)`. -/
def flatten {n w : Nat} {α : Type} {K : Type _} (f : Fin n → α) (g : α → Fin w → K)
    (k : Fin (n * w)) : K :=
  g (f ⟨k.val / w, Nat.div_lt_of_lt_mul_comm k.2⟩) ⟨k.val % w, Nat.mod_lt_of_lt_mul k.2⟩


end ArrayType

/-- `Ks` stores a sequence of `K`s: operations with their laws against `toArray`.

The specification is the view `toArray : Ks → Array K` (there is no `Vector` specification file for
this class): each operation says what it does to `toArray xs`, and its law field (`get_eq`,
`toArray_set`, `toArray_push`, …) states it. The host instances, at `Array K` and `Buffer K`, are
listed in `NumLean/Interface/Host.lean`. -/
class ArrayType (Ks : Type u) (K : outParam (Type w)) where
  /-- The specification view. -/
  toArray : Ks → Array K
  /-- The storage holding the elements of the array, in order: the inverse of `toArray`
  (`toArray_ofArray`, `ofArray_toArray`). -/
  ofArray : Array K → Ks
  toArray_ofArray (a : Array K) : toArray (ofArray a) = a
  ofArray_toArray (xs : Ks) : ofArray (toArray xs) = xs

  /-- The number of elements: the size of the view (`size_eq`). -/
  size : Ks → Nat
  size_eq (xs : Ks) : size xs = (toArray xs).size

  /-- The element at index `i`: `(toArray xs)[i]` (`get_eq`). -/
  get (xs : Ks) (i : Nat) (h : i < size xs) : K
  get_eq (xs : Ks) (i : Nat) (h : i < size xs) :
    get xs i h = (toArray xs)[i]'(by have := size_eq xs; omega)

  /-- `get` at a `USize` index, the fast path in compiled loops (`uget_eq`). -/
  uget (xs : Ks) (i : USize) (h : i.toNat < size xs) : K
  uget_eq (xs : Ks) (i : USize) (h : i.toNat < size xs) : uget xs i h = get xs i.toNat h

  /-- `xs` with the element at `i` replaced by `x`: `(toArray xs).set i x` (`toArray_set`); in
  place when `xs` is exclusive. -/
  set (xs : Ks) (i : Nat) (x : K) (h : i < size xs) : Ks
  toArray_set (xs : Ks) (i : Nat) (x : K) (h : i < size xs) :
    toArray (set xs i x h) = (toArray xs).set i x (by have := size_eq xs; omega)

  /-- `set` at a `USize` index, the fast path in compiled loops (`uset_eq`). -/
  uset (xs : Ks) (i : USize) (x : K) (h : i.toNat < size xs) : Ks
  uset_eq (xs : Ks) (i : USize) (x : K) (h : i.toNat < size xs) :
    uset xs i x h = set xs i.toNat x h

  /-- `xs` with `x` appended at the end: `(toArray xs).push x` (`toArray_push`). -/
  push (xs : Ks) (x : K) : Ks
  toArray_push (xs : Ks) (x : K) : toArray (push xs x) = (toArray xs).push x

  /-- Remove the last element (nothing if empty). -/
  pop (xs : Ks) : Ks
  toArray_pop (xs : Ks) : toArray (pop xs) = (toArray xs).pop

  /-- The concatenation of `xs` and `ys`: `toArray xs ++ toArray ys` (`toArray_append`). -/
  append (xs ys : Ks) : Ks
  toArray_append (xs ys : Ks) : toArray (append xs ys) = toArray xs ++ toArray ys

  /-- `xs` with the elements at `i` and `j` exchanged: `(toArray xs).swap i j`
  (`toArray_swap`). -/
  swap (xs : Ks) (i j : Nat) (hi : i < size xs) (hj : j < size xs) : Ks
  toArray_swap (xs : Ks) (i j : Nat) (hi : i < size xs) (hj : j < size xs) :
    toArray (swap xs i j hi hj) =
      (toArray xs).swap i j (by have := size_eq xs; omega) (by have := size_eq xs; omega)

  /-- `m` copies of `x`: `Array.replicate m x` (`toArray_replicate`); allocated without a fill. -/
  replicate (m : Nat) (x : K) : Ks
  toArray_replicate (m : Nat) (x : K) : toArray (replicate m x) = Array.replicate m x

  /-- The empty storage with room for `c` elements. -/
  emptyWithCapacity (c : Nat) : Ks
  toArray_emptyWithCapacity (c : Nat) : toArray (emptyWithCapacity c) = #[]

  /-- Room for at least `m` elements afterwards, the elements unchanged: in place when `xs` is
  exclusive and its capacity already suffices. Storages without a notion of capacity keep the
  default, the identity. -/
  reserve (xs : Ks) (m : Nat) : Ks := xs
  toArray_reserve (xs : Ks) (m : Nat) : toArray (reserve xs m) = toArray xs := by intros; rfl

  /-- `dst` with the `len` elements at `dstOff` replaced by those of `src` at `srcOff`; one
  `memcpy` for `Buffer`; in place when `dst` is exclusive. No default: every storage says how it
  copies a run. -/
  copyRange (src : Ks) (srcOff : Nat) (dst : Ks) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ size src) (hdst : dstOff + len ≤ size dst) : Ks
  toArray_copyRange (src : Ks) (srcOff : Nat) (dst : Ks) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ size src) (hdst : dstOff + len ≤ size dst) :
    toArray (copyRange src srcOff dst dstOff len hsrc hdst) =
      (toArray dst).extract 0 dstOff ++ (toArray src).extract srcOff (srcOff + len) ++
        (toArray dst).extract (dstOff + len) (size dst)

  /-- Build from a function, without writing anything else first. -/
  ofFn (m : Nat) (f : Fin m → K) : Ks
  toArray_ofFn (m : Nat) (f : Fin m → K) : toArray (ofFn m f) = Array.ofFn f

  /-- `n` blocks of width `w`: element `i * w + j` is `g (f i) j`, component `j` of the block
  value `f i`. Implementations evaluate `f i` once per block and `g` once per element (so `f` may
  be expensive and `g` a cheap extraction) and allocate without a fill. The default goes through
  `ofFn (n * w)` and evaluates `f` at every element. -/
  ofFnBlocks (n w : Nat) {α : Type} (f : Fin n → α) (g : α → Fin w → K) : Ks :=
    ofFn (n * w) (ArrayType.flatten f g)
  toArray_ofFnBlocks_size (n w : Nat) {α : Type} (f : Fin n → α) (g : α → Fin w → K) :
    (toArray (ofFnBlocks n w f g)).size = n * w
  getElem_toArray_ofFnBlocks (n w : Nat) {α : Type} (f : Fin n → α) (g : α → Fin w → K)
    (i : Fin n) (j : Fin w) :
    (toArray (ofFnBlocks n w f g))[i.val * w + j.val]'(by
      rw [toArray_ofFnBlocks_size]
      exact Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 j.2) = g (f i) j

attribute [simp] ArrayType.toArray_ofArray ArrayType.ofArray_toArray ArrayType.uget_eq
  ArrayType.uset_eq ArrayType.toArray_set ArrayType.toArray_push ArrayType.toArray_pop
  ArrayType.toArray_append ArrayType.toArray_swap ArrayType.toArray_replicate
  ArrayType.toArray_emptyWithCapacity ArrayType.toArray_ofFn ArrayType.toArray_reserve
  ArrayType.toArray_copyRange

end NumLean
