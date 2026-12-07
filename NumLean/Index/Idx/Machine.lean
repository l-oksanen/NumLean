/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.Idx.InstancesLemmas

/-!
# Machine-integer indices `Idx64 lo hi` and `Idx32 lo hi`

`IdxOf α lo hi` is a raw index `val : α` of `Idx lo hi` together with the proof `mem` that it is in the
domain of the raw type `α` (the `UntypedIndex (Idx lo hi) α dom` instances of
`NumLean/Index/Idx/InstancesLemmas.lean`). For `α = Int64` the field `mem` is `lo ≤ val.toInt ∧ val.toInt < hi`,
so a value is exactly an `Idx lo hi` that fits the width: `IdxOf.toIdx : IdxOf α lo hi → Idx lo hi` is
`UntypedIndex.ofRaw val mem` and injective (`IdxOf.Lemmas.toIdx_injective` in `Idx/MachineLemmas.lean`).

* `Idx64 lo hi` and `Idx32 lo hi` are notations for `IdxOf Int64 lo hi` and `IdxOf Int32 lo hi`, printed back
  as `Idx64 lo hi` and `Idx32 lo hi`. There is one structure for every integer type, so the API and the
  lemmas are written once.
* `IdxOf.val` with its coercion to `α` (`CoeOut`), `DecidableEq` (derived), and the construction
  `IdxOf.ofVal` of an index from a raw value with the bound found by `get_elem_tactic`.
* Indexing: an `IdxOf α lo hi` is a raw index into every index type that accepts raw `α` indices, through
  its value (`IdxOf.instUntypedIndex`), so `A[i]` works for `i : Idx64 lo hi` on `R^[Idx lo hi]`, and for
  `i : Idx64 0 n` on `R^[n]`; the bounds are found by `idx_bounds` (`NumLean/Tactic/IdxBounds.lean`).

* Arithmetic: `i + k` and `i - k` (`k : α` or `k : Nat`) are raw machine integers (`Int64`, `Int32`); the typed
  shifts are `IdxOf.addInt64`, `subInt64`, `rev64` and the `Int32` ones, with the overflow side conditions on
  the bounds as auto-params.

The values are indices *into* tensors, not index types *of* tensors: there is no `IndexType` instance. The
cardinality of `IdxOf Int64 lo hi` is `(hi - lo).toNat` only when `[lo, hi)` fits the width of `Int64`.
-/

@[expose] public section

namespace NumLean

/-- A raw index `val : α` of `Idx lo hi`, with the proof that it is in the domain of the raw type `α`. For
`α = Int64` (`Idx64 lo hi`) and `α = Int32` (`Idx32 lo hi`) the domain is `lo ≤ val.toInt ∧ val.toInt < hi`. -/
@[ext]
structure IdxOf (α : Type) (lo hi : Int) {dom : α → Prop} [UntypedIndex (Idx lo hi) α dom] where
  /-- The raw value of the index. -/
  val : α
  /-- The raw value is in the domain: for `Int64` and `Int32`, `lo ≤ val.toInt ∧ val.toInt < hi`. -/
  mem : dom val
  deriving DecidableEq

/-- `Idx64 lo hi` is `IdxOf Int64 lo hi`: an `Int64` whose value is in `[lo, hi)`. -/
syntax:max "Idx64 " term:max ppSpace term:max : term

/-- `Idx32 lo hi` is `IdxOf Int32 lo hi`: an `Int32` whose value is in `[lo, hi)`. -/
syntax:max "Idx32 " term:max ppSpace term:max : term

macro_rules
  | `(Idx64 $lo $hi) => `(IdxOf Int64 $lo $hi)
  | `(Idx32 $lo $hi) => `(IdxOf Int32 $lo $hi)

/-- Print `IdxOf Int64 lo hi` as `Idx64 lo hi` and `IdxOf Int32 lo hi` as `Idx32 lo hi`. -/
@[app_unexpander IdxOf]
meta def IdxOf.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $α:ident $lo $hi) =>
    if α.getId == `Int64 then `(Idx64 $lo $hi)
    else if α.getId == `Int32 then `(Idx32 $lo $hi)
    else throw ()
  | _ => throw ()

namespace IdxOf

variable {α : Type} {lo hi : Int} {dom : α → Prop} [UntypedIndex (Idx lo hi) α dom]

attribute [coe] IdxOf.val

instance : CoeOut (IdxOf α lo hi) α := ⟨IdxOf.val⟩

/-- The index with the raw value `k`; the bound `dom k` is found by `get_elem_tactic`. -/
def ofVal (k : α) (h : dom k := by get_elem_tactic) : IdxOf α lo hi :=
  ⟨k, h⟩

/-- The index of `Idx lo hi` named by `i`: `UntypedIndex.ofRaw i.val i.mem`. -/
def toIdx (i : IdxOf α lo hi) : Idx lo hi :=
  UntypedIndex.ofRaw i.val i.mem

end IdxOf

/-! ### Indexing through the raw value

An `i : IdxOf α lo hi` is a raw index into every index type `I` that accepts raw `α` indices, through its
value: `UntypedIndex I (IdxOf α lo hi) (fun i => dom i.val)` from `UntypedIndex I α dom`, with
`ofRaw i h = ofRaw i.val h`. So `A[i]` with `i : Idx64 lo hi` works on `R^[Idx lo hi]` (raw `Int64` of
`Idx`) and with `i : Idx64 0 n` on `R^[n]` (raw `Int64` of `Fin n`); the bound is found by `idx_bounds` from
`i.mem`. The simp lemmas `IdxOf.Lemmas.getElem_eq_getElem_val` and `IdxOf.Lemmas.setElem_eq_setElem_val`, which turn the read
into the read at `i.val`, are in `Tensor/BasicLemmas.lean`. -/

/-- An `i : IdxOf α lo hi` is a raw index into `I` through its value `i.val`, when `I` accepts raw `α`
indices. -/
instance IdxOf.instUntypedIndex {I : Type u} {α : Type} {lo hi : Int} {dom' : α → Prop}
    [UntypedIndex (Idx lo hi) α dom'] {dom : α → Prop} [UntypedIndex I α dom] :
    UntypedIndex I (IdxOf α lo hi) (fun i => dom i.val) where
  ofRaw i h := UntypedIndex.ofRaw i.val h
  ofRaw_injective hi hj h := IdxOf.ext (UntypedIndex.ofRaw_injective hi hj h)

/-! ### Arithmetic

As for `Idx` (`NumLean/Index/Idx.lean`), `i + k` and `i - k` are raw values, here machine integers: for
`i : Idx64 lo hi` they are `Int64`, and the bounds of a typed result would depend on the value `k`, which
`HAdd` cannot express (the typed shifts are `IdxOf.addInt64`, `subInt64` and `rev64`, and the `Int32` ones, in
`Idx/MachineLemmas.lean`). The right operand is a raw value `k : α` (`i.val + k`) or a `Nat` (`i.val + k.toInt64`
at `Int64`, `i.val + k.toInt32` at `Int32`), because a numeral inside `x[·]` elaborates as `Nat`. The result
wraps around like any machine arithmetic; the bounds of `x[i + 1]` are proved by `idx_bounds` from the
bounds of `i` and a hypothesis on the size (`n < 2^63`). There is no `Nat - Idx64`: write `n.toInt64 - 1 - i`.
The instances are not default instances: that captures unrelated numerals. -/

instance {α : Type} {lo hi : Int} {dom : α → Prop} [UntypedIndex (Idx lo hi) α dom] [Add α] :
    HAdd (IdxOf α lo hi) α α := ⟨fun i k => i.val + k⟩

instance {α : Type} {lo hi : Int} {dom : α → Prop} [UntypedIndex (Idx lo hi) α dom] [Sub α] :
    HSub (IdxOf α lo hi) α α := ⟨fun i k => i.val - k⟩

instance {lo hi : Int} : HAdd (IdxOf Int64 lo hi) Nat Int64 := ⟨fun i k => i.val + k.toInt64⟩

instance {lo hi : Int} : HSub (IdxOf Int64 lo hi) Nat Int64 := ⟨fun i k => i.val - k.toInt64⟩

instance {lo hi : Int} : HAdd (IdxOf Int32 lo hi) Nat Int32 := ⟨fun i k => i.val + k.toInt32⟩

instance {lo hi : Int} : HSub (IdxOf Int32 lo hi) Nat Int32 := ⟨fun i k => i.val - k.toInt32⟩

namespace IdxOf

/-! #### Typed shifts at `Idx64`

The result of a shift is an index with shifted bounds, as for `Idx.addInt`, `Idx.subInt` and `Idx.rev`. The
shifted bounds must fit the width, so that the machine arithmetic does not wrap: a side condition on the
bounds and the shift, an auto-param proved by `get_elem_tactic` (`idx_bounds`) from the context, e.g.
`hi + k.toInt ≤ 2^63` with `hi` a tensor size and the hypothesis `n < 2^63`. The shifts of an `Idx32` have
the suffix `32`. (There is one structure `IdxOf` for both widths, so the names carry the width.) -/

theorem Lemmas.toInt_add_int64 (a b : Int64) (h1 : -2^63 ≤ a.toInt + b.toInt) (h2 : a.toInt + b.toInt < 2^63) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]
  exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)

open NumLean.IdxOf.Lemmas

theorem Lemmas.toInt_sub_int64 (a b : Int64) (h1 : -2^63 ≤ a.toInt - b.toInt) (h2 : a.toInt - b.toInt < 2^63) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]
  exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)

/-- `Int64.ofInt c - v` is the integer `c - v.toInt` when that fits the width: `c` itself may not. -/
theorem Lemmas.toInt_ofInt_sub_int64 (c : Int) (v : Int64) (h1 : -2^63 ≤ c - v.toInt) (h2 : c - v.toInt < 2^63) :
    (Int64.ofInt c - v).toInt = c - v.toInt := by
  rw [← Int64.ofInt_toInt v, ← Int64.ofInt_sub, Int64.toInt_ofInt_of_le (by simpa using h1) (by simpa using h2)]
  simp

/-- The index `i + k` of `Idx64 (lo + k) (hi + k)`. -/
def addInt64 {lo hi : Int} (i : Idx64 lo hi) (k : Int64)
    (h : -2^63 ≤ lo + k.toInt ∧ hi + k.toInt ≤ 2^63 := by get_elem_tactic) :
    Idx64 (lo + k.toInt) (hi + k.toInt) :=
  have hi' := i.mem
  have e : (i.val + k).toInt = i.val.toInt + k.toInt :=
    toInt_add_int64 _ _ (by omega) (by omega)
  ⟨i.val + k, by omega, by omega⟩

/-- The index `i - k` of `Idx64 (lo - k) (hi - k)`. -/
def subInt64 {lo hi : Int} (i : Idx64 lo hi) (k : Int64)
    (h : -2^63 ≤ lo - k.toInt ∧ hi - k.toInt ≤ 2^63 := by get_elem_tactic) :
    Idx64 (lo - k.toInt) (hi - k.toInt) :=
  have hi' := i.mem
  have e : (i.val - k).toInt = i.val.toInt - k.toInt :=
    toInt_sub_int64 _ _ (by omega) (by omega)
  ⟨i.val - k, by omega, by omega⟩

/-- The reverse of an index, `lo + hi - 1 - i`; the analogue of `Idx.rev`. `lo + hi - 1` itself may not fit
the width: the result does, because it is in `[lo, hi)`. Each call computes `lo + hi - 1` in `Int` and the compiler
does not inline it (about 2.6× the read `x[n.toInt64 - 1 - i]`), so in loops write `x[n.toInt64 - 1 - i]`. -/
def rev64 {lo hi : Int} (i : Idx64 lo hi) (h : -2^63 ≤ lo ∧ hi ≤ 2^63 := by get_elem_tactic) : Idx64 lo hi :=
  have hi' := i.mem
  have e : (Int64.ofInt (lo + hi - 1) - i.val).toInt = lo + hi - 1 - i.val.toInt :=
    toInt_ofInt_sub_int64 _ _ (by omega) (by omega)
  ⟨Int64.ofInt (lo + hi - 1) - i.val, by omega, by omega⟩

theorem Lemmas.toInt_add_int32 (a b : Int32) (h1 : -2^31 ≤ a.toInt + b.toInt) (h2 : a.toInt + b.toInt < 2^31) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int32.toInt_add]
  exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)

theorem Lemmas.toInt_sub_int32 (a b : Int32) (h1 : -2^31 ≤ a.toInt - b.toInt) (h2 : a.toInt - b.toInt < 2^31) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int32.toInt_sub]
  exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)

/-- `Int32.ofInt c - v` is the integer `c - v.toInt` when that fits the width: `c` itself may not. -/
theorem Lemmas.toInt_ofInt_sub_int32 (c : Int) (v : Int32) (h1 : -2^31 ≤ c - v.toInt) (h2 : c - v.toInt < 2^31) :
    (Int32.ofInt c - v).toInt = c - v.toInt := by
  rw [← Int32.ofInt_toInt v, ← Int32.ofInt_sub, Int32.toInt_ofInt_of_le (by simpa using h1) (by simpa using h2)]
  simp

/-- The index `i + k` of `Idx32 (lo + k) (hi + k)`. -/
def addInt32 {lo hi : Int} (i : Idx32 lo hi) (k : Int32)
    (h : -2^31 ≤ lo + k.toInt ∧ hi + k.toInt ≤ 2^31 := by get_elem_tactic) :
    Idx32 (lo + k.toInt) (hi + k.toInt) :=
  have hi' := i.mem
  have e : (i.val + k).toInt = i.val.toInt + k.toInt :=
    toInt_add_int32 _ _ (by omega) (by omega)
  ⟨i.val + k, by omega, by omega⟩

/-- The index `i - k` of `Idx32 (lo - k) (hi - k)`. -/
def subInt32 {lo hi : Int} (i : Idx32 lo hi) (k : Int32)
    (h : -2^31 ≤ lo - k.toInt ∧ hi - k.toInt ≤ 2^31 := by get_elem_tactic) :
    Idx32 (lo - k.toInt) (hi - k.toInt) :=
  have hi' := i.mem
  have e : (i.val - k).toInt = i.val.toInt - k.toInt :=
    toInt_sub_int32 _ _ (by omega) (by omega)
  ⟨i.val - k, by omega, by omega⟩

/-- The reverse of an index, `lo + hi - 1 - i`; the analogue of `Idx.rev`. `lo + hi - 1` itself may not fit
the width: the result does, because it is in `[lo, hi)`. Each call computes `lo + hi - 1` in `Int` and the compiler
does not inline it (about 2.6× the read `x[n.toInt64 - 1 - i]`), so in loops write `x[n.toInt64 - 1 - i]`. -/
def rev32 {lo hi : Int} (i : Idx32 lo hi) (h : -2^31 ≤ lo ∧ hi ≤ 2^31 := by get_elem_tactic) : Idx32 lo hi :=
  have hi' := i.mem
  have e : (Int32.ofInt (lo + hi - 1) - i.val).toInt = lo + hi - 1 - i.val.toInt :=
    toInt_ofInt_sub_int32 _ _ (by omega) (by omega)
  ⟨Int32.ofInt (lo + hi - 1) - i.val, by omega, by omega⟩

end IdxOf

end NumLean
