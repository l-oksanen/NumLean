module

public import NumLean.Index.Instances.Idx

/-!
# Machine-integer indices `Idx64 lo hi` and `Idx32 lo hi`

`IdxOf α lo hi` is a raw index `val : α` of `Idx lo hi` together with the proof `mem` that it is in the
domain of the raw type `α` (the `UntypedIndex (Idx lo hi) α dom` instances of
`NumLean/Index/Instances/Idx.lean`). For `α = Int64` the field `mem` is `lo ≤ val.toInt ∧ val.toInt < hi`,
so a value is exactly an `Idx lo hi` that fits the width: `IdxOf.toIdx : IdxOf α lo hi → Idx lo hi` is
`UntypedIndex.ofRaw val mem` and injective (`IdxOf.toIdx_injective` in `IdxMachineLemmas.lean`).

* `Idx64 lo hi` and `Idx32 lo hi` are notations for `IdxOf Int64 lo hi` and `IdxOf Int32 lo hi`, printed back
  as `Idx64 lo hi` and `Idx32 lo hi`. There is one structure for every integer type, so the API and the
  lemmas are written once.
* `IdxOf.val` with its coercion to `α` (`CoeOut`), `DecidableEq` (derived), and the construction
  `IdxOf.ofVal` of an index from a raw value with the bound found by `get_elem_tactic`.
* Indexing: an `IdxOf α lo hi` is a raw index into every index type that accepts raw `α` indices, through
  its value (`IdxOf.instUntypedIndex`), so `A[i]` works for `i : Idx64 lo hi` on `R^[Idx lo hi]`, and for
  `i : Idx64 0 n` on `R^[n]`; the bounds are found by `idx_bounds` (`NumLean/Tactic/IdxBounds.lean`).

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
`i.mem`. The simp lemmas `IdxOf.getElem_eq_getElem_val` and `IdxOf.setElem_eq_setElem_val`, which turn the read
into the read at `i.val`, are in `Tensor/BasicLemmas.lean`. -/

/-- An `i : IdxOf α lo hi` is a raw index into `I` through its value `i.val`, when `I` accepts raw `α`
indices. -/
instance IdxOf.instUntypedIndex {I : Type u} {α : Type} {lo hi : Int} {dom' : α → Prop}
    [UntypedIndex (Idx lo hi) α dom'] {dom : α → Prop} [UntypedIndex I α dom] :
    UntypedIndex I (IdxOf α lo hi) (fun i => dom i.val) where
  ofRaw i h := UntypedIndex.ofRaw i.val h
  ofRaw_injective hi hj h := IdxOf.ext (UntypedIndex.ofRaw_injective hi hj h)

end NumLean
