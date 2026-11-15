module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Untyped indices

The class `UntypedIndex idx idx' dom`: the index type `idx` is equivalent to the subtype
`{i : idx' // dom i}` of an untyped index type `idx'` (such as `Nat`) cut out by the validity
condition `dom`; `dom_equiv` says that the image of an index satisfies `dom`.

Instances: `Fin n` (with `(· < n)` on `Nat`), products (componentwise), and the low-priority
reflexive instance `UntypedIndex.instRefl` (an index type is its own untyped version, with no
condition).
-/

@[expose] public section

namespace NumLean

class UntypedIndex (idx : Type u) (idx' : outParam (Type v)) (dom : outParam (idx' → Prop)) where
  equiv : idx ≃ { i : idx' // dom i }

open UntypedIndex

variable [UntypedIndex I I' dom]

theorem dom_equiv (i : I) : dom (equiv i) := (equiv i).2

/-- The identity: an index type is its own untyped version, with no validity condition. It lets a
product mix typed and untyped components, such as `x[i, 0, j]` with `i j : Fin _`. Low priority,
so `Fin n` and `ℕ` components keep the instance with `(· < n)`. -/
instance (priority := low) UntypedIndex.instRefl {I : Type u} : UntypedIndex I I (fun _ => True) where
  equiv := {
    toFun i := ⟨i, trivial⟩
    invFun i := i.1
    left_inv := by intro; rfl
    right_inv := by intro; rfl
  }

instance : UntypedIndex (Fin n) Nat (· < n) where
  equiv := {
    toFun x := ⟨x.1, x.2⟩
    invFun x := ⟨x.1, x.2⟩
    left_inv := by intro; rfl
    right_inv := by intro; rfl
  }

instance [UntypedIndex I I' idom] [UntypedIndex J J' jdom] :
    UntypedIndex (I × J) (I' × J') (fun ij => idom ij.1 ∧ jdom ij.2) where
  equiv := {
    -- `toFun`/`invFun` projections rather than `equiv.symm`, so compiled code does not build
    -- `Equiv` structures and closures on every access
    toFun := fun ⟨i,j⟩ => ⟨(equiv.toFun i, equiv.toFun j), by exact ⟨dom_equiv i, dom_equiv j⟩⟩
    invFun := fun ⟨(i,j),h⟩ => (equiv.invFun ⟨i, h.1⟩, equiv.invFun ⟨j, h.2⟩)
    left_inv := by intro; exact Prod.ext (equiv.left_inv _) (equiv.left_inv _)
    right_inv := by
      rintro ⟨⟨i, j⟩, h⟩
      exact Subtype.ext (Prod.ext (congrArg Subtype.val (equiv.right_inv ⟨i, h.1⟩))
        (congrArg Subtype.val (equiv.right_inv ⟨j, h.2⟩)))
  }
