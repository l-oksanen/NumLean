module

public import NumLean.Interfaces.Algebra.Group.Lawful
public import NumLean.Interfaces.Algebra.Axpy
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Notation.Prod

@[expose] public section

namespace NumLean
namespace Interfaces
namespace Algebra

instance {A B : Type _} [AddMonoidOps A] [AddMonoidOps B] : AddMonoidOps (A × B) where
  nsmul n a := ⟨AddMonoidOps.nsmul n a.1, AddMonoidOps.nsmul n a.2⟩

instance {A B : Type _} [AddMonoidOps A] [LawfulAddMonoidOps A]
    [AddMonoidOps B] [LawfulAddMonoidOps B] : LawfulAddMonoidOps (A × B) := by
  let : AddCommMonoid A := NumLean.Bridge.instAddCommMonoidOfOps
  let : AddCommMonoid B := NumLean.Bridge.instAddCommMonoidOfOps
  exact instLawfulAddMonoidOpsOfAddCommMonoid

instance {A B : Type _} [MonoidOps A] [MonoidOps B] : MonoidOps (A × B) where
  npow n a := ⟨MonoidOps.npow n a.1, MonoidOps.npow n a.2⟩

instance {A B : Type _} [MonoidOps A] [LawfulMonoidOps A]
    [MonoidOps B] [LawfulMonoidOps B] : LawfulMonoidOps (A × B) := by
  let : CommMonoid A := NumLean.Bridge.instCommMonoidOfOps
  let : CommMonoid B := NumLean.Bridge.instCommMonoidOfOps
  exact instLawfulMonoidOpsOfCommMonoid

instance {A B : Type _} [AddGroupOps A] [AddGroupOps B] : AddGroupOps (A × B) where
  zsmul n a := ⟨AddGroupOps.zsmul n a.1, AddGroupOps.zsmul n a.2⟩

instance {A B : Type _} [AddGroupOps A] [LawfulAddGroupOps A]
    [AddGroupOps B] [LawfulAddGroupOps B] : LawfulAddGroupOps (A × B) := by
  let : AddCommGroup A := NumLean.Bridge.instAddCommGroupOfOps
  let : AddCommGroup B := NumLean.Bridge.instAddCommGroupOfOps
  exact instLawfulAddGroupOpsOfAddCommGroup

instance {A B : Type _} [GroupOps A] [GroupOps B] : GroupOps (A × B) where
  zpow n a := ⟨GroupOps.zpow n a.1, GroupOps.zpow n a.2⟩

instance {A B : Type _} [GroupOps A] [LawfulGroupOps A]
    [GroupOps B] [LawfulGroupOps B] : LawfulGroupOps (A × B) := by
  let : CommGroup A := NumLean.Bridge.instCommGroupOfOps
  let : CommGroup B := NumLean.Bridge.instCommGroupOfOps
  exact instLawfulGroupOpsOfCommGroup

instance {R : Type _} {A B : Type _} [Axpy R A] [Axpy R B] : Axpy R (A × B) where
  axpy a x y := ⟨Axpy.axpy a x.1 y.1, Axpy.axpy a x.2 y.2⟩

instance {R : Type _} {A B : Type _} [SMul R A] [Add A] [Axpy R A] [LawfulAxpy R A]
    [SMul R B] [Add B] [Axpy R B] [LawfulAxpy R B] : LawfulAxpy R (A × B) where
  axpy_eq a x y := by
    refine Prod.ext ?_ ?_ <;> simp [Axpy.axpy, LawfulAxpy.axpy_eq]

example {A B : Type _} [AddCommMonoid A] [AddCommMonoid B] :
    (NumLean.Bridge.instAddCommMonoidOfOps : AddCommMonoid (A × B)) =
      (inferInstance : AddCommMonoid (A × B)) := by with_reducible_and_instances rfl

example {A B : Type _} [CommMonoid A] [CommMonoid B] :
    (NumLean.Bridge.instCommMonoidOfOps : CommMonoid (A × B)) =
      (inferInstance : CommMonoid (A × B)) := by with_reducible_and_instances rfl

example {A B : Type _} [AddCommGroup A] [AddCommGroup B] :
    (NumLean.Bridge.instAddCommGroupOfOps : AddCommGroup (A × B)) =
      (inferInstance : AddCommGroup (A × B)) := by with_reducible_and_instances rfl

example {A B : Type _} [CommGroup A] [CommGroup B] :
    (NumLean.Bridge.instCommGroupOfOps : CommGroup (A × B)) =
      (inferInstance : CommGroup (A × B)) := by with_reducible_and_instances rfl

end Algebra
end Interfaces
end NumLean
