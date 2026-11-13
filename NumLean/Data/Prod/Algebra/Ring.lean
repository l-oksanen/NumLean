module

public import NumLean.Interfaces.Algebra.Ring.Lawful
public import NumLean.Data.Prod.Algebra.Group
public import Mathlib.Algebra.Notation.Prod
public import Mathlib.Algebra.Ring.Prod

@[expose] public section

namespace NumLean
namespace Interfaces
namespace Algebra

instance {A B : Type _} [SemiringOps A] [SemiringOps B] : SemiringOps (A × B) where
  nsmul n a := ⟨AddMonoidOps.nsmul n a.1, AddMonoidOps.nsmul n a.2⟩
  npow n a := ⟨MonoidOps.npow n a.1, MonoidOps.npow n a.2⟩
  natCast n := ⟨Nat.cast n, Nat.cast n⟩

instance {A B : Type _} [SemiringOps A] [LawfulSemiringOps A]
    [SemiringOps B] [LawfulSemiringOps B] : LawfulSemiringOps (A × B) := by
  let : CommSemiring A := NumLean.Bridge.instCommSemiringOfOps
  let : CommSemiring B := NumLean.Bridge.instCommSemiringOfOps
  exact instLawfulSemiringOpsOfCommSemiring

instance {A B : Type _} [RingOps A] [RingOps B] : RingOps (A × B) where
  intCast n := ⟨Int.cast n, Int.cast n⟩

instance {A B : Type _} [RingOps A] [LawfulRingOps A]
    [RingOps B] [LawfulRingOps B] : LawfulRingOps (A × B) := by
  let : CommRing A := NumLean.Bridge.instCommRingOfOps
  let : CommRing B := NumLean.Bridge.instCommRingOfOps
  exact instLawfulRingOpsOfCommRing

end Algebra
end Interfaces
end NumLean
