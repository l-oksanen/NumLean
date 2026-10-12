module

public import NumLean.Interfaces.Algebra.NormedGroup.Lawful
public import NumLean.Data.Prod.Algebra.Group
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section

namespace NumLean

instance {A B : Type _} [NormedAddMonoidOps ℝ A] [NormedAddMonoidOps ℝ B] :
    NormedAddMonoidOps ℝ (A × B) where
  rnorm x := max (RNorm.rnorm (R := ℝ) x.1) (RNorm.rnorm (R := ℝ) x.2)

instance {A B : Type _} [NormedAddGroupOps ℝ A] [NormedAddGroupOps ℝ B] :
    NormedAddGroupOps ℝ (A × B) where
  rnorm x := max (RNorm.rnorm (R := ℝ) x.1) (RNorm.rnorm (R := ℝ) x.2)

instance {A B : Type _} [NormedMonoidOps ℝ A] [NormedMonoidOps ℝ B] :
    NormedMonoidOps ℝ (A × B) where
  rnorm x := max (RNorm.rnorm (R := ℝ) x.1) (RNorm.rnorm (R := ℝ) x.2)

instance {A B : Type _} [NormedGroupOps ℝ A] [NormedGroupOps ℝ B] :
    NormedGroupOps ℝ (A × B) where
  rnorm x := max (RNorm.rnorm (R := ℝ) x.1) (RNorm.rnorm (R := ℝ) x.2)

-- The bridged metric is rebuilt from the norm (`dist x y = ‖x - y‖`), not `Prod`'s `max` of the
-- component distances, so the round trip is checked on the norm and the algebra.
example {A B : Type _} [NormedAddCommGroup A] [NormedAddCommGroup B] :
    (Bridge.instNormedAddCommGroupOfOps (R := ℝ) : NormedAddCommGroup (A × B)).toNorm =
      Prod.normedAddCommGroup.toNorm :=
  rfl

example {A B : Type _} [NormedAddCommGroup A] [NormedAddCommGroup B] :
    (Bridge.instNormedAddCommGroupOfOps (R := ℝ) : NormedAddCommGroup (A × B)).toAddCommGroup =
      Prod.normedAddCommGroup.toAddCommGroup :=
  rfl

example {A B : Type _} [NormedCommGroup A] [NormedCommGroup B] :
    (Bridge.instNormedCommGroupOfOps (R := ℝ) : NormedCommGroup (A × B)).toNorm =
      Prod.normedCommGroup.toNorm :=
  rfl

example {A B : Type _} [NormedCommGroup A] [NormedCommGroup B] :
    (Bridge.instNormedCommGroupOfOps (R := ℝ) : NormedCommGroup (A × B)).toCommGroup =
      Prod.normedCommGroup.toCommGroup :=
  rfl

end NumLean
