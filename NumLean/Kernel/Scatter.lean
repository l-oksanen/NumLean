module

public import NumLean.Kernel.Scatter.Internal.Relation
public import NumLean.Kernel.Scatter.Relation
public import NumLean.Kernel.Scatter.RelationLemmas

/-!
# Scatter: writes through index maps, and adjoints

`Relation`: index maps given in both directions with one law (`Rel`, `Rel.Transposed`), their instances (the grid
shift for any number of axes, a table checked once), and the kernel function of the grid shift.
-/
