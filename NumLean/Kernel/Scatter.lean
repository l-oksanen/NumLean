module

public import NumLean.Kernel.Scatter.AccessPattern
public import NumLean.Kernel.Scatter.AccessPatternLemmas
public import NumLean.Kernel.Scatter.Internal.AccessPattern
public import NumLean.Kernel.Scatter.Internal.Entries
public import NumLean.Kernel.Scatter.Internal.Ordered
public import NumLean.Kernel.Scatter.Internal.Relation
public import NumLean.Kernel.Scatter.Ordered
public import NumLean.Kernel.Scatter.OrderedLemmas
public import NumLean.Kernel.Scatter.Relation
public import NumLean.Kernel.Scatter.RelationLemmas

/-!
# Scatter: writes through index maps, and adjoints

`Relation`: index maps given in both directions with one law (`Rel`, `Rel.Transposed`), their instances (the grid
shift for any number of axes, a table checked once), and the kernel function of the grid shift.
`AccessPattern`: the index maps of a relation as expressions, with the item and the slot as arguments
(`AccessPattern.Computes`), for the identity, the grid shift and the table, and for relations of a user.
-/
