module

@[expose] public section

namespace NumLean

/-- The real-valued norm of `K` with values in `R`: the data of `‖x‖` before any norm axioms. The
laws are in `LawfulRNorm` (`RNorm/Lawful.lean`) and the `Lawful…Ops` classes of the normed
algebraic structures. -/
class RNorm (K : Type u) (R : outParam (Type v)) where
  rnorm : K → R

end NumLean
