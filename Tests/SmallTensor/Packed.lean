module

public import NumLean.SmallTensor.Internal.Packed
public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.BufferOps
public import NumLean.Storage.BufferOpsLemmas
public import NumLean.Storage.Internal.BufferOps
public import NumLean.Storage.BufferBuild
public import NumLean.Storage.BufferBuildLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Interface.Host.Internal.Buffer
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public meta import NumLean.SmallTensor.Internal.Packed
public meta import NumLean.Storage.Buffer
public meta import NumLean.Storage.BufferLemmas
public meta import NumLean.Storage.BufferOps
public meta import NumLean.Storage.BufferOpsLemmas
public meta import NumLean.Storage.Internal.BufferOps
public meta import NumLean.Storage.BufferBuild
public meta import NumLean.Storage.BufferBuildLemmas
public meta import NumLean.Storage.Internal.BufferBuild
public meta import NumLean.Storage.Internal.BufferBuildMap
public meta import NumLean.Storage.Internal.BufferBuildBlocks
public meta import NumLean.Interface.Host.Internal.Buffer

@[expose] public section

/-!
Checks of `SmallTensor.Packed` (`NumLean/SmallTensor/Internal/Packed.lean`): reads of a `Packed.ofFn` at
`Buffer Float`, the round-trip and row-major laws at a concrete shape, and the IR of a read.
-/

namespace NumLean.Tests.SmallTensorPacked

open NumLean SmallTensor Tensor NumLean.CodegenCheck

abbrev P := Packed (Buffer Float) 25

def p : P := Packed.ofFn fun i => i.val.toFloat

#guard p.get ⟨7, by decide⟩ == 7.0
#guard p.uget (by have := USize.size_eq_two_pow; rcases System.Platform.numBits_eq with h | h <;> simp_all) ⟨24, by decide⟩ == 24.0
#guard p.read ⟨0, by decide⟩ == 0.0
#guard (List.finRange 25).all fun i => p.read i == p.get i

example (x : P) : Packed.ofFn x.get = x := Packed.ofFn_get x

example (f : Fin 25 → Float) (i : Fin 25) : (Packed.ofFn (Ks := Buffer Float) f).read i = f i := by
  simp

example (f : FinHTuple h(5, 5) → Float) (i : FinHTuple h(5, 5)) :
    (Packed.ofFn (Ks := Buffer Float) fun k =>
        f ⟨HTuple.rowMajorUnflatten h(5, 5) k, HTuple.Lemmas.rowMajorUnflatten_lt _ k.2⟩).read
      ⟨i.val.rowMajorIndex h(5, 5), HTuple.Lemmas.rowMajorIndex_lt_numel i.isLt⟩ = f i :=
  Packed.read_rowMajorIndex_ofFn _ f i

example (x : Packed (Buffer Float) (HTuple.numel h(5, 5))) :
    Packed.ofFn (fun k => x.read ⟨(HTuple.rowMajorUnflatten h(5, 5) k).rowMajorIndex h(5, 5),
      HTuple.Lemmas.rowMajorIndex_lt_numel (HTuple.Lemmas.rowMajorUnflatten_lt _ k.2)⟩) = x :=
  Packed.ofFn_read_rowMajorIndex _ x

@[noinline] def readLit (x : P) : Float := x.read ⟨7, by decide⟩

run_meta do
  assertIRHas ``readLit ["ureadFloat"]
  assertIRLacks ``readLit ["ctor_", "box", "app ", "pap "]

end NumLean.Tests.SmallTensorPacked
