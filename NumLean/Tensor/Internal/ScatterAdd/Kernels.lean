/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Basic
public import NumLean.Storage.Scatter
public import NumLean.Storage.IndexIntegerLemmas

/-!
# The scatter-add kernel

`scatterAddKernel s hs dst src hb` adds the entries of `src` into `dst` at the positions that the store `s` of an
index table holds: for `k = 0, 1, …` in this order, `dst[s[k]] := dst[s[k]] + src[k]`, with `X`'s `+` and the
accumulator on the left, so a repeated position accumulates in table order. It is written once over
`[IndexInteger ι]`, and the dispatch (`ScatterAdd/Dispatch.lean`, the template of
`Storage/Internal/IndexArray/WithStorage.lean` on one array) specialises it to the three storages of the table.

The loop is the shared block loop `ArrayType.Internal.blocksLoop` of width `nX`, whose block operation is the element
operation `ArrayType.Internal.addElem` (`Storage/Internal/Scatter.lean`): it reads `dst[s[k]]` and `src[k]` as whole
`X`s at `USize` offsets and writes their sum back, in place when `dst` is exclusive. The size test is made once,
before the loop (`ArrayType.ScatterFit m nX (n * nX)`); the kernel returns `none` where it fails, and the caller runs
the formula. The entries of the store being positions below `n` (`hb`) is a hypothesis. Its law is
`ScatterAdd/KernelsSpec.lean`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open IndexInteger

universe u u' v'

variable {X : Type u} {Ks : Type u'} {K : Type v'} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Add X] {ι : Type} [IndexInteger ι] {m n : Nat}

/-- `dst` with `src[k]` added at the position `s[k]`, for `k = 0, 1, …` in order (`X`'s `+`, the accumulator on the
left), for the store `s` of an index table of `m` entries, each below `n` (`hb`). `none` if a size does not fit a
`USize` (`ArrayType.ScatterFit`). -/
@[specialize] def scatterAddKernel (s : Store ι) (hs : size s = m) (dst : Tensor X (Fin n))
    (src : Tensor X (Fin m)) (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < n) :
    Option (Tensor X (Fin n)) :=
  if h : ArrayType.ScatterFit m nX (n * nX) then
    let r := ArrayType.Internal.blocksLoop s src.data nX m (n * nX) hs src.size_data
      (fun k hk => Nat.mul_add_le_mul_of_lt _ (hb k hk)) h.1 h.2.1 h.2.2.1 h.2.2.2
      (ArrayType.Internal.addElem (X := X)) 0 dst.data dst.size_data
    some ⟨r.1, r.2⟩
  else none

end Tensor.Internal

end NumLean
