/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean

@[expose] public section

/-! Run-time test of the layout of a tensor of small matrices (`SmallTensor.Lemmas.getElem_getElem_eq_getElem_flat`):
the tensor `Tensor.ofFn fun k => SmallTensor.ofFn2 fun a b => 100 k + 10 a + b` stores the scalars in the order
`k * (m * n) + a * n + b`, for `h(3, 3)`, `h(2, 3)` and `h(5, 2)` (no generated code), and its flat view
shares the storage with the tensor of tensors `Tensor.toTensors`. -/

namespace NumLean.Tests.BlockLayout

/-- Fails unless `a` and `b` are the same object. -/
unsafe def checkSame {α : Type} (msg : String) (a b : α) : IO Unit :=
  unless ptrAddrUnsafe a == ptrAddrUnsafe b do throw (IO.userError msg)

def entry (k a b : Nat) : Float64 := (100 * k + 10 * a + b).toFloat

/-- The layout test of `nnz` blocks of shape `h(m, n)`. -/
unsafe def checkShape (nnz m n : Nat) : IO Unit := do
  let t : Tensor (SmallTensor Float64 h(m, n)) (Fin nnz) :=
    Tensor.ofFn fun k => SmallTensor.ofFn2 fun a b => entry k.1 a.1 b.1
  unless ArrayType.size t.flat.data == nnz * (m * n) do
    throw (IO.userError s!"size of the storage, shape ({m}, {n})")
  for k in List.finRange nnz do
    for a in List.finRange m do
      for b in List.finRange n do
        let q := k.1 * (m * n) + a.1 * n + b.1
        let hq := SmallTensor.Lemmas.blockIndex_lt k.2 a.2 b.2
        unless (t.flat[q]'hq == entry k.1 a.1 b.1) do
          throw (IO.userError s!"flat position {q}, shape ({m}, {n})")
        unless (t[k][a.1, b.1] == entry k.1 a.1 b.1) do
          throw (IO.userError s!"block entry ({k}, {a}, {b}), shape ({m}, {n})")
  checkSame s!"toTensors does not share the storage, shape ({m}, {n})" t.flat.data
    (Tensor.toTensors (J := Fin m × Fin n) t).data

unsafe def run : IO Unit := do
  checkShape 4 3 3
  checkShape 4 2 3
  checkShape 4 5 2
  IO.println "BlockLayoutTests: passed"

end NumLean.Tests.BlockLayout
