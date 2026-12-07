/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Kernel.Relation.RelationTheorems
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util
public meta import Tests.Kernel.Run.PDE
public meta import Tests.Kernel.Relation.Relations
public meta import Tests.Kernel.Relation.RelationTheorems

/-!
# The adjoint identity of a kernel pair that gathers through a table

The table analogue of `RelationTheorems.lean`. A table has `m` rows of `s` slots; `conn[i * s + k]` is the source
that slot `k` of the row `i` reads (anything outside `[0, n)` is nothing), and `a[i, k]` is its weight.

* `tableMul s`: `y[i] = ∑ k < s, a[i, k] * u[conn[i * s + k]]`, a launch over the `m` rows;
* `tableMulAdj s`: `ū[j] = ∑ (e, k) in back[j], a[e, k] * w[e]`, a launch over the `n` sources, written with the
  transpose as one input `back : rel[s]` and the loop `for p@(e, _k) in back[gid] do`.

The number of slots `s` is a Lean number, a variable of the definitions: the theorems are for every `s`.

* `tableMul_evalAt`, `tableMulAdj_evalAt`: the two loops as left-associated sums (`accSum`) of loads, on any
  buffer views, **in every model**.
* `tableMulT_getElem`, `tableMulAdjT_getElem`: what the two launches compute on tensors, entry by entry, **in
  every model** (so bit for bit on the floats and on the device): the sums in the order of the slots, with the
  specification side of the table, `Rel.dec` and `Rel.bterm` of `Rel.table`.
* `tableMulT_eq_gather`, `tableMulAdjT_eq_gatherT`: over `ℝ` they are `Rel.gather` and `Rel.gatherT` of
  `Rel.table`.
* `tableMul_adjoint`: over `ℝ`, `∑ i, w[i] * (tableMul a u)[i] = ∑ j, u[j] * (tableMulAdj a w)[j]` for buffers
  whose entries satisfy `Rel.TableOk`; `tableMul_adjoint_table`: for the buffers of a `Table` that passes
  `Table.check`. The proof is `Rel.Lemmas.table_transposed` through `Rel.Lemmas.Transposed.adjoint`.

`runTablePair` checks the pair on host tensors against plain Lean loops and the adjoint identity within rounding
(the same on device tensors, and the integer width of the launches, is in NumLeanOpenCL's tests).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Relations

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang.PDE

/-- `y[i] = ∑ k < s, a[i, k] * u[conn[i, k]]`: a launch over the rows of the table; `a` and `conn` are read at
the row-major position `i * s + k`. A load of `u` outside its extent is zero: an entry of `conn` outside `[0, n)`
is nothing. -/
def tableMul (s : Nat) : ElemKernel .real := kernel% [conn : int, a, u] =>
  let mut acc : real := 0
  for k in [0:↑(s)] do
    acc := acc + a[gid * ↑(s) + k] * u[conn[gid * ↑(s) + k]]
  return acc

/-- The adjoint of `u ↦ tableMul s a u`: a launch over the sources, a gather over the rows of the transpose
`back` (an item `p = e * s + k` of the row of `j` says that slot `k` of the row `e` of the table reads `j`; the
weight of that pair is `a[p]`). -/
def tableMulAdj (s : Nat) : ElemKernel .real := kernel% [back : rel[s], a, w] =>
  let mut acc : real := 0
  for p@(e, _k) in back[gid] do
    acc := acc + a[p] * w[e]
  return acc

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The loop of `tableMul` in every model, on any views: the terms in the order of the slots. -/
theorem tableMul_evalAt (s : Nat) (conn : BufView R .int) (a u : BufView R .real) (i : Nat) (od : List Nat) :
    (tableMul s).evalAt () (conn, a, u, ()) i od
      = accSum 0 (fun k => a.read ((i * s + k : Nat) : Int) * u.read (conn.read ((i * s + k : Nat) : Int))) s := by
  simp only [tableMul, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Expr.loadN, Env.get, Env.set, Bufs.get,
    RBin.eval, IBin.eval, Int.sub_zero, Int.toNat_natCast, Lemmas.forLoop_acc_fst, Int.zero_add]
  refine Lemmas.accSum_congr _ s fun k _ => ?_
  push_cast
  rfl

/-- The loop of `tableMulAdj` in every model, on any views: one term per item of the row of `j`, in the order
of the items; the item `p` gives the row `p / s` and the slot `p % s`. -/
theorem tableMulAdj_evalAt (s : Nat) (ptr items : BufView R .int) (a w : BufView R .real) (j : Nat)
    (od : List Nat) :
    (tableMulAdj s).evalAt () (ptr, items, a, w, ()) j od
      = accSum 0 (fun k' =>
          a.read (items.read (ptr.read (j : Int) + (k' : Nat)))
            * w.read ((items.read (ptr.read (j : Int) + (k' : Nat))).tdiv s))
        (ptr.read ((j + 1 : Nat) : Int) - ptr.read (j : Int)).toNat := by
  simp only [tableMulAdj, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Expr.loadN, Env.get, Env.set, Bufs.get,
    RBin.eval, IBin.eval, Lemmas.forLoop_acc_fst]
  push_cast
  rfl

end

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The launch of `tableMul` over the `m` rows: the weights are a tensor `m x s`, the connectivity any buffer of
integers (`m * s` entries, row-major). -/
def tableMulT [KernelOps R] {m s n : Nat} (connB : AnyBuf R .int) (a : R^[m, s]) (u : R^[n]) : R^[m] :=
  (tableMul s).run () (connB, ↑a, ↑u, ()) (Fin m)

/-- The launch of `tableMulAdj` over the `n` sources: the transpose is the two buffers of `back : rel[s]`, the
pointer first. -/
def tableMulAdjT [KernelOps R] {m s : Nat} (n : Nat) (ptrB itemsB : AnyBuf R .int) (a : R^[m, s]) (w : R^[m]) :
    R^[n] :=
  (tableMulAdj s).run () (ptrB, itemsB, ↑a, ↑w, ()) (Fin n)

/-- The weight of slot `k` of the row `i`: the specification side of `a[i * s + k]`. -/
def slotW {m s : Nat} (a : R^[m, s]) (i : Fin m) (k : Nat) : R :=
  if h : k < s then a[(i, (⟨k, h⟩ : Fin s))] else 0

/-- A load at an integer: the entry at its decoding, or zero for nothing. -/
theorem getZ_dec {n : Nat} (u : R^[n]) (v : Int) : getZ u v = optGet u (Rel.dec n v) := by
  unfold getZ Rel.dec
  by_cases h : 0 ≤ v ∧ v < n
  · have h' : 0 ≤ v ∧ v.toNat < n := by omega
    rw [dite_eq_left h', dite_eq_left h]
    rfl
  · have h' : ¬(0 ≤ v ∧ v.toNat < n) := by omega
    rw [dite_eq_right h', dite_eq_right h]
    rfl

/-- A load at a position in bounds. -/
theorem getZ_natCast {n : Nat} (u : R^[n]) (i : Nat) (hi : i < n) : getZ u (i : Int) = u[(⟨i, hi⟩ : Fin n)] := by
  have h' : 0 ≤ (i : Int) ∧ (i : Int).toNat < n := by omega
  unfold getZ
  rw [dite_eq_left h']
  rfl

/-- The flat form of the weights at the row-major position of a slot. -/
theorem getZ_flat_slot {m s : Nat} (a : R^[m, s]) (i : Fin m) (k : Nat) (hk : k < s) :
    getZ (flatT a) ((i.val * s + k : Nat) : Int) = slotW a i k := by
  unfold slotW
  rw [dite_eq_left hk]
  exact getZ_flat_pos a (i, ⟨k, hk⟩)

/-- **What `tableMul` computes, in every model**: the sum over the slots of the row, in their order, of the
weight times the entry of `u` that the slot reads (zero for nothing). -/
theorem tableMulT_getElem [KernelOps R] {m s n : Nat} (connB : AnyBuf R .int) (a : R^[m, s]) (u : R^[n])
    (i : Fin m) :
    (tableMulT connB a u)[i]
      = accSum 0 (fun k => slotW a i k * optGet u (Rel.dec n (connB.entry (i.val * s + k)))) s := by
  refine (ElemKernel.Lemmas.getElem_run (tableMul s) _ _ (Fin m) i).trans ?_
  refine (tableMul_evalAt s connB.view (AnyBuf.ofTensor a).view (AnyBuf.ofTensor u).view i.val [m]).trans ?_
  refine Lemmas.accSum_congr _ s fun k hk => ?_
  rw [read_view_flat', read_view, getZ_flat_slot a i k hk, getZ_dec]
  rfl

/-- **What `tableMulAdj` computes, in every model**: the sum over the backward slots of `j`, in their order, of
the backward term of the table (`Rel.bterm`: the weight of the pair `(e, k)` that the slot names, times `w[e]`).
The hypotheses are the part of `Rel.TableOk` that the kernel needs: the row of `j` starts at a position that is
not negative, and its items are positions of the table. -/
theorem tableMulAdjT_getElem [KernelOps R] {m s : Nat} (n : Nat) (connB ptrB itemsB : AnyBuf R .int)
    (a : R^[m, s]) (w : R^[m]) (j : Fin n) (hptr : 0 ≤ ptrB.entry j.val)
    (hitems : ∀ k', k' < (ptrB.entry (j.val + 1) - ptrB.entry j.val).toNat →
      0 ≤ itemsB.entry ((ptrB.entry j.val).toNat + k') ∧ (itemsB.entry ((ptrB.entry j.val).toNat + k')).toNat < s * m) :
    (tableMulAdjT n ptrB itemsB a w)[j]
      = accSum 0 ((Rel.table m s n connB.entry ptrB.entry itemsB.entry).bterm (fun i k _ => slotW a i k * w[i]) j)
          ((Rel.table m s n connB.entry ptrB.entry itemsB.entry).bcount j) := by
  refine (ElemKernel.Lemmas.getElem_run (tableMulAdj s) _ _ (Fin n) j).trans ?_
  refine (tableMulAdj_evalAt s ptrB.view itemsB.view (AnyBuf.ofTensor a).view (AnyBuf.ofTensor w).view j.val
    [n]).trans ?_
  refine Lemmas.accSum_congr _ _ fun k' hk' => ?_
  obtain ⟨h0, hlt⟩ := hitems k' hk'
  -- the item of the slot, as a natural number
  have hq : ptrB.view.read (j.val : Int) + (k' : Nat) = (((ptrB.entry j.val).toNat + k' : Nat) : Int) := by
    rw [Int.natCast_add, Int.toNat_of_nonneg hptr]
    rfl
  rw [hq]
  generalize hP : itemsB.entry ((ptrB.entry j.val).toNat + k') = p at h0 hlt
  have hp : itemsB.view.read (((ptrB.entry j.val).toNat + k' : Nat) : Int) = p := hP
  rw [hp]
  obtain ⟨P, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [Int.toNat_natCast] at hlt
  have hs : 0 < s := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt
  have hd : (P : Int).tdiv (s : Int) = ((P / s : Nat) : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]; rfl
  have hi : P / s < m := Nat.div_lt_of_lt_mul hlt
  have hb : (Rel.table m s n connB.entry ptrB.entry itemsB.entry).bwd j k' = some (⟨P / s, hi⟩, P % s) := by
    show (if h : 0 ≤ itemsB.entry ((ptrB.entry j.val).toNat + k')
        ∧ (itemsB.entry ((ptrB.entry j.val).toNat + k')).toNat < s * m then
      some ((⟨(itemsB.entry ((ptrB.entry j.val).toNat + k')).toNat / s, Nat.div_lt_of_lt_mul h.2⟩ : Fin m),
        (itemsB.entry ((ptrB.entry j.val).toNat + k')).toNat % s) else none) = _
    simp only [hP, Int.toNat_natCast, Int.natCast_nonneg, hlt, and_self, ↓reduceDIte]
  unfold Rel.bterm
  rw [hb, hd, read_view_flat', read_view]
  have e : (P : Int) = (((P / s) * s + P % s : Nat) : Int) := by rw [Nat.div_add_mod']
  rw [e, getZ_flat_slot a ⟨P / s, hi⟩ (P % s) (Nat.mod_lt _ hs), getZ_natCast w (P / s) hi]

end

/-- Over `ℝ`, `tableMul` is the gather through the table. -/
theorem tableMulT_eq_gather {m s n : Nat} (connB ptrB itemsB : AnyBuf ℝ .int) (a : ℝ^[m, s]) (u : ℝ^[n])
    (i : Fin m) :
    (tableMulT connB a u)[i]
      = (Rel.table m s n connB.entry ptrB.entry itemsB.entry).gather (slotW a) (fun j => u[j]) i := by
  rw [tableMulT_getElem, Lemmas.accSum_eq_sum, zero_add]
  unfold Rel.gather
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k < s := Finset.mem_range.mp hk
  have hf : (Rel.table m s n connB.entry ptrB.entry itemsB.entry).fwd i k
      = Rel.dec n (connB.entry (i.val * s + k)) := ite_eq_left hk
  unfold Rel.fterm
  rw [hf]
  cases Rel.dec n (connB.entry (i.val * s + k)) <;> simp [optGet]

/-- Over `ℝ`, `tableMulAdj` is the gather over the backward enumeration of the table. -/
theorem tableMulAdjT_eq_gatherT {m s : Nat} (n : Nat) (connB ptrB itemsB : AnyBuf ℝ .int) (a : ℝ^[m, s])
    (w : ℝ^[m]) (j : Fin n) (hptr : 0 ≤ ptrB.entry j.val)
    (hitems : ∀ k', k' < (ptrB.entry (j.val + 1) - ptrB.entry j.val).toNat →
      0 ≤ itemsB.entry ((ptrB.entry j.val).toNat + k') ∧ (itemsB.entry ((ptrB.entry j.val).toNat + k')).toNat < s * m) :
    (tableMulAdjT n ptrB itemsB a w)[j]
      = (Rel.table m s n connB.entry ptrB.entry itemsB.entry).gatherT (slotW a) (fun i => w[i]) j := by
  rw [tableMulAdjT_getElem n connB ptrB itemsB a w j hptr hitems, Lemmas.accSum_eq_sum, zero_add]
  rfl

/-- **The adjoint identity of the kernel pair**, over `ℝ`: `⟨tableMul a u, w⟩ = ⟨u, tableMulAdj a w⟩`, for every
number of slots and all buffers of integers whose entries pass the check of a table (`Rel.TableOk`). It is the transposition law of the table. -/
theorem tableMul_adjoint {m s n : Nat} (connB ptrB itemsB : AnyBuf ℝ .int)
    (hok : Rel.TableOk m s n connB.entry ptrB.entry itemsB.entry)
    (a : ℝ^[m, s]) (u : ℝ^[n]) (w : ℝ^[m]) :
    ∑ i : Fin m, w[i] * (tableMulT connB a u)[i] = ∑ j : Fin n, u[j] * (tableMulAdjT n ptrB itemsB a w)[j] := by
  have key := Rel.Lemmas.Transposed.adjoint (Rel.Lemmas.table_transposed m s n _ _ _ hok) (slotW a) (fun j => u[j]) (fun i => w[i])
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (key.trans (Finset.sum_congr rfl fun j _ => ?_))
  · rw [tableMulT_eq_gather connB ptrB itemsB]
  · rw [tableMulAdjT_eq_gatherT n connB ptrB itemsB a w j (hok.2.2.2 j.val j.isLt)
      fun k' hk' => (hok.1 j.val j.isLt k' hk').1]

/-- **The adjoint identity for a table that passes the check**: with the buffers of the table (`Table.connBuf?`,
`Table.ptrBuf?`, `Table.itemsBuf?`), for all weights and all `u`, `w`. Nothing about the table is assumed beyond
`t.check = true`, which is computed once where the table is built. -/
theorem tableMul_adjoint_table (t : Table) (h : t.check = true) {connB ptrB itemsB : AnyBuf ℝ .int}
    (hc : t.connBuf? = some connB) (hp : t.ptrBuf? = some ptrB) (hi : t.itemsBuf? = some itemsB)
    (a : ℝ^[t.m, t.s]) (u : ℝ^[t.n]) (w : ℝ^[t.m]) :
    ∑ i : Fin t.m, w[i] * (tableMulT connB a u)[i]
      = ∑ j : Fin t.n, u[j] * (tableMulAdjT t.n ptrB itemsB a w)[j] :=
  tableMul_adjoint connB ptrB itemsB ((Table.Lemmas.tableOk_bufs t) h hc hp hi) a u w

/--
info: 'NumLean.Tests.KernelLang.Relations.tableMul_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tableMul_adjoint

/--
info: 'NumLean.Tests.KernelLang.Relations.tableMul_adjoint_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tableMul_adjoint_table

/--
info: 'NumLean.Tests.KernelLang.Relations.tableMulT_getElem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tableMulT_getElem

/--
info: 'NumLean.Tests.KernelLang.Relations.tableMulAdjT_getElem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tableMulAdjT_getElem

/-- The pair on host tensors (the interpreter) against plain Lean loops in the order of `tableMulT_getElem` and
`tableMulAdjT_getElem`, bit for bit, and the adjoint identity within rounding: a table of `m` rows of `s` slots
into `n` sources, a seventh of its entries nothing, its transpose built and checked once. -/
def runTablePair : IO Unit := do
  let (m, s, n) := (57, 5, 23)
  let conn : Array Int32 := Array.ofFn fun (p : Fin (m * s)) =>
    if p.val % 7 == 3 then -1 else Int32.ofNat (Util.gen 0 p.val % n)
  let T := Table.transpose m s n conn
  check T.check "the transpose of the table fails the check"
  -- the transpose is the stable counting sort of the positions by their entry (the positions of a source in order)
  let itemsRef : Array Int32 := ((List.range n).flatMap fun j =>
    (List.range (m * s)).filter fun p => conn[p]!.toInt == (j : Int)).toArray.map Int32.ofNat
  check (T.items == itemsRef) "the items of the transpose are not the positions sorted by source"
  -- an index array as a buffer of integers: its entries, in 32-bit words
  let idx := IndexArray.ofArray (T.items.map fun v => v.toInt.toNat)
  let some idxB := AnyBuf.ofIndexArray? (R := Float64) idx | throw (IO.userError "the items do not fit a word")
  check ((List.range (T.items.size + 2)).all fun q => idxB.entry q == (T.items.getD q 0).toInt)
    "AnyBuf.ofIndexArray? does not read the entries of the index array"
  check ((idxB.store?.map (·.kind)) == some (4, false)) "AnyBuf.ofIndexArray? of small entries is not in 32-bit words"
  let some connH := T.connBuf? (R := Float64) | throw (IO.userError "the table is out of range")
  let some ptrH := T.ptrBuf? (R := Float64) | throw (IO.userError "the pointer is out of range")
  let some itemsH := T.itemsBuf? (R := Float64) | throw (IO.userError "the items are out of range")
  let a : Float64^[m, s] := Tensor.ofFn fun ik => Util.g64 3 (ik.1.val * s + ik.2.val)
  let u : Float64^[n] := Tensor.ofFn fun j => Util.g64 29 j.val
  let w : Float64^[m] := Tensor.ofFn fun i => Util.g64 11 i.val
  let (aA, uA, wA) := (a.data.toArray, u.data.toArray, w.data.toArray)
  let yH : Float64^[m] := tableMulT connH a u
  let y := yH.data.toArray
  let yS : Array Float := Array.ofFn fun (i : Fin m) => (List.range s).foldl (fun acc k =>
    let c := conn[i.val * s + k]!.toInt
    acc + aA[i.val * s + k]! * (if 0 ≤ c ∧ c < n then uA[c.toNat]! else 0)) 0
  check (mism64 y yS == 0) "tableMul differs from its specification"
  let bH : Float64^[n] := tableMulAdjT n ptrH itemsH a w
  let b := bH.data.toArray
  let bS : Array Float := Array.ofFn fun (j : Fin n) =>
    (List.range (T.ptr[j.val + 1]!.toInt - T.ptr[j.val]!.toInt).toNat).foldl (fun acc k' =>
      let p := T.items[T.ptr[j.val]!.toInt.toNat + k']!.toInt.toNat
      acc + aA[p]! * wA[p / s]!) 0
  check (mism64 b bS == 0) "tableMulAdj differs from its specification"
  let (lhs, rhs) := (dotA y wA, dotA uA b)
  let d := (lhs - rhs).abs
  check (lhs.abs ≥ 1e-3 && d ≤ 1e-13) s!"tableMul: the adjoint identity fails: {lhs} vs {rhs}"

#eval runTablePair

end NumLean.Tests.KernelLang.Relations
