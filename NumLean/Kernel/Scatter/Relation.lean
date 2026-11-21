module

public import NumLean.Kernel.IR.KFun
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.Run.Buffers
public import NumLean.Kernel.Run.BuffersLemmas

/-!
# Relations that come with their transpose

A kernel is a gather: the work item of the output element `i` reads its inputs at indices it computes. The adjoint
of a gather is a scatter-add, which a per-element kernel cannot write. But if the index map is given **in both
directions**, the adjoint is a gather again:

* forward: destination `i`, slot `k < fcount i` ↦ the source `j` it reads, or nothing;
* backward: source `j`, slot `k' < bcount j` ↦ the pair `(i, k)` that reads `j`, or nothing;
* one law (`Rel.Transposed`): the backward enumeration of `j` lists exactly the forward pairs that hit `j`, each
  once.

From the law alone (`Rel.Lemmas.Transposed.sum_eq`), for every weight `φ`:

    ∑ i, ∑ k < fcount i, φ i k (fwd i k)  =  ∑ j, ∑ k' < bcount j, φ (bwd j k').1 (bwd j k').2 j

(terms with "nothing" are zero). With `φ i k j = w i * a i k * u j` this is `⟨A u, w⟩ = ⟨u, Aᵀ w⟩` for the gather
`(A u) i = ∑ k, a i k * u (fwd i k)` and the gather `(Aᵀ w) j = ∑ k', a (bwd j k') * w (bwd j k').1`: one writer
per output element, a fixed order of additions, nothing checked at a launch.

Instances:

* `Rel.shiftN`, `Rel.shift2`: a stencil on a grid, slot `k` reads at the constant offset `off k`, nothing outside
  the extents (the grids of the two sides may have different extents: nodes and cells). The backward enumeration
  is the shift by `-off k`; no index array exists. `shiftN` is any number of axes.
* `Rel.table`: an explicit table (`conn`, a row of `s` slots per destination) with its transpose in CSR form
  (`ptr`, `items`). The law is a decidable property of the three arrays (`Rel.TableOk`, `Rel.Lemmas.table_transposed`),
  checked once when the table is built (`Table.transpose`, `Table.check`).

The kernel side of the grid shift is the kernel function `shiftIdx` (specification `shiftFlat`): the row-major
position of the shifted index, or `-1` for nothing; a load at `-1` is zero.

The theorems are in `Scatter/RelationLemmas.lean`, in the namespaces `Rel.Lemmas` (with `Rel.Lemmas.Transposed`,
`Rel.Lemmas.TableOk`), `Table.Lemmas` and `NumLean.KernelLang.Lemmas`. Proof obligation kept here: `Rel.Lemmas.cond_and5`,
which the proof of the kernel function `shiftIdx` uses.
-/

@[expose] public section

namespace NumLean.KernelLang

set_option linter.deprecated false

/-- A relation between destinations `I` and sources `J`, enumerated from both sides. -/
structure Rel (I J : Type) where
  /-- The number of slots of the destination `i`. -/
  fcount : I → Nat
  /-- The source that slot `k` of the destination `i` reads, or nothing. -/
  fwd : I → Nat → Option J
  /-- The number of slots of the source `j`. -/
  bcount : J → Nat
  /-- The destination and its slot that read `j`, by the backward slot; or nothing. -/
  bwd : J → Nat → Option (I × Nat)

namespace Rel

variable {I J : Type}

/-- **The transposition law**: the backward enumeration of `j` lists exactly the forward pairs `(i, k)` with
`fwd i k = some j`, each once. -/
structure Transposed (r : Rel I J) : Prop where
  sound : ∀ j k' i k, k' < r.bcount j → r.bwd j k' = some (i, k) → k < r.fcount i ∧ r.fwd i k = some j
  complete : ∀ i k j, k < r.fcount i → r.fwd i k = some j → ∃ k', k' < r.bcount j ∧ r.bwd j k' = some (i, k)
  inj : ∀ j k₁ k₂ p, k₁ < r.bcount j → k₂ < r.bcount j → r.bwd j k₁ = some p → r.bwd j k₂ = some p → k₁ = k₂

/-- The term of a forward slot: `φ i k j` when the slot reads `j`, zero when it reads nothing. -/
def fterm {M : Type} [Zero M] (r : Rel I J) (φ : I → Nat → J → M) (i : I) (k : Nat) : M :=
  match r.fwd i k with
  | some j => φ i k j
  | none => 0

/-- The term of a backward slot: `φ i k j` when the slot of `j` names the pair `(i, k)`, zero for nothing. -/
def bterm {M : Type} [Zero M] (r : Rel I J) (φ : I → Nat → J → M) (j : J) (k' : Nat) : M :=
  match r.bwd j k' with
  | some p => φ p.1 p.2 j
  | none => 0

/-- The gather through the relation with the weights `a`: `(A u) i = ∑ k, a i k * u (fwd i k)`. -/
def gather [Fintype I] {M : Type} [CommSemiring M] (r : Rel I J) (a : I → Nat → M) (u : J → M) (i : I) : M :=
  ∑ k ∈ Finset.range (r.fcount i), r.fterm (fun i k j => a i k * u j) i k

/-- Its transpose, a gather over the backward enumeration: `(Aᵀ w) j = ∑ k', a i k * w i` with
`(i, k) = bwd j k'`. One writer per `j`, the additions in the order of the backward slots. -/
def gatherT [Fintype I] {M : Type} [CommSemiring M] (r : Rel I J) (a : I → Nat → M) (w : I → M) (j : J) : M :=
  ∑ k' ∈ Finset.range (r.bcount j), r.bterm (fun i k _ => a i k * w i) j k'

/-! ### Relations whose backward slot is the forward slot -/

/-- A relation with `s` slots on both sides in which the backward slot `k` of `j` names the forward slot `k`: a
partial map `f k : I → J` per slot, with its partial inverse `g k`. -/
def ofSlots (s : Nat) (f : Nat → I → Option J) (g : Nat → J → Option I) : Rel I J where
  fcount _ := s
  fwd i k := f k i
  bcount _ := s
  bwd j k := (g k j).map fun i => (i, k)

/-! ### The grid shift -/

/-- One axis: the index `i + off` of an axis with `m` points, or nothing outside. -/
def shift1 (m : Nat) (off : Int) (i : Nat) : Option (Fin m) :=
  if h : 0 ≤ (i : Int) + off ∧ (i : Int) + off < m then some ⟨((i : Int) + off).toNat, by omega⟩ else none

/-- Any number of axes: the multi-index `i + off` in the grid with the extents `m`, or nothing when it is outside
on some axis. -/
def shiftAxes {d : Nat} (m : Fin d → Nat) (off : Fin d → Int) (i : Fin d → Nat) : Option ((a : Fin d) → Fin (m a)) :=
  if h : ∀ a, 0 ≤ (i a : Int) + off a ∧ (i a : Int) + off a < m a then
    some fun a => ⟨((i a : Int) + off a).toNat, by have := h a; omega⟩
  else none

/-- **The stencil on a grid with any number of axes**: slot `k < s` of the node `i` of the grid with the extents
`n` reads the node `i + off k` of the grid with the extents `m`, nothing when that is outside. Backward: slot `k`
of `j` is read by `j - off k` through its slot `k`. No index array: both directions are arithmetic. -/
def shiftN {d : Nat} (n m : Fin d → Nat) (s : Nat) (off : Nat → Fin d → Int) :
    Rel ((a : Fin d) → Fin (n a)) ((a : Fin d) → Fin (m a)) :=
  ofSlots s (fun k i => shiftAxes m (off k) fun a => (i a).val) (fun k j => shiftAxes n (fun a => -off k a) fun a => (j a).val)

/-- Two axes: the point `(iy + dy, ix + dx)` of the grid `my x mx`, or nothing outside. -/
def shiftPt (my mx : Nat) (dy dx : Int) (iy ix : Nat) : Option (Fin my × Fin mx) :=
  (shift1 my dy iy).bind fun jy => (shift1 mx dx ix).map fun jx => (jy, jx)

/-- **The stencil on a grid with two axes**, over the index type of NumLean's `R^[ny, nx]`: slot `k` of the node
`(iy, ix)` reads `(iy + (off k).1, ix + (off k).2)` of the grid `my x mx`. -/
def shift2 (ny nx my mx : Nat) (s : Nat) (off : Nat → Int × Int) : Rel (Fin ny × Fin nx) (Fin my × Fin mx) :=
  ofSlots s (fun k i => shiftPt my mx (off k).1 (off k).2 i.1.val i.2.val)
    (fun k j => shiftPt ny nx (-(off k).1) (-(off k).2) j.1.val j.2.val)

/-! ### The explicit table -/

/-- An integer as an index below `n`, or nothing. -/
def dec (n : Nat) (v : Int) : Option (Fin n) :=
  if h : 0 ≤ v ∧ v < n then some ⟨v.toNat, by omega⟩ else none

/-- **A table with its transpose in CSR form.** Forward: `conn (i * s + k)` is the source of slot `k < s` of the
destination `i < m` (any integer outside `[0, n)` is nothing). Backward: the slots of the source `j` are the
positions `ptr j ≤ q < ptr (j + 1)` of `items`, and `items q = i * s + k` is the position in `conn` of a pair that
reads `j`. -/
def table (m s n : Nat) (conn ptr items : Nat → Int) : Rel (Fin m) (Fin n) where
  fcount _ := s
  fwd i k := if k < s then dec n (conn (i.val * s + k)) else none
  bcount j := (ptr (j.val + 1) - ptr j.val).toNat
  bwd j k' :=
    let p := items ((ptr j.val).toNat + k')
    if h : 0 ≤ p ∧ p.toNat < s * m then some (⟨p.toNat / s, Nat.div_lt_of_lt_mul h.2⟩, p.toNat % s) else none

/-- The property of the three arrays that makes the table a transposed relation. Every quantifier is bounded:
it is decidable, and `Table.check` computes it. -/
def TableOk (m s n : Nat) (conn ptr items : Nat → Int) : Prop :=
  -- every item of the row of `j` is a position of `conn` that holds `j`
  (∀ j, j < n → ∀ k', k' < (ptr (j + 1) - ptr j).toNat →
    (0 ≤ items ((ptr j).toNat + k') ∧ (items ((ptr j).toNat + k')).toNat < s * m) ∧
      conn (items ((ptr j).toNat + k')).toNat = j) ∧
  -- every position of `conn` that holds a source is an item of the row of that source
  (∀ i, i < m → ∀ k, k < s → 0 ≤ conn (i * s + k) → conn (i * s + k) < n →
    ∃ k', k' < (ptr ((conn (i * s + k)).toNat + 1) - ptr (conn (i * s + k)).toNat).toNat ∧
      items ((ptr (conn (i * s + k)).toNat).toNat + k') = ((i * s + k : Nat) : Int)) ∧
  -- no item twice in a row
  (∀ j, j < n → ∀ k₁, k₁ < (ptr (j + 1) - ptr j).toNat → ∀ k₂, k₂ < k₁ →
    items ((ptr j).toNat + k₁) ≠ items ((ptr j).toNat + k₂)) ∧
  -- every row starts at a position, so a kernel that loops from `ptr j` reads the items of the row
  (∀ j, j < n → 0 ≤ ptr j)

instance (m s n : Nat) (conn ptr items : Nat → Int) : Decidable (TableOk m s n conn ptr items) := by
  unfold TableOk; infer_instance

end Rel

/-! ### The kernel side of the grid shift -/

/-- The grid shift on row-major positions: `g` is a position in a grid with rows of `nx` points; the result is the
position of the point at the offset `(dy, dx)` in the grid `my x mx`, or `-1` when that point is outside (or when
`g` is itself negative: nothing stays nothing). -/
def Rel.shiftFlat (g nx my mx dy dx : Int) : Int :=
  if 0 ≤ g ∧ 0 ≤ g.tdiv nx + dy ∧ g.tdiv nx + dy < my ∧ 0 ≤ g.tmod nx + dx ∧ g.tmod nx + dx < mx then
    (g.tdiv nx + dy) * mx + (g.tmod nx + dx)
  else -1

/-- An optional point of a grid `my x mx` as a row-major position: `-1` for nothing. -/
def Rel.enc2 {my mx : Nat} : Option (Fin my × Fin mx) → Int
  | some j => ((j.1.val * mx + j.2.val : Nat) : Int)
  | none => -1

/-- Proof obligation of the kernel function `shiftIdx` (its field `correct`): five nested conditionals with one
`else` value are one conditional on the conjunction. -/
theorem Rel.Lemmas.cond_and5 {α : Type} (a b c d e : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    [Decidable e] (x y : α) :
    (bif decide a && (decide b && (decide c && (decide d && decide e))) then x else y)
      = if a ∧ b ∧ c ∧ d ∧ e then x else y := by
  by_cases a <;> by_cases b <;> by_cases c <;> by_cases d <;> by_cases e <;> simp [*]

/-- **The grid shift in a kernel**: `shiftIdx(g, nx, my, mx, dy, dx)` is the row-major position of the neighbour of
`g` at the offset `(dy, dx)`, or `-1` (a load there is zero). The forward enumeration of the stencil relation is
`shiftIdx(i, nx, my, mx, dy, dx)`, the backward one `shiftIdx(j, mx, ny, nx, -dy, -dx)`. -/
kernel_fn shiftIdx (g nx my mx dy dx : int) : int where
  spec := Rel.shiftFlat g nx my mx dy dx
  impl :=
    let jy := g / nx + dy
    let jx := g % nx + dx
    return select(g >= 0 && jy >= 0 && jy < my && jx >= 0 && jx < mx, jy * mx + jx, -1)
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    simp only [Stmt.eval, Expr.eval, Env.set, Env.get, Vars.vals, IBin.eval, Cmp.evalInt, Rel.shiftFlat]
    exact congrArg (fun v => Env.set d v ρ) (Rel.Lemmas.cond_and5 _ _ _ _ _ _ _)

/-! ### A table on the host, and the builder of its transpose -/

/-- A table of `m` rows of `s` slots with entries in `[0, n)` (anything else is nothing), and its transpose in CSR
form, as arrays of 32-bit integers: what the kernels read. -/
structure Table where
  m : Nat
  s : Nat
  n : Nat
  /-- `m * s` entries, row-major. -/
  conn : Array Int32
  /-- `n + 1` entries: the items of the source `j` are at the positions `ptr[j] ≤ q < ptr[j + 1]`. -/
  ptr : Array Int32
  /-- The positions in `conn` of the entries that are sources, sorted by source and then by position. -/
  items : Array Int32

namespace Table

/-- **The builder of the transpose**: a stable counting sort of the positions of `conn` by their entry. The items
of a source come in increasing position, so the order of the additions of a gather over them is fixed. -/
def transpose (m s n : Nat) (conn : Array Int32) : Table := Id.run do
  let entry (p : Nat) : Option Nat :=
    let v := (conn.getD p (-1)).toInt
    if 0 ≤ v ∧ v < n then some v.toNat else none
  let mut ptr : Array Nat := Array.replicate (n + 1) 0
  for p in [0:m * s] do
    if let some j := entry p then ptr := ptr.modify (j + 1) (· + 1)
  for j in [0:n] do
    ptr := ptr.modify (j + 1) (· + ptr[j]!)
  let mut next := ptr
  let mut items : Array Int32 := Array.replicate ptr[n]! 0
  for p in [0:m * s] do
    if let some j := entry p then
      items := items.set! next[j]! (Int32.ofNat p)
      next := next.modify j (· + 1)
  return { m, s, n, conn, ptr := ptr.map Int32.ofNat, items }

/-- The relation of the table. -/
def rel (t : Table) : Rel (Fin t.m) (Fin t.n) :=
  Rel.table t.m t.s t.n (fun p => (t.conn.getD p (-1)).toInt) (fun j => (t.ptr.getD j 0).toInt)
    (fun q => (t.items.getD q (-1)).toInt)

/-- **The checker**: the decision of `Rel.TableOk` for the arrays of the table. It is run once, when the table is
built; no launch checks anything. -/
def check (t : Table) : Bool :=
  decide (Rel.TableOk t.m t.s t.n (fun p => (t.conn.getD p (-1)).toInt) (fun j => (t.ptr.getD j 0).toInt)
    (fun q => (t.items.getD q (-1)).toInt))

/-! #### The table as inputs of a kernel

In a kernel header the transpose is one input `back : rel[s]`, which takes two places in the tuple of inputs: the
pointer and the items. The buffers made here carry the ranges of their entries (`0 … number of items` for the
pointer, `0 … m * s - 1` for the items), checked in one pass, so a loop `for (e, a) in back[i] do …` and the loads
at `e` fit 32-bit integers. -/

section Bufs

variable {R Rs : Type} [NumLean.ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type}
  [NumLean.SmallTensorOps R Rt] [NumLean.HasDefaultFlatRepr R Rs] [NumLean.ArrayType Rs R]

open NumLean in
/-- The pointer of the transpose as an input buffer, with the range `0 … number of items`; `none` if an entry is
outside. -/
def ptrBuf? (t : Table) : Option (AnyBuf R .int) :=
  AnyBuf.ofInt32In? (Tensor.ofFn fun i : Fin (t.n + 1) => t.ptr.getD i.val 0 : Tensor Int32 (Fin (t.n + 1)))
    0 t.items.size

open NumLean in
/-- The items of the transpose as an input buffer, with the range `0 … m * s - 1`; `none` if an entry is
outside. -/
def itemsBuf? (t : Table) : Option (AnyBuf R .int) :=
  AnyBuf.ofInt32In? (Tensor.ofFn fun i : Fin t.items.size => t.items.getD i.val 0 : Tensor Int32 (Fin t.items.size))
    0 ((t.m * t.s : Nat) - 1 : Int)

open NumLean in
/-- The connectivity as an input buffer of extents `[m, s]`, with the range `-1 … n - 1` (`-1` for nothing);
`none` if an entry is outside. -/
def connBuf? (t : Table) : Option (AnyBuf R .int) :=
  AnyBuf.ofInt32In? (Tensor.ofFn fun i : Fin t.m × Fin t.s => t.conn.getD (i.1.val * t.s + i.2.val) (-1) :
    Tensor Int32 (Fin t.m × Fin t.s)) (-1) ((t.n : Int) - 1)

end Bufs

end Table

end NumLean.KernelLang
