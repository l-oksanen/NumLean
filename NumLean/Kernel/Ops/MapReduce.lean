module

public import NumLean.Kernel.Lib.MapReduceLemmas
public import NumLean.Kernel.Ops.Map

/-!
# The reductions of an element-wise map by the kernels of their tree

* `gatherMap k params xs xmap`: **the tree `k` at the entries of a layout, into a fresh tensor**: `out[t] := k(xs[xmap t])`
  for the `t` of the shape in the order of `IndexType.fromFin`: one launch of `MapExpr.gmapN k` over the normalised
  axes of the layout. A device computes the entries of a reduction with it in parallel;
* `mapMaxSeg C k params xs xmap`: the same fold **by segments of `C` entries**: the maxima of the segments in
  parallel (`MapExpr.maxSegN`), then their left fold by one work item; the fold of the law when `ROps.max` is
  associative (`Ops.Lemmas.mapMaxSeg_eq_foldl`), what a device runs;
* `mapMaxSeg2 C₁ C₂ k params xs xmap`: the same on two levels (the maxima of the segments of `C₁` entries folded
  by segments of `C₂`): about `3 ∛n` steps in a row for `C₁ = C₂ = ∛n`;
* `mapMax k params xs xmap`: **the left fold of `ROps.max` over the tree at the entries of a layout**, from the
  first one: one launch of `MapExpr.maxN k` by one work item, into a fresh tensor of one entry. Exactly
  `ArrayType.tensorMapMax f`, the law of `TensorKernelOps.tensorMapMax`, when the tree computes `f`
  (`Ops.Lemmas.mapMax_eq_foldl`, `Ops/MapReduceLemmas.lean`): the kernel does the operations of the fold in its
  order.

Both hand the backend the kernel object of a table built once (`MapExpr.gmapFamCached`, `maxFamCached`). The
theorems are in `Ops/MapReduceLemmas.lean`, proved in `Ops/Internal/MapReduce.lean`. No theorem is kept here: the
proofs the launches take are `MapExpr.Lemmas.gmapN_independent`, `maxN_independent`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`out[t] := k(xs[xmap t])` for every `t` of the shape, into a fresh tensor**: one launch of `MapExpr.gmapN k`
over the normalised axes of the layout. -/
@[inline] def gatherMap {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) : R^[shape.numel] :=
  let l := Layout.offZ xmap :: Axes.strides (Layout.axes1 xmap) 0
  let g := Layout.grid1 xmap
  (k.gmapN g.dims.length).runNew (k.layoutParams _ (fun j => l.getD j 0) params) (AnyBuf.ofTensor xs, ()) g
    shape.numel (MapExpr.Lemmas.gmapN_independent k _ _ params _ _ shape.numel)
    (K := k.gmapFamCached g.dims.length) (LazyCached.Lemmas.get_table _ _ _)

/-- **The left fold of `ROps.max` over the tree at the entries of a layout**, from the first one: one launch of
`MapExpr.maxN k` by one work item over the normalised axes of the layout. -/
@[inline] def mapMax {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) : R :=
  let L := Layout.ints1List ((Layout.axes1 xmap).map (·.1)) (Layout.offZ xmap) (Axes.strides (Layout.axes1 xmap) 0)
  let r := (Layout.dims1 xmap).length
  ((k.maxN r).runNew (k.foldParams r (fun j => L.getD j 0) (shape.numel : Int) params) (AnyBuf.ofTensor xs, ())
    (1 : Nat) 1 (MapExpr.Lemmas.maxN_independent k _ _ _ params _ 1)
    (K := k.maxFamCached r) (LazyCached.Lemmas.get_table _ _ _))[(0 : Fin 1)]

/-- **The left fold of `ROps.max` over the tree at the entries of a layout, by segments**: one launch of
`MapExpr.maxSegN k` over `⌈n / C⌉` work items (the maxima of the segments of `C` entries, in parallel), then the left
fold of their maxima by one work item (`mapMax` of the tree `var 0`). The fold of the law when `ROps.max` is
associative (`Ops.Lemmas.mapMaxSeg_eq_foldl`): a device runs it. -/
@[inline] def mapMaxSeg (C : Nat) {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) : R :=
  let L := Layout.ints1List ((Layout.axes1 xmap).map (·.1)) (Layout.offZ xmap) (Axes.strides (Layout.axes1 xmap) 0)
  let r := (Layout.dims1 xmap).length
  let C' := max C 1
  let G := (shape.numel + C' - 1) / C'
  let parts : R^[G] := (k.maxSegN r).runNew
    (k.segParams r (fun j => L.getD j 0) (shape.numel : Int) (C' : Int) params) (AnyBuf.ofTensor xs, ())
    (G : Nat) G (MapExpr.Lemmas.maxSegN_independent k _ _ _ _ params _ _ G)
    (K := k.maxSegFamCached r) (LazyCached.Lemmas.get_table _ _ _)
  mapMax (.var 0 : MapExpr R 1 0) ![] parts (Layout.id h(G))

/-- **The left fold of `ROps.max` by segments, on two levels**: the maxima of the segments of `C₁` entries in
parallel (`MapExpr.maxSegN`), then the fold of these maxima by segments of `C₂` (`mapMaxSeg`): about `C₁ + C₂ + n / (C₁
C₂)` steps in a row. The fold of the law when `ROps.max` is associative (`Ops.Lemmas.mapMaxSeg2_eq_foldl`). -/
@[inline] def mapMaxSeg2 (C₁ C₂ : Nat) {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R)
    (xs : R^[n]) (xmap : Layout shape h(n)) : R :=
  let L := Layout.ints1List ((Layout.axes1 xmap).map (·.1)) (Layout.offZ xmap) (Axes.strides (Layout.axes1 xmap) 0)
  let r := (Layout.dims1 xmap).length
  let C' := max C₁ 1
  let G := (shape.numel + C' - 1) / C'
  let parts : R^[G] := (k.maxSegN r).runNew
    (k.segParams r (fun j => L.getD j 0) (shape.numel : Int) (C' : Int) params) (AnyBuf.ofTensor xs, ())
    (G : Nat) G (MapExpr.Lemmas.maxSegN_independent k _ _ _ _ params _ _ G)
    (K := k.maxSegFamCached r) (LazyCached.Lemmas.get_table _ _ _)
  mapMaxSeg C₂ (.var 0 : MapExpr R 1 0) ![] parts (Layout.id h(G))

end NumLean.KernelLang.Ops
