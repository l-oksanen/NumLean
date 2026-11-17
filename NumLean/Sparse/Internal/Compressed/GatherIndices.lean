module

public import NumLean.Sparse.Internal.Compressed.ConversionKernels
public import NumLean.Storage.Internal.IndexArray.Dispatch
public import NumLean.Sparse.Internal.CooTensor.RunsSpec

/-!
# `CompressedLayout.Internal.gatherIndices`: the gather of an index array through a permutation

`gatherIndices x bound hb perm` is the array of the entries `x[perm p]`, `p < n`: an index array moved into
the order of a permutation `perm` (a `LookupMap n n`, sorted position ↦ source position), all below `bound`.
Its meaning is the cold formula `gatherIndicesFormula` (`IndexArray.ofFn` of the entries), and its code is the
template of `IndexArray/Dispatch.lean`: one `withStorage` whose function is one call of `gatherIndicesArray`,
which runs `gatherKernel` (`ConversionKernels.lean`) on the store and falls back to the formula where it gives
`none`. The output keeps the entry type of the input.

* `getElem_gatherKernel`: the law of the kernel, `entry (Quot.mk _ r) p = entry x (perm.get p)` for the store of
  `x`. The loop pushes the entries in order, so an entry already pushed is read with `get_wrap_push_lt`, the new
  one with `get_wrap_push_size`, and the source entry through the link `hx` (`toNat_uget_eq_entry`) at the
  position that `sourceAt` reads (`CooTensor.Internal.toNat_sourceAt`).
* `gatherIndices_eq`, `getElem_gatherIndices`, `bounded_gatherIndices`: the characterizing facts.

`gatherIndices` is `@[inline]`, as every `Internal` operation of the template: its body is one `withStorage` call,
so the conversion kernel that calls it gets one dispatch with a kernel copy per storage, and the IR check reads
that dispatch through a `@[noinline]` caller (an importing module sees no IR body of a compiled definition).
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal Tensor

variable {ι : Type} [IndexInteger ι] {n : Nat}

/-- The loop invariant of `gatherLoop`: from the position `p` on, with the entries `x[perm j]` pushed for
`j < p`, the loop ends with those for `j < n`. -/
theorem gatherLoop_inv {x : Quot (IndexArray.Storage.Equiv (n := n))} (s : Store ι) (hs : size s = n)
    (hx : Quot.mk _ (wrap s hs) = x) (perm : LookupMap n n) (hn : n < USize.size) (nu : USize)
    (hnu : nu.toNat = n) :
    ∀ (d : Nat) (p : USize) (out : Store ι), n - p.toNat = d → p.toNat ≤ n → size out = p.toNat →
      (∀ (j : Nat) (hj : j < size out) (hjn : j < n),
        (wrap out rfl).get ⟨j, hj⟩ = entry x (perm.get ⟨j, hjn⟩)) →
      size (gatherLoop s hs perm hn nu hnu p out) = n ∧
        ∀ (j : Nat) (hj : j < size (gatherLoop s hs perm hn nu hnu p out)) (hjn : j < n),
          (wrap (gatherLoop s hs perm hn nu hnu p out) rfl).get ⟨j, hj⟩ = entry x (perm.get ⟨j, hjn⟩) := by
  intro d
  induction d with
  | zero =>
    intro p out hd hp hsz hinv
    have hpu : ¬ p < nu := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    have e : gatherLoop s hs perm hn nu hnu p out = out := by
      rw [gatherLoop]; simp only [hpu, ↓reduceDIte]
    rw [e]
    exact ⟨by omega, hinv⟩
  | succ d ih =>
    intro p out hd hp hsz hinv
    have hpu : p < nu := by rw [USize.lt_iff_toNat_lt]; omega
    have hp' : p.toNat < n := hnu ▸ USize.lt_iff_toNat_lt.mp hpu
    have hp1 := USize.toNat_add_one_of_lt hpu
    have e : gatherLoop s hs perm hn nu hnu p out = gatherLoop s hs perm hn nu hnu (p + 1)
        (push out (uget s (CooTensor.Internal.sourceAt perm hn p hp').1
          (hs ▸ (CooTensor.Internal.sourceAt perm hn p hp').2))) := by
      rw [gatherLoop]; simp only [hpu, ↓reduceDIte]
    rw [e]
    have hsrc := CooTensor.Internal.toNat_sourceAt perm hn p hp'
    have hread : toNat (uget s (CooTensor.Internal.sourceAt perm hn p hp').1
        (hs ▸ (CooTensor.Internal.sourceAt perm hn p hp').2)) = entry x (perm.get ⟨p.toNat, hp'⟩) := by
      rw [toNat_uget_eq_entry hx]
      congr 1
      exact Fin.ext hsrc
    refine ih (p + 1) _ (by omega) (by omega) (by rw [size_push, hsz, hp1]) (fun j hj hjn => ?_)
    have hj' : j < size out + 1 := by rwa [size_push] at hj
    by_cases hlt : j < size out
    · rw [get_wrap_push_lt out _ j hj hlt (by omega)]
      exact hinv j hlt hjn
    · have hjp : j = size out := by omega
      rw [get_wrap_push_size out _ j hj hjp (by omega), hread]
      congr 2
      exact Fin.ext (by simp only; omega)

/-- Entry `p` of `wrap out h` is that of `wrap out rfl` at the same position. -/
theorem entry_wrap_eq (out : Store ι) (h : size out = n) (p : Fin n) :
    entry (Quot.mk _ (wrap out h)) p = (wrap out rfl).get ⟨p.1, h ▸ p.2⟩ := by
  subst h; rfl

/-- **The law of `gatherKernel`.** On the store `s` of `x` (the link `hx`), entry `p` of a result is the entry
`x[perm p]`. -/
theorem getElem_gatherKernel {x : Quot (IndexArray.Storage.Equiv (n := n))} (s : Store ι) (hs : size s = n)
    (hx : Quot.mk _ (wrap s hs) = x) (perm : LookupMap n n) (hn : n < USize.size)
    {r : IndexArray.Storage n} (hr : gatherKernel s hs perm hn = some r) (p : Fin n) :
    entry (Quot.mk _ r) p = entry x (perm.get p) := by
  unfold gatherKernel at hr
  dsimp only at hr
  split at hr
  · rename_i h
    cases hr
    have hinv := gatherLoop_inv s hs hx perm hn n.toUSize (USize.toNat_toUSize_of_lt n hn) n 0
      (emptyWithCapacity n) (by simp) (by simp) (by simp [size_emptyWithCapacity])
      (fun j hj => by simp [size_emptyWithCapacity] at hj)
    exact (entry_wrap_eq _ h p).trans (hinv.2 p.1 (by omega) p.2)
  · cases hr

/-- The meaning of `gatherIndices`: the entries `x[perm p]`, all below `bound`, in the storage that `bound`
chooses. The cold branch of the size rule and the fallback of the kernel. -/
@[noinline] def gatherIndicesFormula (x : IndexArray n) (bound : Nat) (hb : x.Bounded bound)
    (perm : LookupMap n n) : IndexArray n :=
  IndexArray.ofFn bound (fun p => x[perm.get p]) (fun _ => hb _)

/-- The gather on the store `s` of `x`, as an array; the formula where the kernel gives `none`. -/
@[specialize] def gatherIndicesArray (x : IndexArray n) (bound : Nat) (hb : x.Bounded bound)
    (perm : LookupMap n n) (s : Store ι) (hs : size s = n) (hn : n < USize.size)
    (_hx : Quot.mk _ (wrap s hs) = x) : IndexArray n :=
  match gatherKernel s hs perm hn with
  | some r => Quot.mk _ r
  | none => gatherIndicesFormula x bound hb perm

/-- On the store of `x`, `gatherIndicesArray` is the formula. -/
theorem gatherIndicesArray_eq (x : IndexArray n) (bound : Nat) (hb : x.Bounded bound)
    (perm : LookupMap n n) (s : Store ι) (hs : size s = n) (hn : n < USize.size)
    (hx : Quot.mk _ (wrap s hs) = x) :
    gatherIndicesArray x bound hb perm s hs hn hx = gatherIndicesFormula x bound hb perm := by
  unfold gatherIndicesArray
  split
  · rename_i r hr
    refine IndexArray.ext fun p => ?_
    refine (getElem_gatherKernel s hs hx perm hn hr p).trans ?_
    rw [gatherIndicesFormula, IndexArray.getElem_ofFn]
    rfl
  · rfl

/-- The entries `x[perm p]` of an index array `x`, all below `bound`: the size rule and one match on the storage
of `x`, whose branch runs `gatherIndicesArray`. The function passed to `withStorage` is one call. -/
@[inline] def gatherIndices (x : IndexArray n) (bound : Nat) (hb : x.Bounded bound) (perm : LookupMap n n) :
    IndexArray n :=
  withStorage x (fun _ => gatherIndicesFormula x bound hb perm)
    (fun s hs hn hx => gatherIndicesArray x bound hb perm s hs hn hx)
    (fun s hs hn hx => gatherIndicesArray_eq x bound hb perm s hs hn hx)

/-- `gatherIndices` is its formula. -/
theorem gatherIndices_eq (x : IndexArray n) (bound : Nat) (hb : x.Bounded bound) (perm : LookupMap n n) :
    gatherIndices x bound hb perm = gatherIndicesFormula x bound hb perm :=
  withStorage_eq _ _ _ _

/-- Entry `p` of `gatherIndices` is the entry `x[perm p]`. -/
theorem getElem_gatherIndices (x : IndexArray n) (bound : Nat) (hb : x.Bounded bound)
    (perm : LookupMap n n) (p : Fin n) : (gatherIndices x bound hb perm)[p] = x[perm.get p] := by
  rw [gatherIndices_eq, gatherIndicesFormula, IndexArray.getElem_ofFn]

/-- The entries of `gatherIndices` are below `bound`. -/
theorem bounded_gatherIndices (x : IndexArray n) (bound : Nat) (hb : x.Bounded bound)
    (perm : LookupMap n n) : (gatherIndices x bound hb perm).Bounded bound := fun p => by
  rw [getElem_gatherIndices]
  exact hb _

end CompressedLayout.Internal

end NumLean
