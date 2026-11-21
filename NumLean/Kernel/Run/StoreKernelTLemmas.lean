module

public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Run.Internal.StoreKernelT

/-!
# Store kernels of any element type: specification and in-place condition

The theorems about `StoreKernelT` (`Run/StoreKernelT.lean`). Proved in `Run/Internal/StoreKernelT.lean`, under
the names users call, in the namespace `StoreKernelT.Lemmas`:

* `mem_stores`, `mem_dests`: the stores of scalars of a launch, and their destinations: the scalar `c` of the
  value of the slot `s` of the work item `i` at `w * destAt i s + c`;
* `scalar_dest_inj`: the scalar `w d + c` determines the element `d` and the component `c`;
* `independent_of_inj`: **a launch is independent when the element destination determines the work item and the
  slot**;
* `outStores_toKernel`, `independent_toKernel`, `inPlace_toKernel`: the kernel of a store kernel issues its
  stores, is independent when the store kernel is, and may store into an input buffer when the store kernel may
  (`Kernel.InPlaceW`).

Declared here:

* `inPlace_of_own`: **a store kernel that loads the buffer `j` only at the destination of the slot may store
  into it** (`StoreKernelT.InPlace`): the hypothesis is about the three bodies alone, in any context;
* `evalSeq_dest`, `evalSeq_untouched`: the specification at a scalar of a destination, and at a scalar that is no
  destination;
* `StoreKernel.Lemmas.toKernel_toT`, `stores_toT`, `independent_toT`, `evalSeq_toT`: **a store kernel of reals
  is the case `out = real`**, with the same kernel, the same stores, the same independence and the same
  specification.

The theorems about the launches are in `Run/StoreKernelT/RunLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace StoreKernelT.Lemmas

variable {out : Ty} (k : StoreKernelT out) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (n : Grid)
  (m : Nat)

/-- **A store kernel that loads the buffer `j` only at the destination of the slot may store into it**: the
count and the destination do not load the buffer, and the value loads it at the element of the destination
only (the second `int` parameter of the body). -/
theorem inPlace_of_own (j : Nat)
    (hcount : ∀ c : Ctx R (ssig k.sig), k.count.Loads (fun {_} b _ => b.idx ≠ j) c ())
    (hdest : ∀ c : Ctx R (ssig k.sig), k.dest.Loads (fun {_} b _ => b.idx ≠ j) c ())
    (hval : ∀ c : Ctx R (ssig k.sig), k.val.Loads (fun {_} b p => b.idx = j → p = c.params.2.1) c ()) :
    k.InPlace params bufs n m j := by
  intro i _
  refine ⟨Body.Lemmas.loads_mono (fun b _ hne hb => absurd hb hne) k.count () (hcount _), fun s _ => ⟨?_, ?_⟩⟩
  · exact Body.Lemmas.loads_mono (fun b _ hne hb => absurd hb hne) k.dest () (hdest _)
  · exact Body.Lemmas.loads_mono (fun b _ h hb _ _ _ _ => h hb) k.val () (hval _)

/-- **The specification at a scalar of a destination**: under independence, the scalar `c` of the element at the
destination of the slot `s` of the work item `i` is the scalar `c` of the value of the slot. -/
theorem evalSeq_dest (h : k.Independent params bufs n m) (init : Nat → R) {i s c : Nat} (hi : i < n.n)
    (hs : s < k.countAt params bufs n i) (hc : c < out.outWidth)
    (hin : Stores.InB m ((out.outWidth : Int) * k.destAt params bufs n i s + (c : Int))) :
    k.evalSeq params bufs n m init ((out.outWidth : Int) * k.destAt params bufs n i s + (c : Int)).toNat
      = out.scalar (k.valAt params bufs n i s) c :=
  Stores.Lemmas.run_eq_writer h init ((mem_stores k params bufs n _).mpr ⟨i, s, c, hi, hs, hc, rfl⟩) hin

/-- **The specification at a scalar that is no destination**: the initial contents. -/
theorem evalSeq_untouched (init : Nat → R) (p : Nat)
    (hno : ∀ i s c, i < n.n → s < k.countAt params bufs n i → c < out.outWidth →
      (out.outWidth : Int) * k.destAt params bufs n i s + (c : Int) ≠ (p : Int)) :
    k.evalSeq params bufs n m init p = init p := by
  refine Stores.Lemmas.run_of_not_dest m _ init p fun x hx => ?_
  obtain ⟨i, s, c, hi, hs, hc, rfl⟩ := (mem_stores k params bufs n x).mp hx
  exact hno i s c hi hs hc

end StoreKernelT.Lemmas

namespace StoreKernel.Lemmas

variable (k : StoreKernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (n : Grid) (m : Nat)

omit [ROps R] [SmallTensorOps R Rt] in
/-- The substitution of a body is the same for a store kernel of reals and for it as a store kernel of the
element type `real`. -/
theorem bodySubst_toT {Δ : List Ty} (slot dest : Expr (wsig k.ksig [] 0) Δ .int) :
    k.toT.bodySubst slot dest = k.bodySubst slot dest := by
  unfold StoreKernelT.bodySubst StoreKernel.bodySubst
  congr 1
  funext τ o
  nomatch o

omit [ROps R] [SmallTensorOps R Rt] in
/-- The statement of a slot is the same. -/
theorem slotStmt_toT : k.toT.slotStmt = k.slotStmt := by
  unfold StoreKernelT.slotStmt StoreKernel.slotStmt
  rw [bodySubst_toT, bodySubst_toT]
  rfl

omit [ROps R] [SmallTensorOps R Rt] in
/-- The step is the same. -/
theorem stepStmt_toT : k.toT.stepStmt = k.stepStmt := by
  unfold StoreKernelT.stepStmt StoreKernel.stepStmt
  rw [bodySubst_toT, slotStmt_toT]

omit [ROps R] [SmallTensorOps R Rt] in
/-- **The kernel of a store kernel of reals is its kernel as a store kernel of the element type `real`.** -/
theorem toKernel_toT : k.toT.toKernel = k.toKernel :=
  congrArg (fun s => ({ sig := k.ksig, shared := [], ssize := [], laxes := [], body := .step s } : Kernel))
    (stepStmt_toT k)

/-- **The stores of a store kernel of reals are its stores of scalars as a store kernel of the element type
`real`**: one scalar per slot, at the destination. -/
theorem stores_toT : k.toT.stores params bufs n = k.stores params bufs n := by
  unfold StoreKernelT.stores StoreKernel.stores
  refine List.flatMap_congr fun i _ => ?_
  show ((List.range (k.countAt params bufs n i)).flatMap fun s => k.toT.slotStores params bufs n i s) = _
  generalize List.range (k.countAt params bufs n i) = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.map_cons]
    simp only [StoreKernelT.slotStores, Ty.outWidth, Ty.scalar, List.range_one, List.map_cons, List.map_nil,
      Nat.cast_one, Int.one_mul, Nat.cast_zero, Int.add_zero, List.singleton_append]
    rfl

/-- A store kernel of reals is independent exactly when it is as a store kernel of the element type `real`. -/
theorem independent_toT : k.toT.Independent params bufs n m ↔ k.Independent params bufs n m := by
  unfold StoreKernelT.Independent StoreKernel.Independent
  rw [stores_toT]

/-- The specification of a store kernel of reals is its specification as a store kernel of the element type
`real`. -/
theorem evalSeq_toT (init : Nat → R) : k.toT.evalSeq params bufs n m init = k.evalSeq params bufs n m init := by
  unfold StoreKernelT.evalSeq StoreKernel.evalSeq
  rw [stores_toT]

end StoreKernel.Lemmas

end NumLean.KernelLang
