module

public import NumLean.Kernel.Host.Ops.MapMax
public import NumLean.Kernel.Host.Compiled.KernelsLemmas
public import NumLean.Kernel.Host.Compiled.CodeLemmas
public import NumLean.Kernel.Ops.MapReduceLemmas
public import NumLean.Interface.MapExpr.BasicLemmas

/-!
# The compiled fold of the maximum of `maxEntry` and `minEntry`: the theorems

* `MapExpr.Lemmas.eval_of_isVar0`, `eval_of_isNegVar0`: what the trees that the dispatch recognises compute;
* `Host.Lemmas.mapMaxAuto_eq`: **`mapMaxAuto` is NumLean's `ArrayType.tensorMapMax f`** (the left fold of the law of
  `tensorMapMax`), whatever the floor and the families, when the tree computes `f`;
* the instances `instLawfulTensorKernelOpsF64`, `instLawfulTensorKernelOpsF32`: the laws of `LawfulTensorKernelOps`.
-/

@[expose] public section

namespace NumLean.MapExpr

variable {K : Type} [ROps K] {nparam : Nat}

/-- A tree that `isVar0` recognises is the input. -/
theorem Lemmas.eval_of_isVar0 (k : MapExpr K 1 nparam) (h : k.isVar0 = true) (vars : Fin 1 → K)
    (params : Fin nparam → K) : k.eval vars params = vars 0 := by
  match k, h with
  | .var i, _ => exact congrArg vars (Subsingleton.elim i 0)

/-- A tree that `isNegVar0` recognises is the negated input. -/
theorem Lemmas.eval_of_isNegVar0 (k : MapExpr K 1 nparam) (h : k.isNegVar0 = true) (vars : Fin 1 → K)
    (params : Fin nparam → K) : k.eval vars params = -vars 0 := by
  match k, h with
  | .neg (.var i), _ => exact congrArg (fun v => -vars v) (Subsingleton.elim i 0)

end NumLean.MapExpr

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The compiled fold of a tree with no parameter is the fold of the law**, when it runs. -/
theorem Lemmas.mapMaxCompiled_eq (t : MapExpr R 1 0) (F : Family (MapExpr.maxFam t) R) (f : R → R)
    (ht : IsMap₁ t ![] f) {m n : Nat} (xs : R^[n]) (xmap : Layout h(m + 1) h(n)) (v : R)
    (hv : mapMaxCompiled t F xs xmap = some v) : v = ArrayType.tensorMapMax f xs xmap := by
  unfold mapMaxCompiled at hv
  dsimp only at hv
  split at hv
  · next c _ =>
    let _ : KernelOps R := instKernelOpsDefault
    cases hv
    have e := StoreKernel.Lemmas.runHost_eq (R := R) (t.maxN (Layout.dims1 xmap).length) c _ (AnyBuf.ofTensor xs, ())
      (1 : Nat) (Tensor.replicate 0 : R^[1]) (MapExpr.Lemmas.maxN_independent t _ (Layout.ints1 xmap)
        (((h(m + 1) : Shape _).numel : Nat) : Int) ![] _ 1) (team := 1)
    have e2 := Ops.Lemmas.mapMaxR_eq_foldl t ![] f ht xs xmap
    have e3 := StoreKernel.Lemmas.runNew_eq_run (R := R) (t.maxN (Layout.dims1 xmap).length)
      (t.foldParams _ (Layout.ints1 xmap) (((h(m + 1) : Shape _).numel : Nat) : Int) ![]) (AnyBuf.ofTensor xs, ())
      (1 : Nat) 1 (MapExpr.Lemmas.maxN_independent t _ (Layout.ints1 xmap)
        (((h(m + 1) : Shape _).numel : Nat) : Int) ![] _ 1)
      (K := t.maxFamCached (Layout.dims1 xmap).length) (hK := LazyCached.Lemmas.get_table _ _ _)
    exact (congrArg (fun z : R^[1] => z[(0 : Fin 1)]) (e.trans e3.symm)).trans e2
  · cases hv

/-- The value of an option that is the fold of the law when it is some, or the fold of the law. -/
theorem Lemmas.getD_of_eq {α : Type} (o : Option α) (d : α) (h : ∀ v, o = some v → v = d) : o.getD d = d := by
  cases o with
  | none => rfl
  | some v => exact h v rfl

/-- **`mapMaxAuto` is NumLean's `ArrayType.tensorMapMax f`**, whatever the floor and the families, when the tree
computes `f`. -/
theorem Lemmas.mapMaxAuto_eq (FV : Family (MapExpr.maxFam (.var 0 : MapExpr R 1 0)) R)
    (FN : Family (MapExpr.maxFam (.neg (.var 0) : MapExpr R 1 0)) R) (floor : Nat) (f : R → R) {nparam : Nat}
    (k : MapExpr R 1 nparam) (params : Fin nparam → R) (hk : IsMap₁ k params f) {m n : Nat} (xs : R^[n])
    (xmap : Layout h(m + 1) h(n)) :
    mapMaxAuto FV FN floor f k xs xmap = ArrayType.tensorMapMax f xs xmap := by
  unfold mapMaxAuto
  split
  · rfl
  · split
    · next hv =>
      have hf : f = fun v => v := funext fun v =>
        ((hk fun _ => v).symm.trans (MapExpr.Lemmas.eval_of_isVar0 k hv _ params))
      subst hf
      exact Lemmas.getD_of_eq _ _ fun v h => Lemmas.mapMaxCompiled_eq _ FV _ (fun _ => rfl) xs xmap v h
    · split
      · next hn =>
        have hf : f = fun v => -v := funext fun v =>
          ((hk fun _ => v).symm.trans (MapExpr.Lemmas.eval_of_isNegVar0 k hn _ params))
        subst hf
        exact Lemmas.getD_of_eq _ _ fun v h => Lemmas.mapMaxCompiled_eq _ FN _ (fun _ => rfl) xs xmap v h
      · rfl

attribute [local instance] Internal.tensorKernelOpsF64 Internal.tensorKernelOpsF32

/-- **Lawful at `Float64`**: the maps are those of the `Buffer` instance, the fold of the maximum is the fold of the
law compiled or not (`Host.Lemmas.mapMaxAuto_eq`). -/
instance instLawfulTensorKernelOpsF64 : LawfulTensorKernelOps (Buffer Float64) Float64 where
  toVector_tensorMap := by intros; exact Tensor.Lemmas.toVector_ofVector _
  toVector_tensorZip := by intros; exact Tensor.Lemmas.toVector_ofVector _
  tensorMapMax_eq_foldl f k params hk _ _ xs xmap := Lemmas.mapMaxAuto_eq _ _ _ f k params hk xs xmap
  tensorMapSum_eq_vector_tensorSum := by intros; rfl

/-- **Lawful at `Float32`**. -/
instance instLawfulTensorKernelOpsF32 : LawfulTensorKernelOps (Buffer Float32) Float32 where
  toVector_tensorMap := by intros; exact Tensor.Lemmas.toVector_ofVector _
  toVector_tensorZip := by intros; exact Tensor.Lemmas.toVector_ofVector _
  tensorMapMax_eq_foldl f k params hk _ _ xs xmap := Lemmas.mapMaxAuto_eq _ _ _ f k params hk xs xmap
  tensorMapSum_eq_vector_tensorSum := by intros; rfl

end NumLean.KernelLang.Host
