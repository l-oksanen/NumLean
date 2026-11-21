module

public import NumLean

/-!
# The theorems of store kernels depend only on the standard axioms (pinned)

Not ported from the source test: the pins of `StoreKernel.Lemmas.scatter_independent`, `rows_independent`,
`InjIdx.ofTensor?` and `RowPtr.ofTensor?` (the certified index structures are not in the library yet).
-/

@[expose] public section

/--
info: 'NumLean.KernelLang.Stores.Lemmas.run_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NumLean.KernelLang.Stores.Lemmas.run_perm

/--
info: 'NumLean.KernelLang.Stores.Lemmas.run_eq_writer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NumLean.KernelLang.Stores.Lemmas.run_eq_writer

/--
info: 'NumLean.KernelLang.StoreKernel.Lemmas.getElem_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NumLean.KernelLang.StoreKernel.Lemmas.getElem_run

/--
info: 'NumLean.KernelLang.StoreKernel.Lemmas.getElem_runInPlace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NumLean.KernelLang.StoreKernel.Lemmas.getElem_runInPlace
