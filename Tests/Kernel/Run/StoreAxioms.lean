/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# The theorems of store kernels depend only on the standard axioms (pinned)

The certified index structures `InjIdx` and `RowPtr` are not in the library yet, so the theorems about them
(`StoreKernel.Lemmas.scatter_independent`, `rows_independent`, `InjIdx.ofTensor?`, `RowPtr.ofTensor?`) are not
pinned here.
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
