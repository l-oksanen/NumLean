module

public import NumLean.Kernel.Run.Internal.SharedLemmas
public import NumLean.Kernel.Run.TensorLemmas

/-!
# Variables, environments and stores: general lemmas

Facts about the variables, the environments and the stores of a program that proofs by induction over programs
use. They are declared and proved in `Run/Internal/SharedLemmas.lean` under the names users call; a user imports
this file, not the `Internal/` module. A name in the lists exists under the namespace given.

In the namespace `Var.Lemmas`:

* `eq_of_idx`: **the same index is the same variable** (and the same type);
* `split_inl_eq`, `split_inr_eq`, `split_spec`: `Var.split` on `Var.inl` and `Var.inr`;
* `castTo?_self`, `castTo?_ne`: the value of a store read through a variable.

In the namespace `Env.Lemmas`:

* `get_set_self`, `get_set_ne`: reading a local after an assignment (the variable assigned; another one).
  Two environments one after the other (`get_append_inl`, `get_append_inr`, `set_append_inl`,
  `set_append_inr`) are in `IR/SubstLemmas.lean`.

In the namespace `Bufs.Lemmas`:

* `get_append_inl`, `get_append_inr`: a buffer of one of two tuples of buffers, one after the other;
* `dims_set_write`, `dims_applyShared`, `dims_freeze` (with `Prog.Lemmas.dims_sh_step`): a step keeps the
  extents of the shared arrays.

In the namespace `Write.Lemmas`:

* `at?_eq`, `valueAt_cons`, `toOuts_cons_inl`, `toOuts_cons_inr`, `sharedKeysAll_cons_inl`,
  `sharedKeysAll_cons_inr`, `sharedKeys_flatMap`: the stores of a step, one by one;
* `scalarsAt_real`, `scalarsAt_arr`, `scalarsAt_of_idx_ne`: the scalars of a store to an output.

In the namespace `Stores.Lemmas`: `run_cons`, `run_congr`, `independent_of_map_fst`.

In the namespace `Lemmas`: `getFlat_zero`, `getFlat_const` (the components of constant small arrays).

The lemmas about the state of a work-group (`Prog.Lemmas.eval_seq`, `get_sh_step`, …, declared in
`Run/Internal/GroupState.lean`) are listed in `Run/TensorLemmas.lean`, which this file imports.
-/
