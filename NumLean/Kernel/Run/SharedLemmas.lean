module

public import NumLean.Kernel.Run.Internal.SharedLemmas
public import NumLean.Kernel.Run.TensorLemmas

/-!
# Variables, environments and stores: general lemmas

Facts about the variables, the environments and the stores of a program that proofs by induction over programs
use. They are declared and proved in `Run/Internal/SharedLemmas.lean` under the names users call; a user imports
this file, not the `Internal/` module. A name in the lists exists under the namespace given.

The lemmas about variables, environments and tuples of buffers (`Var.Lemmas.eq_of_idx`, `split_*`, `castTo?_*`,
`Env.Lemmas.get_set_*`, `get_append_*`, `Bufs.Lemmas.get_append_*`) are in `IR/EvalLemmas.lean`.

In the namespace `Bufs.Lemmas`:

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
