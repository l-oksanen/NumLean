module

public import NumLean.Kernel.Host.GemmFastLemmas

/-!
# The axioms of the theorems of the matrix product by tiles

The theorems about the tiles (`NumLean/Kernel/Lib/GemmTileLemmas.lean`) and about the product on the host
(`NumLean/Kernel/Host/GemmFastLemmas.lean`) depend on Lean's three axioms only: no `sorry`, no axiom of the
library, no `native_decide`.
-/

/--
info: 'NumLean.KernelLang.Gemm.Lemmas.getElem_tiledC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Gemm.Lemmas.getElem_tiledC

/--
info: 'NumLean.KernelLang.Gemm.Lemmas.tileC_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Gemm.Lemmas.tileC_independent

/--
info: 'NumLean.KernelLang.Gemm.Lemmas.getElem_tiled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Gemm.Lemmas.getElem_tiled

/--
info: 'NumLean.KernelLang.Gemm.Lemmas.getElem_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Gemm.Lemmas.getElem_entries

/--
info: 'NumLean.KernelLang.Host.Lemmas.gemmNewTile_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Lemmas.gemmNewTile_eq

/--
info: 'NumLean.KernelLang.Host.Lemmas.gemmTileR_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Lemmas.gemmTileR_eq
