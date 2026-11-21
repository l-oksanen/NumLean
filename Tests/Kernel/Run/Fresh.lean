module

public import NumLean
public meta import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public import Tests.Kernel.Run.MultiOut
public meta import Tests.Kernel.Run.MultiOut

/-!
# A launch into a fresh output

`Kernel.runNew`, `Kernel.runAllNew`, `StoreKernel.runNew` and the compiled `ElemKernel.runFlat`: a launch that has
no initial contents (logically it starts from zeros).

* `evens`: a store kernel that stores to the even positions only; `getElem_evensNew`: the launch into a fresh
  output is its specification from zeros (`StoreKernel.Lemmas.getElem_runNew`), so the odd positions are zero;
* `oldOps`: an instance of `KernelOps` written with the fields the class had before `runNew` (the instances of
  the backends): it compiles, and its `runNew` is the default, `run` from one fill;
* `countOps`, `fills`: an instance that marks the output of `run` and of `runNew` differently is not lawful, so
  the calls are counted on the IR instead: the compiled `ElemKernel.run`, `ElemKernel.runArr`, `sumT`, `dotT` and
  `Layout.gather` launch through `runNew` and build no tensor of zeros;
* `Kernel.runAllNew` on the kernel with two outputs of `Tests/Kernel/Run/MultiOut.lean`;
* `run`: on host tensors, against plain loops and against the launch from an explicit tensor of zeros.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Fresh

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang NumLean.CodegenCheck

/-- `out[2 i] := a * x[i]`: the odd positions are not stored to. -/
def evens : StoreKernel where
  sig := { params := [.real], bufs := [.real] }
  count := .ret (.litInt 1)
  dest := .ret (.ibin .mul (.litInt 2) .gid)
  val := .ret (.rbin .mul (.param (.there (.there .here))) (.load .here .gid))

/-- `a * x[i] + i`, per element. -/
def scaleE : ElemKernel .real := kernel% (a : real) [x] => return a * x[gid]

/-- The vector `w` scaled by `x[i]`, per element: an output of small arrays. -/
def pairE : ElemKernel (.vec 2) := kernel% (w : real[2]) [x] : real[2] => return w * x[gid]

section Theorems

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- A launch of `evens` is independent: different work items store at different positions. -/
theorem evens_independent (a : R) (x : BufView R .real) (n m : Nat) :
    evens.Independent (R := R) (a, ()) (x, ()) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ he => ?_
  have hc : ∀ j, evens.countAt (R := R) (a, ()) (x, ()) (n : Grid) j = 1 := fun _ => rfl
  have hd : ∀ j t, evens.destAt (R := R) (a, ()) (x, ()) (n : Grid) j t = 2 * (j : Int) := fun _ _ => rfl
  rw [hc] at hs hs'
  rw [hd, hd] at he
  exact ⟨by omega, by omega⟩

/-- `a x` at the even positions of a fresh tensor of `m` elements: one launch, no initial contents. -/
def evensNew [KernelOps R] {n : Nat} (a : R) (x : R^[n]) (m : Nat) : R^[m] :=
  evens.runNew (a, ()) (AnyBuf.ofTensor x, ()) n m (evens_independent _ _ n m)

/-- **The launch into a fresh output is the specification from zeros**, in every model and on every backend. -/
theorem getElem_evensNew [KernelOps R] {n : Nat} (a : R) (x : R^[n]) (m : Nat) (i : Fin m) :
    (evensNew a x m)[i]
      = evens.evalSeq (a, ()) ((AnyBuf.ofTensor x).view, ()) n m (fun _ => 0) i.val :=
  StoreKernel.Lemmas.getElem_runNew evens _ _ _ m _ i

/-- **The launch into a fresh output is the launch from the tensor of zeros.** -/
theorem evensNew_eq [KernelOps R] {n : Nat} (a : R) (x : R^[n]) (m : Nat) :
    evensNew a x m
      = evens.run (a, ()) (AnyBuf.ofTensor x, ()) n (Tensor.replicate 0) (evens_independent _ _ n m) :=
  StoreKernel.Lemmas.runNew_eq_run evens _ _ _ m _

/-- **The sum does not depend on the tensors of zeros it is given**: the compiled `sumT` takes none. -/
theorem sumT_fresh [KernelOps R] (G : Nat) {n : Nat} (x : R^[n]) (zero : R^[G]) (zero1 : R^[1]) :
    sumT G x zero zero1 = sumTNew G x :=
  Lemmas.sumT_eq_new G x zero zero1

end Theorems

/--
info: 'NumLean.Tests.KernelLang.Fresh.getElem_evensNew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms getElem_evensNew

/--
info: 'NumLean.KernelLang.ElemKernel.Lemmas.runFlat_eq_runFlatNew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ElemKernel.Lemmas.runFlat_eq_runFlatNew

/-! ### An instance with the fields of before -/

/-- **An instance written before `runNew` existed** (the eight fields that the instances of the backends give):
it compiles as it is, and its `runNew` and `runAllNew` are the defaults, with their laws. -/
@[instance_reducible] def oldOps : KernelOps Float64 where
  run k params ins gdims _ init _ := k.evalTensor params ins gdims init
  run_eq _ _ _ _ _ _ _ := rfl
  runInPlace k params ins gdims j _ _ := k.evalTensor params ins gdims (ins.get j).tensor
  runInPlace_eq _ _ _ _ _ _ _ := rfl
  runAll k params ins gdims _ inits _ := k.evalAll params ins gdims inits
  runAll_eq _ _ _ _ _ _ _ := rfl
  runAllInPlace k params ins gdims ds inits _ _ := k.evalAll params ins gdims (OutDecl.outs ins ds inits)
  runAllInPlace_eq _ _ _ _ _ _ _ _ := rfl

/-- The default `runNew` of an instance is its `run` from one fill. -/
example (k : Kernel) (params : Env Float64 k.sig.params) (ins : Ins Float64 k.sig.bufs) (gdims : List Nat) (m : Nat)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    (oldOps.runNew k params ins gdims m h).1 = oldOps.run k params ins gdims (Tensor.replicate 0) h := rfl

/-! ### The compiled launches take no tensor of zeros -/

section Generic

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- A per-element launch, as a user writes it, for any backend. -/
@[noinline] def scaleRun (a : R) {n : Nat} (x : R^[n]) : R^[n] :=
  scaleE.run (a, ()) (AnyBuf.ofTensor x, ()) (Fin n)

/-- A sum with tensors of zeros built for the call, for any backend. -/
@[noinline] def sumRun {n : Nat} (x : R^[n]) : R^[1] :=
  sumT 3 x (Tensor.ofFn fun _ => 0) (Tensor.ofFn fun _ => 0)

/-- A dot product with tensors of zeros built for the call, for any backend. -/
@[noinline] def dotRun {n : Nat} (x y : R^[n]) : R^[1] :=
  dotT 3 x y (Tensor.ofFn fun _ => 0) (Tensor.ofFn fun _ => 0)

end Generic

run_meta do
  -- the compiled launches of per-element kernels are the launch into a fresh output
  assertIRHas (``ElemKernel.run ++ `_redArg) ["runFlatNew"]
  assertIRHas (``ElemKernel.runArr ++ `_redArg) ["runFlatNew"]
  assertIRHas (``ElemKernel.runFlatNew ++ `_redArg) ["runNew"]
  assertIRLacks (``ElemKernel.runFlatNew ++ `_redArg) ["ofFn", "replicate"]
  assertIRLacks ``scaleRun ["ofFn", "replicate"] (family := true)
  -- the reductions: no tensor of zeros is built, and the launches are `runNew`
  assertIRHas ``sumRun ["sumTNew"] (family := true)
  assertIRLacks ``sumRun ["ofFn", "replicate", "sumPartials "] (family := true)
  assertIRHas ``dotRun ["dotTNew"] (family := true)
  assertIRLacks ``dotRun ["ofFn", "replicate"] (family := true)
  assertIRHas (``sumPartialsNew ++ `_redArg) ["runNew"]
  assertIRLacks (``sumPartialsNew ++ `_redArg) ["ofFn", "replicate"]
  assertIRHas (``dotPartialsNew ++ `_redArg) ["runNew"]

/-! ### On host tensors -/

def run : IO Unit := do
  let n := 23
  let x : Float64^[n] := Tensor.ofFn fun i => Util.g64 1 i.val
  let xa := x.data.toArray
  let a : Float64 := 1.75
  -- a store kernel into a fresh output: the odd positions are zero
  let m := 2 * n + 3
  let y := evensNew a x m
  let y0 := evens.run (a, ()) (AnyBuf.ofTensor x, ()) n (Tensor.replicate 0 : Float64^[m])
    (evens_independent _ _ n m)
  for i in List.finRange m do
    let ref : Float64 := if i.val % 2 == 0 ∧ i.val / 2 < n then a * xa[i.val / 2]! else 0
    check (y[i].toBits == ref.toBits) s!"Fresh: evensNew at {i}: {y[i]} and {ref}"
    check (y[i].toBits == y0[i].toBits) s!"Fresh: evensNew and run from zeros at {i}"
  -- per-element kernels (compiled through `runFlatNew`)
  let z : Float64^[n] := scaleRun a x
  for i in List.finRange n do
    check (z[i].toBits == (a * xa[i.val]!).toBits) s!"Fresh: scaleRun at {i}"
  let w2 : SmallTensor Float64 h(2) := SmallTensor.ofFn1 fun c => 0.5 + Float.ofNat c.val
  let p : Tensor (SmallTensor Float64 h(2)) (Fin n) := pairE.runArr (w2, ()) (AnyBuf.ofTensor x, ()) (Fin n)
  let pa := p.data.toArray
  for i in [0 : n] do
    for c in [0 : 2] do
      let ref := (0.5 + Float.ofNat c) * xa[i]!
      check (pa[2 * i + c]!.toBits == ref.toBits) s!"Fresh: pairE at {i}, {c}"
  -- every output, into fresh outputs: the second output is longer than what the launch stores to
  let groups := 5
  let n4 := 4 * groups
  let m' := n4 + 5
  let xh : Float32^[n4] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 13 + 5) % 23) * 0.257 - 2
  let xha := xh.data.toArray
  let (u, v, ()) := MultiOut.pair.runAllNew () (AnyBuf.ofTensor xh, ()) [groups] [n4, m']
    (MultiOut.pair_independentAll _ groups n4 m')
  for i in List.finRange n4 do
    check (u[i].toBits == (xha[i.val]! * 2.0).toBits) s!"Fresh: pair, first output at {i}"
  for i in List.finRange m' do
    let ref : Float32 := if i.val < n4 then xha[i.val]! + 1.0 else 0
    check (v[i].toBits == ref.toBits) s!"Fresh: pair, second output at {i}"
  -- the reductions against the launches from explicit zeros (the interpreter)
  let s : Float64^[1] := sumRun x
  let s' := sumTNew 3 x
  check (s[(0 : Fin 1)].toBits == s'[(0 : Fin 1)].toBits) "Fresh: sumT"
  let d : Float64^[1] := dotRun x x
  let d' := dotTNew 3 x x
  check (d[(0 : Fin 1)].toBits == d'[(0 : Fin 1)].toBits) "Fresh: dotT"
  -- an instance of before: its launch into a fresh output is its launch from zeros
  let w := @Kernel.runNew _ _ _ _ _ _ _ oldOps evens.toKernel (a, ()) (AnyBuf.ofTensor x, ()) [n] m
    (StoreKernel.Lemmas.independent_toKernel evens _ _ n m (evens_independent _ _ n m))
  for i in List.finRange m do
    check (w[i].toBits == y[i].toBits) s!"Fresh: oldOps.runNew at {i}"

#eval run

end NumLean.Tests.KernelLang.Fresh
