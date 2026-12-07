/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Tuning
meta import NumLean.Kernel.Host.Tuning
public meta import Lean.Elab.Term
public meta import Lean.ToExpr

/-!
# The tuning tables of the host in this build

`Host.Tuning.current` is the tuning table of the host (`Kernel/Host/Tuning.lean`) **as a literal constant**, made
when this module is elaborated: an elaborator reads the built file of the backend `host`
(`<NumLean>/.lake/numlean-tuning/host.txt`, `Tuning.readBuilt`), which NumLean's `lakefile.lean` (the target
`numleanTuningHost`) writes from the setting `NUMLEAN_TUNING_HOST`, else `NUMLEAN_TUNING`, before it builds this
module; the tables are read over the default tables (`Host.Tuning.Tables.parse`) and written into the definition as
a term of constructors and numerals. Nothing reads the environment or a file when a program runs.

* `Host.Tuning.builtText`: the built file, as it was when this module was elaborated (a string literal);
* **`Host.Tuning.current`: the tables of this build**: the default tables when the built file has no section, the
  tables of its one section otherwise (`@device *`: the host bakes the table of the CPU that builds, or the file
  that the setting names). A file that does not parse is an error of the build.

**One value everywhere.** This module is the only one of its library (`NumLeanTuningBuilt` in `lakefile.lean`),
whose trace includes the content of the built file (`extraDepTargets`): a new setting, or a new content of the file
it selects, rebuilds this module, and Lake then rebuilds every module that imports it, in NumLean and downstream.
So every module and every run of a program of one build sees the same tables, and two modules built under two
settings cannot be imported together without rebuilding one of them (the construction of NumLeanNativeFalse,
`Certified/TuningFalse.lean`, does not build: `Tests/Kernel/Host/tuning-build.sh`).

**How to change the table.** Build with the setting: `NUMLEAN_TUNING_HOST=native lake build` (the file of this CPU
that `lake exe numleanTune host` wrote into the cache of the user), `NUMLEAN_TUNING_HOST=/path/tuning-v2.txt lake
build`, or a directory of such files. Every later `lake build` reads the setting again: a build without the
variable goes back to the default tables (and rebuilds).
-/

public section

namespace NumLean.KernelLang.Host.Tuning

open Lean Elab Term

/-- The term of a team: a constructor and numerals. -/
meta instance : ToExpr ParMax where
  toExpr
    | .count n => mkApp (mkConst ``ParMax.count) (toExpr n)
    | .cores => mkConst ``ParMax.cores
    | .l3 => mkConst ``ParMax.l3
    | .all => mkConst ``ParMax.all
    | .perL3 k => mkApp (mkConst ``ParMax.perL3) (toExpr k)
  toTypeExpr := mkConst ``ParMax

/-- The term of an end point of a schedule. -/
meta instance : ToExpr ParPoint where
  toExpr p := mkApp2 (mkConst ``ParPoint.mk) (toExpr p.floor) (toExpr p.max)
  toTypeExpr := mkConst ``ParPoint

/-- The term of a schedule. -/
meta instance : ToExpr Sched where
  toExpr sc := mkApp2 (mkConst ``Sched.mk) (toExpr sc.compute) (toExpr sc.memory)
  toTypeExpr := mkConst ``Sched

/-- The term of a table: its three arrays, as constructors and numerals. -/
meta instance : ToExpr Table where
  toExpr t := mkApp3 (mkConst ``Table.mk) (toExpr t.entries) (toExpr t.floors) (toExpr t.sched)
  toTypeExpr := mkConst ``Table

/-- The term of the tables of the four scalars and the machine they were tuned on. -/
meta instance : ToExpr Tables where
  toExpr t := mkApp5 (mkConst ``Tables.mk) (toExpr t.f32) (toExpr t.f64) (toExpr t.c32) (toExpr t.c64)
    (toExpr t.machine)
  toTypeExpr := mkConst ``Tables

/-- `host_tuning_built_text%`: the built file of the backend `host`, as a string literal. -/
syntax (name := builtTextElab) "host_tuning_built_text%" : term

/-- `host_tuning_built%`: the tables of the built file, as a term of constructors. -/
syntax (name := builtElab) "host_tuning_built%" : term

/-- The elaborator of `host_tuning_built_text%`. -/
@[term_elab builtTextElab] meta def elabBuiltText : TermElab := fun _ _ => do
  return mkStrLit (← KernelLang.Tuning.readBuilt spec.backend)

/-- The elaborator of `host_tuning_built%`: the default tables without a section, the tables of the one section
otherwise; an error when the file does not parse or has several sections. -/
@[term_elab builtElab] meta def elabBuilt : TermElab := fun _ _ => do
  let text ← KernelLang.Tuning.readBuilt spec.backend
  match KernelLang.Tuning.parseBuilt spec text with
  | .error e => throwError "NumLean: the tuning of the host for this build does not parse: {e}"
  | .ok [] => return toExpr Tables.default
  | .ok [(_, t)] => return toExpr t
  | .ok _ => throwError "NumLean: the tuning of the host for this build has several sections (one table is baked)"

/-- **The built file of the backend `host`** when this module was elaborated: comments that name the setting, then
the section of the table (none for the default tables). `Host.Tuning.current` is its tables. -/
@[expose] def builtText : String := host_tuning_built_text%

/-- **The tuning tables of the host in this build**: a literal (see the module documentation). Irreducible, so that
elaboration never unfolds the table; not inlined, so that the compiled code keeps one shared constant. -/
@[expose, irreducible, noinline] def current : Tables := host_tuning_built%

end NumLean.KernelLang.Host.Tuning
