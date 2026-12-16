/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tools.Tune.Host

/-!
# `numleanTune`: the tuners of NumLean's backends

`lake exe numleanTune --describe` prints the machine descriptor of this machine (the line `machine …` of a tuning
file: the CPU, its vector features, its topology), and as a comment the topology that the pool of threads of this
process sees (its affinity, its quota).

`lake exe numleanTune [--out DIR] [--print] [BACKEND ...]` runs the tuners of the named backends (all when none is
named) and writes their tuning files into the cache of this user (`Tuning.main`, `Kernel/TuningFiles.lean`). After it,
a build with `NUMLEAN_TUNING=native` (or `NUMLEAN_TUNING_<BACKEND>=native`) bakes them in. Run it on an idle
machine, **not pinned**: the host tuner measures the tables of one thread in a child process that it pins to one
core itself (`NUMLEAN_TUNE_CORE`, default `3`) and the schedules of several threads in the process itself and in a child per team.

The tuners: `host` (`Tools/Tune/Host.lean`). A package with a backend of its own (a device) makes a program like
this one with its tuner added to the list.
-/

open NumLean.KernelLang in
public def main (args : List String) : IO UInt32 := do
  -- `--describe`: the machine descriptor of this machine (the line `machine …` of a tuning file), for scripts
  if args == ["--describe"] then
    IO.println (← NumLean.Tools.Tune.Host.machineDescriptor)
    IO.println s!"# this process: {← (NumLean.KernelLang.Host.Par.describe : BaseIO String)}"
    return 0
  -- the child processes of the host tuner (`Tools/Tune/Host.lean`, `tune`, `measureTeam`)
  if let some spec ← IO.getEnv NumLean.Tools.Tune.Host.teamPhaseVar then
    if spec ≠ "" then
      NumLean.Tools.Tune.Host.teamChild spec
      return 0
  if let some f ← IO.getEnv NumLean.Tools.Tune.Host.serialPhaseVar then
    if f ≠ "" then
      NumLean.Tools.Tune.Host.serialChild f
      return 0
  Tuning.main [NumLean.Tools.Tune.Host.tuner] args
