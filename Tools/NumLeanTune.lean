module

public import Tools.Tune.Host

/-!
# `numleanTune`: the tuners of NumLean's backends

`lake exe numleanTune --describe` prints the machine descriptor of this machine (the line `machine …` of a tuning
file: the CPU, its vector features, its topology), and as a comment the topology that the pool of threads of this
process sees (its affinity, its quota).

`lake exe numleanTune [--out DIR] [--print] [BACKEND ...]` runs the tuners of the named backends (all when none is
named) and writes their tuning files into the cache of this user (`Tuning.main`, `Kernel/Tuning.lean`). After it,
`NUMLEAN_TUNING=native` (or `NUMLEAN_TUNING_<BACKEND>=native`) makes a program read them. Run it on an idle
machine, pinned to one core: `taskset -c 3 .lake/build/bin/numleanTune`.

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
  Tuning.main [NumLean.Tools.Tune.Host.tuner] args
