module

public import Tools.Tune.Host

/-!
# `numleanTune`: the tuners of NumLean's backends

`lake exe numleanTune [--out DIR] [--print] [BACKEND ...]` runs the tuners of the named backends (all when none is
named) and writes their tuning files into the cache of this user (`Tuning.main`, `Kernel/Tuning.lean`). After it,
`NUMLEAN_TUNING=native` (or `NUMLEAN_TUNING_<BACKEND>=native`) makes a program read them. Run it on an idle
machine, pinned to one core: `taskset -c 3 .lake/build/bin/numleanTune`.

The tuners: `host` (`Tools/Tune/Host.lean`). A package with a backend of its own (a device) makes a program like
this one with its tuner added to the list.
-/

open NumLean.KernelLang in
public def main (args : List String) : IO UInt32 :=
  Tuning.main [NumLean.Tools.Tune.Host.tuner] args
