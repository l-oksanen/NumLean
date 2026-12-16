/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Par
public import NumLean.Kernel.Host.Tuning.Built

/-!
# How many threads a launch gets

The team word of a launch on the pool of threads (`Host/Par.lean`), from the work of the launch, the tuning table and the threads of
the process: `Host.teamPer`, a team that grows with the work. Any word gives the same result: the groups of a launch are
independent. `Host.teamWorth`: whether a size may be worth a team, whatever the process. There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- **The team word of a launch of work `work` whose team grows with the work** (the kernels of stage 2, memory-
bound): every thread gets at least `per` of the work (`0`: never several threads), so `work / per` threads, at most
the team word `team` (a count, or a symbolic word for `cap` and more threads) and the `cap` threads of the process
(`Host.Par.threads`). The memory-bound kernels gain from more threads only while each has enough data to amortize the
launch (on an AMD Ryzen 9 9950X3D the best team of an update of `double`s had 32 to 64 thousand entries per thread
at every size, `docs/performance/host.md`, stage 2). A function of the shape of the call, the tuning
table and the thread count only; any value gives the same result. -/
@[inline] def teamPer (per team cap work : Nat) : Nat :=
  if per == 0 || cap ≤ 1 then 1
  else
    let k := work / per
    if k < 2 then 1
    else if team < 0x10000 then min k team
    else if k < cap then k
    else team

/-- **Whether a launch of work `work` may be worth several threads** by the point `p` of a schedule: each of two threads has the
work from which it pays. A function of the size and of the tuning table, not of the process. -/
@[inline] def teamWorth (p : Tuning.ParPoint) (work : Nat) : Bool :=
  p.floor != 0 && 2 * p.floor ≤ work && 2 ≤ p.max.word

end NumLean.KernelLang.Host
