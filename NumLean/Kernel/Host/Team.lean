/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Extern.Par
public import NumLean.Kernel.Host.Tuning.Built

/-!
# How many threads a launch gets

The team word of a launch on the pool of threads (`Host/Extern/Par.lean`), from the work of the launch and the tuning table:
`Host.teamOf` (a fixed team from a floor on), `Host.teamPer` and `Host.TeamSched` (a team that grows with the work), and
`Host.elemTeam64`, `Host.elemTeam32` (the element-wise launches). Any word gives the same result: the groups of a launch
are independent. There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- **The team word of a launch of work `work`**: `team` from the floor `floor` on (`0`: never), else `1` (the
calling thread). A function of the shape of the call and of the tuning table only. -/
@[inline] def teamOf (floor team work : Nat) : Nat := if floor != 0 && floor ≤ work then team else 1

/-- **The team word of a launch of work `work` whose team grows with the work** (the kernels of stage 2, memory-
bound): every thread gets at least `per` of the work (`0`: never several threads), so `work / per` threads, at most
the team word `team` (a count, or a symbolic word for `cap` and more threads) and the `cap` threads of the process
(`Host.Par.cap`). The memory-bound kernels gain from more threads only while each has enough data to amortize the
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

/-- **The schedule of the launches of a table whose team grows with the work** (`Host.teamPer`): any values give
the same result, they decide the speed only. The tables take them from the tuning table of the build
(`Host.Tuning.Sched`) and from the process (`Host.Par.cap`). -/
structure TeamSched where
  /-- The work per thread from which a launch uses several threads (`0`: never). -/
  per : Nat := 0
  /-- The largest team word of a launch (`Host.Tuning.ParMax.word`). -/
  max : Nat := 1
  /-- The most threads of a launch in this process (`Host.Par.cap`). -/
  cap : Nat := 1

/-- **The team word of a launch of work `work`** by the schedule `s` (`Host.teamPer`). -/
@[inline] def TeamSched.team (s : TeamSched) (work : Nat) : Nat := teamPer s.per s.max s.cap work

/-- **The team word of an element-wise launch of `work` entries at `Float64`**: `Host.teamPer` with the
memory-bound end point of the schedule `axpy fast` of the build and the threads of this process. -/
@[inline] def elemTeam64 (work : Nat) : Nat :=
  teamPer (Tuning.current.f64.schedOf .axpy .fast).memory.floor
    (Tuning.current.f64.schedOf .axpy .fast).memory.max.word (Par.cap ()).toNat work

/-- **The team word of an element-wise launch of `work` entries at `Float32`** (see `elemTeam64`). -/
@[inline] def elemTeam32 (work : Nat) : Nat :=
  teamPer (Tuning.current.f32.schedOf .axpy .fast).memory.floor
    (Tuning.current.f32.schedOf .axpy .fast).memory.max.word (Par.cap ()).toNat work

end NumLean.KernelLang.Host
