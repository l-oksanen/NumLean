/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr
public import Tests.Kernel.Codegen.Kernels
public meta import Tests.Kernel.Codegen.Kernels
public import Tests.Kernel.Lib.Examples.Blas
public meta import Tests.Kernel.Lib.Examples.Blas

/-!
# `@[kernel_extern]`: its errors, and the text it compiles

* The errors of the attribute, each where it is given: a constant that is no kernel, a kernel whose integers
  have no bound, a function without `members`, `members` on a kernel, a family that is not indexed by a natural
  number.
* The text of the inline `extern` of one kernel (`Host.externText`) and the arguments of its declaration
  (`Host.args`), pinned: the binding of the arguments of the launch around the block of `Kernel.toHostC`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.Errors

open NumLean.KernelLang NumLean.Tests.KernelLang.Codegen
open NumLean.Tests.KernelLang.Examples

/-- No kernel. -/
def three : Nat := 3

/--
error: kernel_extern: expected a `Kernel`, a `StoreKernel` or an `ElemKernel`, got a value of type
  ℕ
-/
#guard_msgs in
attribute [kernel_extern] three

/--
error: kernel_extern: the integers of `NumLean.Tests.KernelLang.Codegen.ivecOps` have no bound (`Kernel.bound` is `none`: see `Machine/Bound.lean` for what the analysis does not bound), so no launch of it could run the C.
-/
#guard_msgs in
attribute [kernel_extern] ivecOps

/-- A family. -/
def fam (r : Nat) : StoreKernel := updN .axpy r

/--
error: kernel_extern: `NumLean.Tests.KernelLang.Host.Errors.fam` is a function. For a family of kernels indexed by a natural number, give the largest member to compile: `@[kernel_extern (members := n)]`.
-/
#guard_msgs in
attribute [kernel_extern] fam

/--
error: kernel_extern: `members` is for a family of kernels, a function of a natural number, and `NumLean.Tests.KernelLang.Examples.axpyK` has the type
  ElemKernel Ty.real
-/
#guard_msgs in
attribute [kernel_extern (members := 2)] axpyK

/-- A family indexed by something else. -/
def famB (b : Bool) : StoreKernel := if b then updN .axpy 1 else updN .axpy 2

/--
error: kernel_extern: a family of kernels is a function of one natural number, and `NumLean.Tests.KernelLang.Host.Errors.famB` has the type
  Bool → StoreKernel
-/
#guard_msgs in
attribute [kernel_extern (members := 2)] famB

/-! ### The text -/

#guard Host.args axpyK.toKernel = [.bufReal 0, .bufReal 1, .size 0, .size 1, .groups, .real 0 0]

/--
info: ({
lean_dec(#6); lean_object* hk_o = lean_sarray_ensure_exclusive(#1); size_t hk_n = #2; size_t hk_which = #3; size_t hk_alias = #4; int hk_flag = #5;
const double* b0 = (const double*)lean_sarray_cptr(#7); if (hk_alias == 0) b0 = (const double*)lean_sarray_cptr(hk_o);
const double* b1 = (const double*)lean_sarray_cptr(#8); if (hk_alias == 1) b1 = (const double*)lean_sarray_cptr(hk_o);
double* w0 = (hk_which == 0) ? (double*)lean_sarray_cptr(hk_o) : (double*)0;
__INT32_TYPE__ n0 = (__INT32_TYPE__)#9;
__INT32_TYPE__ n1 = (__INT32_TYPE__)#10;
__INT32_TYPE__ wn0 = (hk_which == 0) ? (__INT32_TYPE__)hk_n : (__INT32_TYPE__)0;
__INT32_TYPE__ ng = (__INT32_TYPE__)#11;
double q0 = (double)#12;
int all_in = hk_flag;
-/
#guard_msgs in
#eval IO.println ("\n".intercalate (((Host.externText axpyK.toKernel .f64 .i32).splitOn "\n").take 11))

end NumLean.Tests.KernelLang.Host.Errors
