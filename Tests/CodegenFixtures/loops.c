/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
// Hand-written fixture in the shape of the C that Lean generates: not compiled, only read by
// scripts/codegen_check.py (see run.sh). Each loop is a tail-recursive function: the exit branch
// returns, the `else` block is the loop body and ends in `goto _start`.
#include <lean/lean.h>

LEAN_EXPORT lean_object* lp_Fixture_good_loop(size_t x_1, size_t x_2, double x_3, lean_object* x_4){
_start:
{
uint8_t x_5;
x_5 = lean_usize_dec_lt(x_2, x_1);
if (x_5 == 0)
{
lean_object* x_6;
x_6 = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(x_6, 0, x_4);
return x_6;
}
else
{
double x_7;
double x_8;
size_t x_9;
x_7 = lean_float_array_uget(x_4, x_2);
x_8 = fma(x_7, x_3, x_7);
x_4 = lean_float_array_uset(x_4, x_2, x_8);
x_9 = lean_usize_add(x_2, 1);
x_2 = x_9;
goto _start;
}
}
}

LEAN_EXPORT lean_object* lp_Fixture_bad_loop(size_t x_1, size_t x_2, double x_3, lean_object* x_4){
_start:
{
uint8_t x_5;
x_5 = lean_usize_dec_lt(x_2, x_1);
if (x_5 == 0)
{
return x_4;
}
else
{
double x_7;
lean_object* x_8;
size_t x_9;
x_7 = lean_float_array_uget(x_4, x_2);
x_8 = lean_alloc_ctor(0, 0, 8);
lean_ctor_set_float(x_8, 0, x_7);
x_9 = lean_usize_add(x_2, 1);
x_2 = x_9;
goto _start;
}
}
}

LEAN_EXPORT lean_object* lp_Fixture_bad_call(size_t x_1, size_t x_2, lean_object* x_3, lean_object* x_4){
_start:
{
uint8_t x_5;
x_5 = lean_usize_dec_lt(x_2, x_1);
if (x_5 == 0)
{
return x_4;
}
else
{
lean_object* x_7;
size_t x_9;
lean_inc(x_3);
x_7 = lean_apply_1(x_3, x_4);
x_4 = x_7;
x_9 = lean_usize_add(x_2, 1);
x_2 = x_9;
goto _start;
}
}
}

LEAN_EXPORT lean_object* lp_Fixture_cold_alloc(size_t x_1, size_t x_2, lean_object* x_4){
_start:
{
uint8_t x_5;
x_5 = lean_usize_dec_lt(x_2, x_1);
if (x_5 == 0)
{
return x_4;
}
else
{
lean_object* x_7;
size_t x_9;
x_7 = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(x_7, 0, x_4);
x_9 = lean_usize_add(x_2, 1);
x_2 = x_9;
x_4 = x_7;
goto _start;
}
}
}

LEAN_EXPORT lean_object* lp_Fixture_cold_alloc2(size_t x_1, size_t x_2, lean_object* x_4){
_start:
{
uint8_t x_5;
x_5 = lean_usize_dec_lt(x_2, x_1);
if (x_5 == 0)
{
return x_4;
}
else
{
lean_object* x_7;
lean_object* x_8;
size_t x_9;
x_7 = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(x_7, 0, x_4);
x_8 = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(x_8, 0, x_7);
x_9 = lean_usize_add(x_2, 1);
x_2 = x_9;
x_4 = x_8;
goto _start;
}
}
}

LEAN_EXPORT double lp_Fixture_good_loop___boxed(lean_object* x_1){
double x_2;
x_2 = lean_unbox_float(x_1);
return x_2;
}

LEAN_EXPORT lean_object* lp_Fixture_wrapper(lean_object* x_1){
lean_object* x_2;
x_2 = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(x_2, 0, x_1);
return x_2;
}
