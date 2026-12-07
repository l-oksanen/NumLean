/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
// Hand-written fixture for the machine-code checks of scripts/codegen_check.py, compiled by run.sh
// with `leanc -c` (which has no libc headers, hence the prototype of `fma`).
//   -mfma -ffp-contract=off   `uses_fma` is one vfmadd, `plain_mul_add` is a mul and an add: passes
//   -mfma -ffp-contract=fast  `plain_mul_add` is fused: check (c) fails
//   (no -mfma)                `uses_fma` calls libm `fma`: check (a) fails
#define LEAN_EXPORT __attribute__((visibility("default")))

double fma(double, double, double);

LEAN_EXPORT double plain_mul_add(double a, double b, double c){
return a * b + c;
}

LEAN_EXPORT double uses_fma(double a, double b, double c){
return fma(a, b, c);
}
