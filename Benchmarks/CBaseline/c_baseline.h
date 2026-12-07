/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* Helpers for the C side of scripts/c_baseline.sh.

   `leanc` (Lean's own clang, the compiler and flags Lean uses for the C it generates) has no libc
   headers, so the few libc/libm functions a kernel baseline needs are declared here by hand. The
   toolchain's own `stdint.h` and `stddef.h` are available and used. Linux (x86-64 or aarch64, glibc)
   only: `struct timespec` and `CLOCK_MONOTONIC` are the Linux ones.

   A baseline program prints, on stdout, one line `kernel n ns_per_op` per measurement, and nothing
   else on stdout: use `print_line`; diagnostics go to stderr (`dprintf(2, ...)`). Link with `-lm`
   (the harness does).

       #include "c_baseline.h"
       int main(int argc, char **argv) {
         unsigned long n = argc > 1 ? strtoul(argv[1], 0, 10) : 1000000;
         uint64_t t0 = now_ns();
         ... run the kernel n times ...
         print_line("axpy", n, (double)(now_ns() - t0) / (double)n);
         return 0;
       }
*/
#ifndef C_BASELINE_H
#define C_BASELINE_H

#include <stddef.h>
#include <stdint.h>

#ifndef __linux__
#error "c_baseline.h declares the Linux ABI of clock_gettime"
#endif

int printf(const char *, ...);
int dprintf(int, const char *, ...);
void *malloc(size_t);
void free(void *);
void *memcpy(void *, const void *, size_t);
unsigned long strtoul(const char *, char **, int);

struct timespec {
  long tv_sec;
  long tv_nsec;
};
#define CLOCK_MONOTONIC 1
int clock_gettime(int, struct timespec *);

double fma(double, double, double);
float fmaf(float, float, float);
double sqrt(double);

/* Monotonic time in nanoseconds. */
static inline uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

/* One measurement line: `kernel` in [A-Za-z0-9_.-]+, `n` a positive integer, `ns_per_op` a decimal
   number. */
static inline void print_line(const char *kernel, uint64_t n, double ns_per_op) {
  printf("%s %llu %.6f\n", kernel, (unsigned long long)n, ns_per_op);
}

#endif
