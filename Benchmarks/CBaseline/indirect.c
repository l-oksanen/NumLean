/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* C baseline of `indirectBenchmark --lines` (Benchmarks/IndirectBenchmark.lean): the kernels that read or write
   through a table of indices, plain loops.

   usage: indirect [--lines] [--quick] [runs]      (the lines are always printed)
        (runs defaults to 10, as on the Lean side)

   Compiled by `scripts/c_baseline.sh --c-src Benchmarks/CBaseline/indirect.c` with `leanc -O3 -DNDEBUG -mfma
   -ffp-contract=off`, which has no libc headers: `c_baseline.h` declares what is used.

   It builds the same tables as the Lean side, from the same xorshift64 streams (the positions, the values and the
   keys), and prints the same kernel names and the same `kernel n ns_per_op` lines on stdout (`n` the number of
   entries; the minimum over `runs` of the time of one pass divided by `n`), and the same `guard <kernel> <bits>`
   lines on stderr, where the bits are those of the checksum of the last pass, a double: equal to the Lean ones,
   kernel by kernel. `--quick` is `n = 2^14` instead of `2^20`.

     gather_u32, gather_u64: out[k] = x[idx[k]] with a table of 32-bit, resp. 64-bit entries; the output of n
       doubles is allocated at every pass. The checksum is out[t % n] + out[n / 2] + out[n - 1] (the token t).
     scatterAdd_u32, scatterAdd_u64: a zeroed output of n doubles, allocated at every pass, then
       out[idx[k]] += v[k] for k = 0, 1, ... in order; the same checksum.
     bucket_u32, bucket_u64: a counting sort of the 32-bit, resp. 64-bit keys below 4096 that produces the
       permutation (sorted position to source position), its inverse and the offsets of the buckets, all of 64-bit
       entries (for both widths of the keys) and allocated at every pass: a count per key, the prefix sum, a pass
       over the keys in order that places each at the cursor of its bucket. The checksum is perm[t % n] + perm[n / 2]
       as a double, the same for both.
     radixSort_u32, radixSort_u64: an LSD radix sort of the keys below 2^32 that produces the permutation (sorted
       position to source position) in entries of the width of the keys, allocated at every pass. The digit plan is
       that of `Tensor.Internal.sortPlan`: one pass of `bits(bound)` bits when `bound <= max (2 n) 2^16`, otherwise
       `P = ceil(L / b0)` passes of `ceil(L / P)` bits, `L` the bit length of `bound - 1`, `b0 = log2 n` clamped to
       `8 <= b0 <= 16`; the last pass takes the digit unmasked. Pass `t` runs the entries in the current order and
       places each at the cursor of its digit. The checksum is the same as for the bucketing.
   Each pass is a separate non-inlined function, so nothing is hoisted out of the timed loop. */
#include "c_baseline.h"

#define NOINLINE __attribute__((noinline))

#define N_BUCKETS 4096UL
#define KEY_BOUND (1ULL << 32)

static unsigned long N;
static uint32_t *POS32, *KEYS32, *BUCKET_KEYS32;
static uint64_t *POS64, *KEYS64, *BUCKET_KEYS;
static double *VALUES, *SOURCE;

static uint64_t next_rand(uint64_t s) {
  s ^= s << 13;
  s ^= s >> 7;
  s ^= s << 17;
  return s;
}

static double unit(uint64_t s) { return (double)(s >> 11) / 9007199254740992.0; }

/* The checksum of three entries of `y` (`m` of them), one chosen by the token (Lean `checksum`). */
static double checksum(const double *y, unsigned long m, uint64_t t) {
  return y[t % m] + y[m / 2] + y[m - 1];
}

/* The bit length of `bound - 1`, 0 for `bound <= 1` (Lean `boundBits`). */
static unsigned boundBits(uint64_t bound) {
  if (bound <= 1) return 0;
  unsigned l = 0;
  for (uint64_t v = bound - 1; v > 0; v >>= 1) l++;
  return l;
}

static unsigned log2_floor(uint64_t n) {
  unsigned l = 0;
  for (; n > 1; n >>= 1) l++;
  return l;
}

/* The digit width and the number of passes (Lean `sortPlan`). */
static void sort_plan(uint64_t n, uint64_t bound, unsigned *bits, unsigned *passes) {
  unsigned l = boundBits(bound);
  uint64_t lim = 2 * n > 65536 ? 2 * n : 65536;
  if (bound <= lim) {
    *bits = l;
    *passes = 1;
  } else {
    unsigned b0 = log2_floor(n);
    if (b0 < 8) b0 = 8;
    if (b0 > 16) b0 = 16;
    unsigned p = (l + b0 - 1) / b0;
    *passes = p;
    *bits = (l + p - 1) / p;
  }
}

#define DEFINE_GATHER(SUF, T)                                                                    \
  NOINLINE static double gather_##SUF(const T *idx, uint64_t t) {                                \
    double *out = malloc(N * sizeof(double));                                                    \
    for (unsigned long k = 0; k < N; k++) out[k] = SOURCE[idx[k]];                               \
    double r = checksum(out, N, t);                                                              \
    free(out);                                                                                   \
    return r;                                                                                    \
  }                                                                                              \
  NOINLINE static double scatter_add_##SUF(const T *idx, uint64_t t) {                           \
    double *out = malloc(N * sizeof(double));                                                    \
    for (unsigned long k = 0; k < N; k++) out[k] = 0.0;                                          \
    for (unsigned long k = 0; k < N; k++) out[idx[k]] += VALUES[k];                              \
    double r = checksum(out, N, t);                                                              \
    free(out);                                                                                   \
    return r;                                                                                    \
  }

/* The stable LSD radix sort of the keys below 2^32 of the type T, the permutation in the same type. */
#define DEFINE_RADIX(SUF, T)                                                                     \
  NOINLINE static double radix_sort_##SUF(const T *keys, uint64_t t) {                           \
    unsigned bits, passes;                                                                       \
    sort_plan(N, KEY_BOUND, &bits, &passes);                                                     \
    T *perm = malloc(N * sizeof(T));                                                             \
    T *next = malloc(N * sizeof(T));                                                             \
    uint64_t top_nb = ((KEY_BOUND - 1) >> (bits * (passes - 1))) + 1;                            \
    uint64_t max_nb = top_nb > (1ULL << bits) ? top_nb : (1ULL << bits);                         \
    uint64_t *cursor = malloc((max_nb + 1) * sizeof(uint64_t));                                  \
    for (unsigned long k = 0; k < N; k++) perm[k] = (T)k;                                        \
    for (unsigned pass = 0; pass < passes; pass++) {                                             \
      unsigned shift = bits * pass;                                                              \
      int top = pass + 1 == passes;                                                              \
      uint64_t mask = (1ULL << bits) - 1;                                                        \
      uint64_t nb = top ? ((KEY_BOUND - 1) >> shift) + 1 : (1ULL << bits);                       \
      for (uint64_t b = 0; b <= nb; b++) cursor[b] = 0;                                          \
      for (unsigned long i = 0; i < N; i++) {                                                    \
        uint64_t d = (uint64_t)keys[perm[i]] >> shift;                                           \
        cursor[(top ? d : d & mask) + 1]++;                                                      \
      }                                                                                          \
      for (uint64_t b = 0; b < nb; b++) cursor[b + 1] += cursor[b];                              \
      for (unsigned long i = 0; i < N; i++) {                                                    \
        uint64_t d = (uint64_t)keys[perm[i]] >> shift;                                           \
        next[cursor[top ? d : d & mask]++] = perm[i];                                            \
      }                                                                                          \
      T *tmp = perm; perm = next; next = tmp;                                                    \
    }                                                                                            \
    double r = (double)((uint64_t)perm[t % N] + (uint64_t)perm[N / 2]);                          \
    free(perm); free(next); free(cursor);                                                        \
    return r;                                                                                    \
  }

DEFINE_GATHER(u32, uint32_t)
DEFINE_GATHER(u64, uint64_t)
DEFINE_RADIX(u32, uint32_t)
DEFINE_RADIX(u64, uint64_t)

/* The counting sort of the keys below 4096: the permutation, its inverse and the offsets of the buckets. */
#define DEFINE_BUCKET(NAME, KEY)                                                                 \
  NOINLINE static double NAME(const KEY *keys, uint64_t t) {                                    \
    uint64_t *perm = malloc(N * sizeof(uint64_t));                                               \
    uint64_t *inverse = malloc(N * sizeof(uint64_t));                                            \
    uint64_t *offsets = malloc((N_BUCKETS + 1) * sizeof(uint64_t));                              \
    uint64_t *cursor = malloc(N_BUCKETS * sizeof(uint64_t));                                     \
    for (unsigned long b = 0; b <= N_BUCKETS; b++) offsets[b] = 0;                               \
    for (unsigned long k = 0; k < N; k++) offsets[keys[k] + 1]++;                                \
    for (unsigned long b = 0; b < N_BUCKETS; b++) offsets[b + 1] += offsets[b];                  \
    for (unsigned long b = 0; b < N_BUCKETS; b++) cursor[b] = offsets[b];                        \
    for (unsigned long k = 0; k < N; k++) {                                                      \
      uint64_t pos = cursor[keys[k]]++;                                                          \
      perm[pos] = k;                                                                             \
      inverse[k] = pos;                                                                          \
    }                                                                                            \
    double r = (double)(perm[t % N] + perm[N / 2]);                                             \
    free(perm); free(inverse); free(offsets); free(cursor);                                      \
    return r;                                                                                    \
  }

DEFINE_BUCKET(bucket_u32, uint32_t)
DEFINE_BUCKET(bucket_u64, uint64_t)

static int is_arg(const char *s, const char *want) {
  while (*s && *s == *want) { s++; want++; }
  return *s == 0 && *want == 0;
}

/* One kernel: one untimed pass (token 0), then `runs` timed passes with the tokens 1 .. runs. */
#define MEASURE(NAME, CALL)                                                                      \
  do {                                                                                           \
    double guard = ({ uint64_t t = 0; CALL; });                                                  \
    uint64_t best = 0;                                                                           \
    for (unsigned long run = 0; run < runs; run++) {                                             \
      uint64_t t = run + 1;                                                                      \
      uint64_t t0 = now_ns();                                                                    \
      guard = CALL;                                                                              \
      uint64_t dt = now_ns() - t0;                                                               \
      if (run == 0 || dt < best) best = dt;                                                      \
    }                                                                                            \
    uint64_t bits;                                                                               \
    memcpy(&bits, &guard, sizeof bits);                                                          \
    dprintf(2, "guard %s %llu\n", NAME, (unsigned long long)bits);                               \
    print_line(NAME, N, (double)best / (double)N);                                               \
  } while (0)

int main(int argc, char **argv) {
  int quick = 0;
  unsigned long runs = 10;
  for (int k = 1; k < argc; k++) {
    if (is_arg(argv[k], "--lines")) continue;
    if (is_arg(argv[k], "--quick")) { quick = 1; continue; }
    runs = strtoul(argv[k], 0, 10);
  }
  N = quick ? (1UL << 14) : (1UL << 20);
  POS32 = malloc(N * sizeof(uint32_t));
  POS64 = malloc(N * sizeof(uint64_t));
  KEYS32 = malloc(N * sizeof(uint32_t));
  KEYS64 = malloc(N * sizeof(uint64_t));
  BUCKET_KEYS = malloc(N * sizeof(uint64_t));
  BUCKET_KEYS32 = malloc(N * sizeof(uint32_t));
  VALUES = malloc(N * sizeof(double));
  SOURCE = malloc(N * sizeof(double));
  if (!(POS32 && POS64 && KEYS32 && KEYS64 && BUCKET_KEYS && BUCKET_KEYS32 && VALUES && SOURCE)) {
    dprintf(2, "indirect: out of memory\n");
    return 2;
  }
  uint64_t sp = 88172645463325252ULL, sv = 0x9E3779B97F4A7C15ULL, sk = 0xD1B54A32D192ED03ULL;
  double *raw = malloc(N * sizeof(double));
  for (unsigned long k = 0; k < N; k++) {
    sp = next_rand(sp);
    sv = next_rand(sv);
    sk = next_rand(sk);
    uint64_t pos = (sp >> 32) % N, key = sk >> 32;
    POS32[k] = (uint32_t)pos;
    POS64[k] = pos;
    raw[k] = 2.0 * unit(sv) - 1.0;
    KEYS32[k] = (uint32_t)key;
    KEYS64[k] = key;
    BUCKET_KEYS[k] = key % N_BUCKETS;
    BUCKET_KEYS32[k] = (uint32_t)(key % N_BUCKETS);
  }
  /* The source of the gather is the stream of values, the values of the scatter-add are the same stream
     rotated by N / 2 (the Lean side's `xs` and `vs`). */
  for (unsigned long k = 0; k < N; k++) {
    SOURCE[k] = raw[k];
    VALUES[k] = raw[(k + N / 2) % N];
  }
  free(raw);

  MEASURE("gather_u32", gather_u32(POS32, t));
  MEASURE("gather_u64", gather_u64(POS64, t));
  MEASURE("scatterAdd_u32", scatter_add_u32(POS32, t));
  MEASURE("scatterAdd_u64", scatter_add_u64(POS64, t));
  MEASURE("bucket_u32", bucket_u32(BUCKET_KEYS32, t));
  MEASURE("bucket_u64", bucket_u64(BUCKET_KEYS, t));
  MEASURE("radixSort_u32", radix_sort_u32(KEYS32, t));
  MEASURE("radixSort_u64", radix_sort_u64(KEYS64, t));
  free(POS32); free(POS64); free(KEYS32); free(KEYS64); free(BUCKET_KEYS); free(BUCKET_KEYS32); free(VALUES); free(SOURCE);
  return 0;
}
