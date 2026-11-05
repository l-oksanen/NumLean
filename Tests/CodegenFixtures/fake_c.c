/* Fake C side of the c_baseline.sh test (compiled with leanc through c_baseline.h). Prints fixed
   measurements: against fake_lean.sh the ratios are 2.0 (axpy) and 1.5 (dot). */
#include "c_baseline.h"

int main(void) {
  uint64_t t0 = now_ns();
  double x = fma(2.0, 3.0, 1.0) + sqrt(16.0);
  void *p = malloc(8);
  free(p);
  if (now_ns() < t0 || x != 11.0) {
    dprintf(2, "fake_c: unexpected\n");
    return 1;
  }
  print_line("axpy", 1000, 100.0);
  print_line("dot", 1000, 100.333333);
  return 0;
}
