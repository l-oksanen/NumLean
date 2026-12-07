#!/bin/sh
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# The second build of a kernel for wider vectors (`@[kernel_extern (wide := "avx512f")]`): a check of the machine
# code of the compiled kernels of the tests and of the library.
#
# The second build is a function with the same C text, compiled between two expressions that switch a target
# attribute of the C compiler on and off (`Host.pushTarget`, `Host.popTarget`). That rests on the order in which
# Lean emits the functions of a module. This script reads the object files:
#   * a function of a second build (`<kernel>.c<p>i<w>w`, or its loop body `<kernel>.c<p>i<w>w_body` when the kernel
#     runs on the pool, `@[kernel_extern (parallel := true)]`) of a contiguous loop uses 512-bit registers (`zmm`);
#   * no other function does, except the two that sit inside the switched region and are never called
#     (`...w.push`, `...w.pop` and their boxed forms): the target was switched off again, so the rest of the
#     module runs on every CPU the package is compiled for.
# It needs `objdump`, so it is not part of `lake build Tests`.
#
# Usage: Tests/Kernel/Host/wide-check.sh
set -e
cd "$(dirname "$0")/../../.."
lake build +Tests.Kernel.Host.Kernels:c.o.export +NumLean.Kernel.Host.Lib.Update:c.o.export \
  +NumLean.Kernel.Host.Lib.Gemm:c.o.export 2>&1 | grep -v '^✔' || true
status=0
for o in .lake/build/ir/Tests/Kernel/Host/Kernels.c.o.export .lake/build/ir/NumLean/Kernel/Host/Lib/Update.c.o.export \
         .lake/build/ir/NumLean/Kernel/Host/Lib/Gemm.c.o.export; do
  objdump -d "$o" | awk '/^[0-9a-f]+ <.*>:$/ { name = $2 } /zmm/ { z[name]++ } END { for (n in z) print n }' | sort > "$o.zmm"
  # outside the second builds and their switches
  bad=$(grep -v -E 'c(32|64)i(32|64)w(_push|_pop|_body)?(_raw)?(___boxed)?>:$' "$o.zmm" || true)
  wide=$(grep -c -E 'c(32|64)i(32|64)w(_body)?>:$' "$o.zmm" || true)
  if [ -n "$bad" ]; then echo "wide-check: 512-bit registers outside a second build in $o:"; echo "$bad"; status=1; fi
  echo "wide-check: $o: $wide second builds with 512-bit registers, none elsewhere"
  rm -f "$o.zmm"
done
# the second build of the contiguous `axpyK` of the tests is vectorised wider
objdump -d .lake/build/ir/Tests/Kernel/Host/Kernels.c.o.export | awk '/^[0-9a-f]+ <.*>:$/ { name = $2 } /zmm/ { z[name]++ } END { for (n in z) print n }' \
  | grep -q 'axpyWide_c64i32w>:$' || { echo "wide-check: the second build of axpyWide has no 512-bit register"; status=1; }
exit $status
