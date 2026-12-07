#!/bin/sh
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# The compiled check of the host dialect of the kernel code generator: prints the kernels of
# Tests/Kernel/Codegen/HostCheck.lean as GNU C, compiles them with `cc` and `clang` (those that exist; also with
# the address and undefined-behaviour sanitizers when they work), runs them and compares the output bit for bit
# with the interpreter; with `clang`, the OpenCL text of the same kernels is also given to its OpenCL C front end
# (syntax and types; it is not run). It needs a C compiler, so it is not part of `lake build Tests`.
#
# Usage: Tests/Kernel/Codegen/host-check.sh
# The check runs while the module is elaborated; its artifacts are removed first, so that it runs every time.
set -e
cd "$(dirname "$0")/../../.."
rm -f .lake/build/lib/lean/Tests/Kernel/Codegen/HostCheck.*
exec lake build Tests.Kernel.Codegen.HostCheck
