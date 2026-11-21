#!/bin/sh
# Builds and runs a compiled program of the host backend of the kernel language (`NumLean/Kernel/Host/`).
#
# A kernel compiled with `@[kernel_extern]` is C inside the C that Lean generates, so it cannot run in the
# interpreter: its tests are a compiled program. Until `Tests.lean` calls them from its `main`, this script links
# the program by hand: it builds the root module, collects the object files of every module it imports, and links
# them as Lake links a `lean_exe`.
#
# Usage: Tests/Kernel/Host/run.sh [ROOT [ARGS...]]
#   ROOT: the module with `main` (default: Tests.Kernel.Host.Main; the timing program is Tests.Kernel.Host.Bench)
set -e
cd "$(dirname "$0")/../../.."
ROOT="${1:-Tests.Kernel.Host.Main}"
[ $# -gt 0 ] && shift
OUT=".lake/build/host-tests"
mkdir -p "$OUT"
lake build "$ROOT" libNumLeanNative 2>&1 | grep -v '^✔' || true
lake env lean --run Tests/Kernel/Host/Deps.lean "$ROOT" > "$OUT/$ROOT.mods"
# the object file of a module: in this package or in one of its dependencies; the modules of the toolchain
# (Init, Std, Lean, Lake) are in its libraries
: > "$OUT/$ROOT.targets"
: > "$OUT/$ROOT.rsp"
while read -r m; do
  case "$m" in Init|Init.*|Std|Std.*|Lean|Lean.*|Lake|Lake.*) continue ;; esac
  rel="$(echo "$m" | tr . /).c.o.export"
  echo "+$m:c.o.export" >> "$OUT/$ROOT.targets"
  found=""
  for d in .lake/build/ir .lake/packages/*/.lake/build/ir; do
    if [ -e "$d/$(echo "$m" | tr . /).c" ] || [ -e "$d/$rel" ]; then found="$d/$rel"; break; fi
  done
  if [ -z "$found" ]; then echo "run.sh: no object for the module $m" >&2; exit 1; fi
  echo "\"$found\"" >> "$OUT/$ROOT.rsp"
done < "$OUT/$ROOT.mods"
xargs lake build < "$OUT/$ROOT.targets" 2>&1 | grep -v '^✔' || true
lake env leanc -o "$OUT/$ROOT" "@$OUT/$ROOT.rsp" -L.lake/build/lib -lNumLeanNative
LD_LIBRARY_PATH=".lake/build/lib:$LD_LIBRARY_PATH" exec "$OUT/$ROOT" "$@"
