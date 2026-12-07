#!/usr/bin/env bash
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Fake Lean side of the c_baseline.sh test: prints fixed measurements. FAKE_MODE: `ok` (default),
# `bad` (a stray non-measurement line on stdout), `keys` (another kernel name).
case ${FAKE_MODE:-ok} in
  bad) echo "starting up" ;;
esac
if [ "${FAKE_MODE:-ok}" = keys ]; then
  echo "other 1000 200.0"
else
  echo "axpy 1000 200.0"
  echo "dot 1000 150.5"
fi
echo "diagnostics go to stderr" >&2
