#!/usr/bin/env bash
# Compile all modules in order. Uses a prebuilt Mathlib read-only; writes only .lake/ here.
# Usage: MATHLIB_PACKAGES=<dir> ./build.sh
# MATHLIB_PACKAGES: the packages folder of a built Mathlib at commit d13f23b723 (Lean 4.34.1).
# RECHECK=1: build, then replay each module in the kernel with leanchecker.
set -eu
cd "$(dirname "$0")"
P=${MATHLIB_PACKAGES:?set this to the packages folder of a built Mathlib at commit d13f23b723}
LEAN=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.34.1/bin/lean
PATH=$(dirname "$LEAN"):$PATH; export PATH
out=$PWD/.lake/build; mkdir -p "$out/SB10"
LEAN_PATH=$out; for d in "$P"/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$d; done; export LEAN_PATH
mods="Defs Core Shuffle Independent NoTies LastK Limit Converse Circle Axioms"
for m in $mods; do echo "== $m $(date -u +%T)"; "$LEAN" -j2 -o "$out/SB10/$m.olean" -i "$out/SB10/$m.ilean" "SB10/$m.lean"; done
"$LEAN" -j2 -o "$out/SB10.olean" SB10.lean
if [ "${RECHECK:-0}" != 0 ]; then for m in $mods; do echo "== leanchecker $m $(date -u +%T)"; leanchecker "SB10.$m"; done; fi
echo "ALL OK $(date -u +%T)"
