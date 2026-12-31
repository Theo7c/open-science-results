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
out=$PWD/.lake/build; mkdir -p "$out/Row7"
LEAN_PATH=$out; for d in "$P"/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$d; done; export LEAN_PATH
mods="Basic Centre Structure Compare Radau Main Existence Complete Examples"
for m in $mods; do echo "== $m $(date -u +%T)"; "$LEAN" -j2 -o "$out/Row7/$m.olean" -i "$out/Row7/$m.ilean" "Row7/$m.lean"; done
"$LEAN" -j2 -o "$out/Row7.olean" Row7.lean; "$LEAN" -j2 -o "$out/Row7/Axioms.olean" Row7/Axioms.lean
if [ "${RECHECK:-0}" != 0 ]; then for m in $mods; do echo "== leanchecker $m $(date -u +%T)"; leanchecker "Row7.$m"; done; fi
echo "ALL OK $(date -u +%T)"
