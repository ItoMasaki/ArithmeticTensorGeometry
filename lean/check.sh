#!/usr/bin/env bash
set -euo pipefail
proofs="$(cd "$(dirname "$0")" && pwd)"
mathlib="${MATHLIB_DIR:-$proofs/.mathlib}"
rev=c44e0c8ee63ca166450922a373c7409c5d26b00b
if [[ ! -d "$mathlib" ]]; then
  git clone --quiet --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git "$mathlib"
fi
cd "$mathlib"
[[ "$(git rev-parse HEAD)" == "$rev" ]] || { echo "Expected mathlib $rev" >&2; exit 1; }
if [[ ! -f .lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Log/Basic.olean ]]; then
  lake exe cache get Mathlib/Analysis/SpecialFunctions/Log/Basic.lean \
    Mathlib/Tactic/FinCases.lean Mathlib/Tactic/NormNum.lean
fi
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
lean --version
lean -DwarningAsError=true -R "$proofs" -o "$out/LocalMaps.olean" "$proofs/LocalMaps.lean"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean -DwarningAsError=true -R "$proofs" -o "$out/Bounds.olean" "$proofs/Bounds.lean" | tee "$out/log"
lean -DwarningAsError=true -R "$proofs" "$proofs/Parity.lean" | tee -a "$out/log"
if grep -q 'sorryAx' "$out/log"; then exit 1; fi
