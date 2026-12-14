#!/usr/bin/env bash
set -euo pipefail
proofs="$(cd "$(dirname "$0")" && pwd)"
mathlib="${MATHLIB_DIR:-$proofs/.mathlib}"
rev=c44e0c8ee63ca166450922a373c7409c5d26b00b
if [[ ! -d "$mathlib" ]]; then
  git clone --quiet --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git "$mathlib"
fi
inputs=()
for path in "$@"; do
  [[ -f "$path" && "$path" == *.lean ]] || { echo "Expected a Lean input file" >&2; exit 1; }
  inputs+=("$(cd "$(dirname "$path")" && pwd)/$(basename "$path")")
done
cd "$mathlib"
[[ "$(git rev-parse HEAD)" == "$rev" ]] || { echo "Expected mathlib $rev" >&2; exit 1; }
if [[ ! -f .lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Log/Basic.olean ]]; then
  lake exe cache get Mathlib/Analysis/SpecialFunctions/Log/Basic.lean \
    Mathlib/Tactic/FinCases.lean Mathlib/Tactic/NormNum.lean Mathlib/Tactic/Ring.lean
fi
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
lean --version
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
modules=(LocalMaps Bounds Restriction Normalization Geometry Scalars Replay
         Parity Refinement Optimized BinaryCheck BinaryData IntervalCheck IntervalData Census)
for name in "${modules[@]}"; do
  lean -DwarningAsError=true -R "$proofs" -o "$out/$name.olean" "$proofs/$name.lean" | tee -a "$out/log"
done
for path in "${inputs[@]}"; do
  echo "Checking $path"
  lean -DwarningAsError=true "$path" | tee -a "$out/log"
done
if grep -Eq 'sorryAx|Lean.ofReduceBool' "$out/log"; then exit 1; fi
