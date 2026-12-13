#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${1:?pass absolute path to verified base .olean directory}:${LEAN_PATH:-}"
lean --version
for f in TypeCShape TypeCEqualityAbove18 TypeCEqualityAll TypeCThresholdShape TypeCBaseIso   TypeCBaseIsoThreshold TypeCGlue TypeCPaletteIso CompletionControl; do
  lean -o "$f.olean" "$f.lean"
done
