#!/usr/bin/env bash
set -uo pipefail

cd "$(dirname "$0")/.."

LOG="$HOME/xilon-audit/tests-$(date +%Y%m%d-%H%M%S)"
mkdir -p "$LOG"

passed=0
failed=0
total=0

for test in tests/*.ts; do
    total=$((total + 1))
    name=$(basename "$test")
    start=$(date +%s)

    echo "=== $name ==="

    npx --no-install tsx "$test" 2>&1 | tee "$LOG/$name.log"
    code=${PIPESTATUS[0]}
    duration=$(($(date +%s) - start))

    if [ "$code" -eq 0 ]; then
        passed=$((passed + 1))
        echo "PASS: $name (${duration}s)"
    else
        failed=$((failed + 1))
        echo "FAIL: $name (${duration}s, exit=$code)"
    fi
done

echo "TOTAL: $total"
echo "PASSED: $passed"
echo "FAILED: $failed"
echo "LOGS: $LOG"

[ "$failed" -eq 0 ]
