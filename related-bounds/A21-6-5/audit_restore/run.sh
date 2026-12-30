#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]]; then echo "Supply the residual directory." >&2; exit 1;fi
R=$(realpath "$1")
cd "$(dirname "$0")"
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
g++ -std=c++17 -O3 -march=native restore.cpp -o "$W/restore"
"$W/restore" "$R" >"$W/out.txt"
cmp "$W/out.txt" expected.txt
cat "$W/out.txt"
echo OK
