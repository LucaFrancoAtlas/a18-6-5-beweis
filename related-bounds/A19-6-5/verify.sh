#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")"
[[ -z "${PYTHONOPTIMIZE:-}" ]] || { echo "Unset PYTHONOPTIMIZE first." >&2; exit 1; }
[[ $# == 0 || ( $# == 1 && $1 == full ) ]] || { echo 'Usage: bash verify.sh [full]' >&2; exit 1; }
sha256sum --quiet -c SHA256SUMS
if [[ "${1:-}" == full ]]; then
    bash a19/run.sh
    bash go19/run.sh
    echo 'A19 FULL REPLAY OK'
else
    bash go19/sample.sh
    echo 'A19 SAMPLE OK. Complete generation requires full mode.'
fi
