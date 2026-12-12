#!/usr/bin/env bash
# Usage from any directory: bash audit/run.sh [--replay] [--fresh] [--second DIRECTORY]
set -euo pipefail
cd "$(dirname "$0")/.."
doReplay=0; doFresh=0; second=''
while (($#)); do
  case "$1" in
    --replay) doReplay=1;;
    --fresh) doFresh=1;;
    --second) shift; second="$(cd "$1" && pwd)"; doReplay=1;;
    *) printf 'Unknown option %s\n' "$1" >&2; exit 2;;
  esac
  shift
done
mkdir -p .lake
log="$(mktemp -d "$PWD/.lake/audit.XXXXXXXX")"
printf 'Audit output in %s\n' "$log"
trap 'echo "A check failed. Inspect $log" >&2' ERR
lakecmd=(lake)
if [[ -n "${PACKAGE_OVERRIDES:-}" ]]; then
  lakecmd+=("--packages=$PACKAGE_OVERRIDES" --no-cache)
fi
checked() {
  local f=$1
  shift
  if ! "$@" >"$log/$f" 2>&1; then tail -40 "$log/$f" >&2; return 1; fi
  printf 'PASS %s\n' "$f"
}
lean --version > "$log/Version.txt"
grep -Fq 'version 4.36.0,' "$log/Version.txt"
checked Build.log "${lakecmd[@]}" build
export LEAN_PATH="$("${lakecmd[@]}" env printenv LEAN_PATH)"
checked Axioms.txt lean audit/AllAxioms.lean
checked Standalone.log lean -o .lake/build/lib/lean/Standalone.olean Standalone.lean
checked Examples.log lean Examples.lean
checked Statements.log lean audit/Statements.lean
checked Contract.log lean audit/Contract.lean
checked Signatures.tsv lean audit/Signatures.lean
checked Checks.log python3 audit/Checks.py
if ((doReplay)); then checked SerialOfficial.log bash audit/replay.sh leanchecker; fi
if [[ -n "$second" ]]; then
  checked SerialSecond.log bash audit/replay.sh "$second/lean4lean"
  checked Closure.log "$second/proofClosure"
fi
if ((doFresh)); then
  checked Fresh.log leanchecker --verbose --fresh Paper
  printf 'Exit 0\n' >> "$log/Fresh.log"
fi
python3 audit/check.py "$log" | tee "$log/Summary.txt"
