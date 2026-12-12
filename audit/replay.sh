#!/usr/bin/env bash
# Run inside the project's Lake environment. Each source module containing
# declarations has a separate process to avoid cross-module region sharing.
set -euo pipefail
set -o noclobber
checker="${1:-leanchecker}"
for f in QuantifierPolymorphism/*.lean Paper/*.lean Standalone.lean; do
  m="${f%.lean}"
  m="${m//\//.}"
  printf 'BEGIN %s\n' "$m"
  "$checker" --verbose "$m"
  printf 'PASS %s\n' "$m"
done
