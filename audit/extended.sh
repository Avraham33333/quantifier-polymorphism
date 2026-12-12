#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake
out="$(mktemp -d "$PWD/.lake/extended.XXXXXXXX")"
cmd=(lake)
if [[ -n "${PACKAGE_OVERRIDES:-}" ]]; then
  cmd+=("--packages=$PACKAGE_OVERRIDES" --no-cache)
fi
export LEAN_PATH="$("${cmd[@]}" env printenv LEAN_PATH)"
lean audit/Revision.lean > "$out/Revision.log"
lean audit/EndToEnd.lean > "$out/EndToEnd.log"
lean audit/Hardware.lean | tee "$out/Hardware.log"
lean audit/WordTime.lean > "$out/WordTime.log"
"${cmd[@]}" build prefixTrials > "$out/PrefixBuild.log"
.lake/build/bin/prefixTrials | tee "$out/RunPrefix.log"
lean audit/RunBinary.lean | tee "$out/RunBinary.log"
python3 audit/prefix_cases.py | tee "$out/Prefix.txt"
lean --run audit/Inspect.lean > "$out/deps.tsv"
python3 audit/dependencies.py "$out/deps.tsv" | tee "$out/Dependencies.txt"
echo "Extended audit logs are in $out"
