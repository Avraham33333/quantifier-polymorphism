#!/usr/bin/env bash
# Build the pinned verifier in a dedicated new subdirectory. The path to the
# resulting executables is the argument of run.sh --second.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake
root=$(mktemp -d "$PWD/.lake/checker.XXXXXXXX")
rev=23fd0341e823a332ce5df21a1897c8afcbf34471
curl -fLSs --retry 3 "https://codeload.github.com/digama0/lean4lean/tar.gz/$rev" -o "$root/source.tar.gz"
got=$(gzip -dc "$root/source.tar.gz" | { git get-tar-commit-id; cat >/dev/null; })
[[ "$got" == "$rev" ]]
tar -xzf "$root/source.tar.gz" --strip-components=1 -C "$root"
cp audit/Closure.lean "$root/"
cd "$root"
printf '\n[[lean_exe]]\nname = "proofClosure"\nroot = "Closure"\n' >> lakefile.toml
if [[ -n "${PACKAGE_OVERRIDES:-}" ]]; then
  lake --packages="$PACKAGE_OVERRIDES" --no-cache build lean4lean proofClosure
else
  lake build lean4lean proofClosure
fi
printf '\nUse this directory with --second\n%s\n' "$root/.lake/build/bin"
