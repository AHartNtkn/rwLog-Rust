#!/usr/bin/env bash
# Regenerate lean/RwlogCore from rust/src with Charon and Aeneas.
#
#   ./extract.sh           regenerate
#   ./extract.sh --check   regenerate, then fail if the result differs from
#                          what git has (this is what CI runs)
#
# Needs `charon` and `aeneas` on PATH, at the commits recorded in
# versions.env; the script refuses to run with any other. With nix:
#
#   . ./versions.env
#   nix shell "github:AeneasVerif/aeneas/$AENEAS_COMMIT#aeneas" \
#             "github:AeneasVerif/aeneas/$AENEAS_COMMIT#charon" \
#             --extra-substituters https://hacl.cachix.org \
#             --extra-trusted-public-keys hacl.cachix.org-1:FzsZ2xsByOwKwIWNPII7yMOelJNDZ12mDAj3d1eGX0c= \
#             -c ./extract.sh
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
# shellcheck source=versions.env
. "$here/versions.env"

check=0
case "${1:-}" in
  "") ;;
  --check) check=1 ;;
  *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac

# Each tool reports the commit it was built from, in full or abbreviated.
require_commit() { # require_commit <tool> <reported commit> <recorded commit>
  if [[ ! "$2" =~ ^[0-9a-f]{7,40}$ || "$3" != "$2"* ]]; then
    echo "$1 reports commit '$2', versions.env records '$3'" >&2
    exit 1
  fi
}
require_commit aeneas "$(aeneas -version | sed -n 's/^aeneas //p')" "$AENEAS_COMMIT"
require_commit charon "$(charon version | sed -n 's/^.*(\(.*\))$/\1/p')" "$CHARON_COMMIT"

out="$here/lean/RwlogCore"
temp="$(mktemp -d)"
trap 'rm -rf "$temp"' EXIT
mkdir "$temp/lean"
llbc="$temp/rwlog_core.llbc"
(cd "$here/rust" && charon cargo --preset=aeneas --dest-file "$llbc" -- --locked --lib)
aeneas -backend lean "$llbc" -dest "$temp/lean" -split-files -no-progress-bar

if [[ "$check" == 1 ]]; then
  diff -ru "$out" "$temp/lean"
else
  mkdir -p "$out"
  cp -R "$temp/lean/." "$out/"
fi
