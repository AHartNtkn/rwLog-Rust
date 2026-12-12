#!/usr/bin/env bash
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
# shellcheck source=versions.env
. "$here/versions.env"

check=0
if [[ "${1:-}" == --check ]]; then
  check=1
  shift
fi
if [[ $# != 0 ]]; then
  echo "usage: $0 [--check]" >&2
  exit 2
fi

require_commit() {
  if [[ ! "$2" =~ ^[0-9a-f]{7,40}$ || "$3" != "$2"* ]]; then
    echo "$1 reports commit '$2', versions.env records '$3'" >&2
    exit 1
  fi
}
require_commit aeneas "$(aeneas -version | sed -n 's/^aeneas //p')" "$AENEAS_COMMIT"
require_commit charon "$(charon version | sed -n 's/^.*(\(.*\))$/\1/p')" "$CHARON_COMMIT"

scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT

(
  cd "$here/runtime/certificate"
  export CARGO_TARGET_DIR="$scratch/target"
  charon cargo --preset=aeneas --dest-file "$scratch/rwlog_certificate.llbc" \
    --include rwlog_term::view::Node --start-from rwlog_certificate::check_images -- --locked --lib
)
mkdir "$scratch/lean"
aeneas -backend lean "$scratch/rwlog_certificate.llbc" -dest "$scratch/lean" \
  -split-files -no-progress-bar -abort-on-error

destination="$here/lean/RwlogCertificate"
generated=()
for source in "$scratch/lean"/*; do
  case "${source##*/}" in
    Types.lean|Funs.lean) generated+=("$source") ;;
    *) echo "unexpected extraction artifact: ${source##*/}" >&2; exit 1 ;;
  esac
done
if [[ ${#generated[@]} != 2 ]]; then
  echo "missing extraction artifacts" >&2
  exit 1
fi
if [[ "$check" == 1 ]]; then
  diff -ru "$destination" "$scratch/lean"
else
  mkdir -p "$destination"
  cp "${generated[@]}" "$destination/"
fi
