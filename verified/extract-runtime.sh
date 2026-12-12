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

extract() {
  local package="$1" name="$2" namespace="$3"
  shift 3
  local output="$scratch/$namespace"
  local destination="$here/lean/$namespace"
  local source generated=()
  (
    cd "$here/runtime/$package"
    export CARGO_TARGET_DIR="$scratch/target"
    charon cargo --preset=aeneas --dest-file "$scratch/$name.llbc" "$@" -- --locked --lib
  )
  mkdir "$output"
  aeneas -backend lean "$scratch/$name.llbc" -dest "$output" \
    -split-files -no-progress-bar -abort-on-error

  for source in "$output"/*; do
    case "${source##*/}" in
      Types.lean|Funs.lean) generated+=("$source") ;;
      FunsExternal_Template.lean)
        if [[ "$namespace" != RwlogCertificate || ! -f "$destination/FunsExternal.lean" ]] ||
           [[ "$(sed -n 's/^axiom \([^ :]*\).*/\1/p' "$source")" != alloc.string.String.as_bytes ]]; then
          echo "unexpected external functions for $namespace" >&2
          exit 1
        fi
        ;;
      *) echo "unexpected extraction artifact: ${source##*/}" >&2; exit 1 ;;
    esac
  done
  if [[ ${#generated[@]} != 2 ]]; then
    echo "missing extraction artifacts for $namespace" >&2
    exit 1
  fi
  if [[ "$check" == 1 ]]; then
    if [[ "$namespace" == RwlogCertificate ]]; then
      for source in "${generated[@]}"; do
        diff -u "$destination/${source##*/}" "$source"
      done
    else
      diff -ru "$destination" "$output"
    fi
  else
    mkdir -p "$destination"
    cp "${generated[@]}" "$destination/"
  fi
}

# Extract the shared source and term datatypes once with their consumers.
extract certificate rwlog_certificate RwlogCertificate \
  --consts values \
  --include rwlog_term::view \
  --include rwlog_term::direct \
  --include rwlog_graph::source \
  --include rwlog_graph::source_structure \
  --include rwlog_graph::lowering \
  --include rwlog_sorts::sort_input::SortDef \
  --include rwlog_certificate \
  --start-from rwlog_certificate::gate::Query::start \
  --start-from rwlog_certificate::gate::validate_structure \
  --start-from rwlog_certificate::gate::Query::advance \
  --start-from rwlog_certificate::gate::Query::status \
  --start-from rwlog_certificate::gate::Query::answer \
  --start-from rwlog_certificate::gate::Query::published_len \
  --start-from rwlog_certificate::gate::Query::read_answer \
  --start-from rwlog_certificate::query::Query::new \
  --start-from rwlog_certificate::query::Query::advance \
  --start-from rwlog_certificate::query::Query::status \
  --start-from rwlog_certificate::query::Query::published_len \
  --start-from rwlog_certificate::query::Query::read_answer \
  --start-from rwlog_certificate::query::Query::nodes \
  --start-from rwlog_certificate::recurrence::contains \
  --start-from rwlog_certificate::gate::Query::nodes \
  --start-from rwlog_certificate::gate::Query::guards \
  --start-from rwlog_certificate::source::check_source \
  --start-from rwlog_certificate::check_images \
  --start-from rwlog_certificate::check_arena_suffix \
  --start-from rwlog_certificate::check_source_term_records \
  --start-from rwlog_certificate::rows::check_subsumption \
  --start-from rwlog_certificate::rows::check_intersection \
  --start-from rwlog_certificate::rows::check_composition \
  --start-from rwlog_certificate::rows::check_guard_coverage \
  --start-from rwlog_certificate::refutation::span_equations \
  --start-from rwlog_certificate::refutation::check_clash \
  --start-from rwlog_certificate::refutation::check_occurs \
  --start-from rwlog_certificate::generality::check_generality

extract sorts rwlog_sort_certificate RwlogSortCertificate \
  --start-from rwlog_sorts::sort_input::encode \
  --start-from rwlog_sorts::sort_wellformed::check_prepared
