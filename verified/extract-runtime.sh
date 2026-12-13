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
      *) echo "unexpected extraction artifact: ${source##*/}" >&2; exit 1 ;;
    esac
  done
  if [[ ${#generated[@]} != 2 ]]; then
    echo "missing extraction artifacts for $namespace" >&2
    exit 1
  fi
  if [[ "$check" == 1 ]]; then
    diff -ru "$destination" "$output"
  else
    mkdir -p "$destination"
    cp "${generated[@]}" "$destination/"
  fi
}

# Extract the shared source and term datatypes once with their consumers.
extract certificate rwlog_certificate RwlogCertificate \
  --include rwlog_term::arena \
  --include rwlog_term::view \
  --include rwlog_term::direct \
  --include rwlog_graph::source \
  --include rwlog_graph::source_structure \
  --include rwlog_graph::lowering \
  --include rwlog_sorts \
  --include rwlog_certificate \
  --start-from rwlog_certificate::gate::Query::start_with_names \
  --start-from rwlog_certificate::gate::check_structure \
  --start-from rwlog_certificate::gate::PendingStartup::sorts \
  --start-from rwlog_certificate::gate::PendingStartup::finish \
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
  --start-from rwlog_certificate::query::Query::family_node \
  --start-from rwlog_certificate::query::Query::ground_pair \
  --start-from rwlog_certificate::query::Query::source_node \
  --start-from rwlog_certificate::query::Query::nodes \
  --start-from rwlog_certificate::query::Query::contains \
  --start-from rwlog_certificate::query::Query::cardinality \
  --start-from rwlog_certificate::query::Query::materialize \
  --start-from rwlog_certificate::family_view::GroundRows::len \
  --start-from rwlog_certificate::family_view::GroundRows::is_empty \
  --start-from rwlog_certificate::family_view::GroundRows::get \
  --start-from rwlog_certificate::family_view::GroundRows::span \
  --start-from rwlog_certificate::family_cardinality::FamilyCount::advance \
  --start-from rwlog_certificate::family_cardinality::FamilyCount::pair_at \
  --start-from rwlog_certificate::family_cardinality::Cardinality::is_empty \
  --start-from rwlog_certificate::gate::Query::nodes \
  --start-from rwlog_certificate::gate::Query::guards \
  --start-from rwlog_certificate::source::check_source_with_names
