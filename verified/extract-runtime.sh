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
unit="${1:-all}"
if [[ $# -gt 1 || ( "$unit" != all && "$unit" != gate && "$unit" != relational && "$unit" != family && "$unit" != driver ) ]]; then
  echo "usage: $0 [--check] [all|gate|relational|family|driver]" >&2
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

# The protected gate owns the checked source, term, and sort types.
if [[ "$unit" == all || "$unit" == gate ]]; then
  extract certificate rwlog_certificate RwlogCertificate \
    --include rwlog_term::arena \
    --include rwlog_term::view \
    --include rwlog_term::direct \
    --include rwlog_graph::source \
    --include rwlog_graph::source_structure \
    --include rwlog_graph::lowering \
    --include rwlog_sorts \
    --include rwlog_certificate \
    --start-from rwlog_certificate::system::new \
    --start-from rwlog_certificate::system::fresh \
    --start-from rwlog_certificate::system::symbol \
    --start-from rwlog_certificate::system::apply \
    --start-from rwlog_certificate::system::equate \
    --start-from rwlog_certificate::system::solve \
    --start-from rwlog_certificate::system::inspect \
    --start-from rwlog_certificate::gate::Query::start_with_names \
    --start-from rwlog_certificate::gate::check_structure \
    --start-from rwlog_certificate::gate::PendingStartup::sorts \
    --start-from rwlog_certificate::gate::PendingStartup::finish \
    --start-from rwlog_certificate::gate::Query::advance \
    --start-from rwlog_certificate::gate::Query::plan_record \
    --start-from rwlog_certificate::gate::Query::status \
    --start-from rwlog_certificate::gate::Query::answer \
    --start-from rwlog_certificate::gate::Query::published_len \
    --start-from rwlog_certificate::gate::Query::read_answer \
    --start-from rwlog_certificate::publication::Ledger::new \
    --start-from rwlog_certificate::publication::Ledger::len \
    --start-from rwlog_certificate::publication::Ledger::read \
    --start-from rwlog_certificate::publication::Ledger::record_reference \
    --start-from rwlog_certificate::publication::Ledger::record_family \
    --start-from rwlog_certificate::source_index::find \
    --start-from rwlog_certificate::ground::seed \
    --start-from rwlog_certificate::ground::singleton_state \
    --start-from rwlog_certificate::ground::knows_symbol \
    --start-from rwlog_certificate::gate::Query::nodes \
    --start-from rwlog_certificate::gate::Query::guards \
    --start-from rwlog_certificate::source::check_source_with_names
fi

# The relational unit only receives numeric records from the gate.
if [[ "$unit" == all || "$unit" == relational ]]; then
  extract relational rwlog_relational RwlogRelational --include rwlog_relational
fi

# This unit links the two verified services without re-extracting either.
if [[ "$unit" == all || "$unit" == driver ]]; then
  extract driver rwlog_driver RwlogDriver --include rwlog_driver
fi

# Scoped multi-variable products share the gate's solver via numeric handles.
if [[ "$unit" == all || "$unit" == family ]]; then
  extract family rwlog_family RwlogFamily --include rwlog_family
fi
