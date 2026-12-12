#!/usr/bin/env bash
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
# shellcheck source=versions.env
. "$here/versions.env"

kernels=(term graph answers agenda sorts native-graph native-answers validation validation-source engine)
check=0
if [[ "${1:-}" == --check ]]; then
  check=1
  shift
fi
if [[ $# -gt 1 ]]; then
  echo "usage: $0 [--check] [kernel]" >&2
  exit 2
fi
if [[ $# == 1 ]]; then
  kernels=("$1")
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
  local package="$1" namespace="$2"
  shift 2
  local destination="$here/lean/$namespace"
  local model="$scratch/rwlog_$package.llbc"
  local generated_dir="$scratch/$package"
  local crate="rwlog_$package"
  local roots=()
  local charon_flags=()
  local aeneas_flags=()
  local name old
  if [[ "$package" == engine ]]; then
    crate=rwlog
  fi
  for name in "$@"; do
    case "$name" in
      \{*) roots+=(--start-from "$name") ;;
      *) roots+=(--start-from "$crate::$name") ;;
    esac
  done
  if [[ "$namespace" == RwlogNativeGraph ]]; then
    model="$scratch/rwlog_native_graph.llbc"
    generated_dir="$scratch/native-graph"
    charon_flags+=(--sysroot default --include rwlog_sorts::sort_input::SortDef
      --include rwlog_term::view::Node --opaque rwlog_graph::native_storage)
    aeneas_flags+=(-namespace rwlog_native_graph -abort-on-error)
  elif [[ "$namespace" == RwlogNativeAnswers ]]; then
    model="$scratch/rwlog_native_answers.llbc"
    generated_dir="$scratch/native-answers"
    charon_flags+=(--sysroot default --opaque rwlog_graph --include rwlog_term)
    aeneas_flags+=(-namespace rwlog_native_answers -abort-on-error
      -lean-models "$here/lean-models/answers-graph.json")
  elif [[ "$namespace" == RwlogValidationSource ]]; then
    model="$scratch/rwlog_validation_source.llbc"
    generated_dir="$scratch/validation-source"
    charon_flags+=(--include rwlog_graph::source --include rwlog_graph::source_structure
      --include rwlog_graph::lowering::stack_pop --include rwlog_graph::lowering::stack_push)
    aeneas_flags+=(-namespace rwlog_validation_source -abort-on-error
      -lean-models "$here/lean-models/validation-source.json")
  elif [[ "$namespace" == RwlogValidation ]]; then
    model="$scratch/rwlog_validation.llbc"
    generated_dir="$scratch/validation"
    charon_flags+=(--include rwlog_sorts --opaque rwlog_sorts::sort_wellformed::check_prepared
      --opaque rwlog_sorts::sort_input::encode
      --include rwlog_term::ground --include rwlog_term::guard_head
      --opaque rwlog_graph::plan --opaque rwlog_graph::arena --opaque rwlog_graph::native_storage)
    aeneas_flags+=(-abort-on-error -lean-models "$here/lean-models/validation-graph.json")
  elif [[ "$namespace" == RwlogEngine ]]; then
    charon_flags+=(--include rwlog_agenda --include rwlog_graph --include rwlog_sorts --include rwlog_term
      --opaque rwlog_answers --include rwlog_answers::Answer --include rwlog_answers::solve::JobProgress
      --opaque rwlog_answers::Answer::column_index --opaque rwlog_answers::Answer::satisfies_ground_key
      --opaque rwlog_answers::Answer::unit --opaque rwlog_answers::Answer::project_visible
      --opaque rwlog_answers::Answer::ground_restriction
      --opaque rwlog_graph::plan --opaque rwlog_graph::arena --opaque rwlog_graph::native_storage
      --opaque rwlog::validation)
    aeneas_flags+=(-namespace rwlog_engine -abort-on-error -lean-models "$here/lean-models/engine.json")
  elif [[ "$package" == graph ]]; then
    aeneas_flags+=(-abort-on-error -lean-models "$here/lean-models/graph-types.json")
    charon_flags+=(--opaque rwlog_graph::open_calls::build
      --opaque 'rwlog_graph::open_calls::{rwlog_graph::open_calls::CompletionLayers}::step')
    roots+=(--include rwlog_sorts::sort_input::SortDef)
    roots+=(--start-from '{core::default::Default for rwlog_graph::open_calls::CompletionLayers}::default'
      --include 'alloc::vec::{core::default::Default for alloc::vec::Vec}::default'
      --include 'core::option::{core::default::Default for core::option::Option}::default')
  fi
  if [[ "$namespace" == RwlogAnswers ]]; then
    roots+=(--include rwlog_term::view::Head --include rwlog_term::view::Hop)
  fi
  mkdir "$generated_dir"
  (
    cd "$here/runtime/$package"
    export CARGO_TARGET_DIR="$scratch/target"
    if [[ "$namespace" == RwlogNativeGraph || "$namespace" == RwlogNativeAnswers || "$namespace" == RwlogEngine ]]; then
      export CARGO_TARGET_DIR="$scratch/$namespace-target"
    fi
    charon cargo --preset=aeneas --dest-file "$model" "${charon_flags[@]}" "${roots[@]}" -- --locked --lib
  )
  aeneas -backend lean "$model" -dest "$generated_dir" -split-files -no-progress-bar "${aeneas_flags[@]}"

  if [[ "$namespace" == RwlogGraph || "$namespace" == RwlogNativeGraph || "$namespace" == RwlogNativeAnswers ||
        "$namespace" == RwlogValidation ||
        "$namespace" == RwlogValidationSource || "$namespace" == RwlogEngine ]]; then
    mkdir -p "$destination"
    for name in Types.lean Funs.lean; do
      if [[ "$check" == 1 ]]; then
        diff -u "$destination/$name" "$generated_dir/$name"
      else
        cp "$generated_dir/$name" "$destination/$name"
      fi
    done
  elif [[ "$check" == 1 ]]; then
    diff -ru "$destination" "$generated_dir"
  else
    mkdir -p "$destination"
    for old in "$destination"/*.lean; do
      if [[ -f "$old" && ! -e "$generated_dir/${old##*/}" ]] &&
         [[ "$(head -n 1 "$old")" == "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS" ]]; then
        unlink "$old"
      fi
    done
    cp -R "$generated_dir/." "$destination/"
  fi
}

for kernel in "${kernels[@]}"; do
  case "$kernel" in
    term) extract term RwlogTerm view::resolve unify::unify_with_memo view::checks_interned \
      unify::take_solved_bindings view::unary_local view::checked_join_head ground::step guard_head::step locals::step ;;
    graph) extract graph RwlogGraph driver::compile_program adapter::compile_with_storage lowering::emit lowering::schedule_expr lowering::patch_call \
      lowering::span_slots lowering::emit_span lowering::compile_term demand::GroundKey::cells demand::narrow demand::common \
      demand::into_hidden_body demand::out_of_hidden_body demand::into_call demand::out_of_call \
      plan::source_metadata plan::activation_from plan::pair_from source_structure::check \
      open_calls::build open_calls::CompletionLayers::step open_calls::CompletionLayers::accepts_copy open_calls::finish_layer open_calls::lift_split \
      cut_scope::link cut_scope::prepare_ports \
      activation::activation_at activation::prepare activation::install activation::service_activation \
      constructors::empty_indexed constructors::refutes interning::intern_scoped interning::intern_name ;;
    answers) extract answers RwlogAnswers 'columns::*' readback::root_from_hop readback::local_slot readback::service readback::service_row slots::prepare solve::step solve::service_job assemble::join assemble::equation assemble::domain assemble::emit_local assemble::map assemble::restriction assemble::write_column assemble::write_constraint assemble::finish_row _::project_visible ;;
    agenda) extract agenda RwlogAgenda delivery::register delivery::commit_publication \
      delivery::register_active delivery::service_wake delivery::consume_payload delivery::consume_active delivery::wake_reader delivery::consume_reader delivery::close_notice delivery::service_close_readers delivery::seal_active \
      queue::schedule queue::offer queue::pulse checked_lifecycle \
      completion::input_progress completion::can_close completion::query_lifecycle completion::component_input_ready completion::resolve_probe \
      completion::registered_progress completion::quiet_inputs completion::component_dependencies \
      completion::check_table component_request::request \
      completion::build_root completion::observe_root completion::copy_root completion::RootPhase::owns_publication \
      completion::begin_component completion::advance_component completion::service_component_ticket completion::note_row_work \
      consume_cursor join_prefix resume_prefix dispatch_ticket classify \
      advance::advance advance::query_status publication::next_cell publication::descend publication::advance_key publication::publish_leaf publication::service_publication \
      registry::demand_active registry::subscribe registry::source_progress registry::query_progress registry::retained_row producer::Work::owner producer::admit producer::resume_activation producer::start_query producer::start_kernel producer::start_publication producer::start_reduction reduction::service_reduction producer::notify_closed_source producer::subscribe_probe producer::retire producer::service \
      candidates::admit_delivery candidates::service_pair candidates::freeze_all candidates::freeze_matching \
      candidates::is_empty candidates::step candidates::append_index ;;
    native-graph) extract graph RwlogNativeGraph plan::Plan::compile plan::Plan::root_instruction \
      plan::Plan::instruction_count plan::Plan::arena plan::Plan::arena_mut plan::Plan::sort_declarations \
      plan::Plan::join_slot plan::Plan::prepare_activation plan::Plan::completion_layers plan::Plan::extend_completion \
      arena::Arena::new arena::Arena::nodes arena::Arena::intern arena::Arena::intern_symbol arena::Arena::scope_width \
      arena::Arena::symbol arena::Arena::symbol_id arena::Arena::contains_symbol arena::Arena::symbol_count \
      demand::GroundKey::cells adapter::compile_with_storage ;;
    native-answers) extract answers RwlogNativeAnswers AnswerJob::start_equation AnswerJob::start_domain \
      AnswerJob::start_join AnswerJob::start_hide_prefix AnswerJob::start_transport AnswerJob::step \
      Answer::column_index Answer::satisfies_ground_key Answer::ground_restriction Answer::project_visible ;;
    validation-source) extract engine RwlogValidationSource validation::validate_structure ;;
    engine) extract engine RwlogEngine start Query::advance Query::status Query::answers Query::node Query::symbol ;;
    validation) extract engine RwlogValidation validation::prepare_sorts validation::prepare_sorts_on \
      '{core::default::Default for rwlog::validation::GroundStates}::default' \
      '{core::convert::From for rwlog::validation::ConstraintError}::from' \
      validation::PreparedSorts::start_constraint validation::PreparedSorts::membership_table \
      validation::PreparedSorts::sort_column validation::ConstraintJob::advance \
      validation::ConstraintJob::advance_on ;;
    sorts) extract sorts RwlogSorts reduction::step sort_input::encode grouping::record projection::begin projection::step projection::in_scope guard::step guard::classify guard::column_empty guard::ground_sort \
      guard::ground_different guard::ground_application guard::hidden_group_step sort_wellformed::check_prepared \
      tree_cardinality_synth::synthesize ;;
    *) echo "unknown runtime kernel: $kernel" >&2; exit 2 ;;
  esac
done
