# Optimization implementation

The [specification](optimization_specification.md) defines the acceptance
criteria. The current audit covers the Lean reference and extracted certificate checks.
The public Rust evaluator still needs an end-to-end proof.

## Executable verification boundary

Two non-overlapping Rust checking units use stock extraction. The certificate
crate checks arena suffixes, shared substitutions and witnesses for row
subsumption, intersection and composition. It reads slices and allocates
nothing. Lean's `RwLogVerified.Images.check_images_spec` interprets every
accepted image as a symbolic substitution under the arena interpretation.
The three `RwLogVerified.Rows` theorems check inclusion in the general span,
intersection, or composition specified by each accepted witness. Publication
and completion in `Query::advance` check the arena's appended node records.
`RwLogVerified.Arena.check_arena_suffix_spec` proves the exact check, and
`Arena.records_extend` and `Arena.arenaAt` establish finite term decoding
from the checked records given immutable arena extension. Each successful
reference intersection or composition checks its row against both premises
before retaining it. The shared solver supplies substitution images, guard
links and an existential composition witness. This checks one inclusion.
Most-generality, row reduction and the root publication proof remain open.

The equality-tape checkers verify rigid-root clashes and proper occurs
cycles. An accepted refutation rules out finite-term solutions to the
supplied equations under the stated arena interpretation. Native matching
still needs to emit these certificates before a failed fusion can justify
pruning in the protected reference lane.

The existing `rwlog_sorts::sort_wellformed::check_prepared` is the other unit.
`SortWellFormedNative.check_prepared_spec` proves the finite-intersection
condition for accepted declarations, given the source decoding and injective
symbol interpretation. Public startup uses this exact Rust checker for
nonempty sort lists. Fidelity of the source encoding and of the installed
membership table remain open at the public entry boundary.

Charon and Aeneas use their upstream pinned commits. Extraction replay
compares both generated directories byte for byte. The Lake audit allows
only Lean's standard axioms for the checked declarations. There are no
project-defined standard-library models, custom axioms, or generated-file
rewrites in these units.

The source denotation is in `lean/RwLog/Trusted/`. The pinned epoch-1 reference
and its fixed-sort bridge are in `lean/RwLog/Optimized/Epoch{Reference,Trace,Laws,Symbolic}.lean`.
`lean/AxiomAudit.lean` audits the reference theorems.

## Live runtime inventory

The following Rust directories still run outside extraction on the public
path. These algorithms currently control what the public evaluator emits
and when it completes. The stock checker has yet to replace that trust.

| Source directory | Live responsibility |
| --- | --- |
| `verified/runtime/engine/src/` | Public startup, shared publication, graph engine, protected reference, source and sort input validation, join index, row constraints |
| `verified/runtime/graph/src/` | Source syntax, symbol and term arena, graph compilation, demand propagation, and ordinary recursive closure |
| `verified/runtime/term/src/` | Term views, unification, occurs checks, ground inspection, and binding traversal. The node datatype is shared with the extracted checker. |
| `verified/runtime/answers/src/` | Join and equation answer jobs, transport, readback, and row assembly |
| `verified/runtime/agenda/src/` | Demand table and publication, delivery, join scheduling, and lifecycle obligations |
| `verified/runtime/sorts/src/` | Sort input encoding, projection, constraint checking, and sort-certificate search. The exact admissibility checker is extracted. |

The public query alternates graph and reference service. The reference
has its own epoch depth, normalization continuation, and constraint-checking
state. Both policies reuse the term arena and publish to one deduplicated
answer prefix. The protected reference replaces the completion-layer graph
builder and its specialized scheduling. Ordinary table and component closure
remain available to the graph policy.

The remaining boundary must connect source and plan evidence, derivation
and exact-family certificates, and completion evidence to public observations.
Finite reference coverage and completion need an exact Rust-to-Lean round
bridge and a proof of service through the public query. A policy's
`Complete` currently reaches the public result through the native wrapper and
the arena check. General honest completion remains open.

## Acceptance status

| Requirement | Status |
| --- | --- |
| M01 and ACASE01 | Lean reference bridge in place. General public Rust soundness, point completeness, symbolic coverage, honest completion, and termination preservation are open. |
| M02–M04, M06, M10–M12 | Single runnable Rust source entry with shared graph, term arena and table engine. Protected reference service and shared publication run through the public query. Their semantic and service proofs remain open. |
| M05 | The Rust public family currently holds rows. The common exact-family interface is open. |
| M20 | Two stock checker extractions and the reference and checker axiom audits build with Lake. Whole-query certificate correctness remains open. |
| Remaining modules, fragments and acceptance cases | No end-to-end implementation claim. |
