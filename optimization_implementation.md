# Optimization implementation

The [specification](optimization_specification.md) defines the acceptance
criteria. The current audit covers the Lean language and reference evaluator.
The public Rust evaluator still needs an end-to-end proof.

## Executable verification boundary

Two non-overlapping Rust checking units use stock extraction. The certificate
crate checks arena suffixes, shared substitutions and witnesses for row
subsumption, intersection and composition. It reads slices and allocates
nothing. Lean's `RwLogVerified.Images.check_images_spec` proves that every
accepted image denotes the same substitution applied to its template, given
the arena's term interpretation. The row and arena checks still need their
semantic proofs and public observation integration.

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
| `verified/runtime/engine/src/` | Public startup and observations, source and sort validation, engine, join index, row constraints |
| `verified/runtime/graph/src/` | Source syntax, symbol and term arena, graph compilation, demand propagation, and completion layers |
| `verified/runtime/term/src/` | Term views, unification, occurs checks, ground inspection, and binding traversal. The node datatype is shared with the extracted checker. |
| `verified/runtime/answers/src/` | Join and equation answer jobs, transport, readback, and row assembly |
| `verified/runtime/agenda/src/` | Demand table and publication, delivery, join scheduling, and lifecycle obligations |
| `verified/runtime/sorts/src/` | Sort input encoding, projection, constraint checking, and sort-certificate search. The exact admissibility checker is extracted. |

The stock boundary will check source and plan evidence, derivations,
exact-family certificates, and completion evidence before those results
affect public observations. Rust's indexes, caches, planning and speculative
work can produce proposals. A protected reference execution within the single
query interface supplies the completeness and termination-preservation path
from reference execution. Its service, emitted spans and completion must be
proved for that public interface. Capacity and failed validation are distinct
from a completion certificate.

## Acceptance status

| Requirement | Status |
| --- | --- |
| M01 and ACASE01 | Lean reference bridge in place. General public Rust soundness, point completeness, symbolic coverage, honest completion, and termination preservation are open. |
| M02–M04, M06, M10–M12 | Single runnable Rust source entry with shared graph, term arena and table engine. Certificate-checked observations and protected service remain open. |
| M05 | The Rust public family currently holds rows. The common exact-family interface is open. |
| M20 | Two stock checker extractions and the reference and checker axiom audits build with Lake. Whole-query certificate correctness remains open. |
| Remaining modules, fragments and acceptance cases | No end-to-end implementation claim. |
