# Optimization implementation

The [specification](optimization_specification.md) defines the acceptance
criteria. The current audit covers the Lean language and reference evaluator.
The public Rust evaluator still needs an end-to-end proof.

## Executable verification boundary

The Rust certificate crate is the extraction unit. Its first operation,
`check_images`, checks a postordered witness that applies one substitution
to a batch of term templates. It uses the same term-node type as the runtime
and reads slices of nodes, bindings, and certificate entries. The checker
allocates nothing. Charon and Aeneas use their upstream pinned commits and
the extraction check compares the complete generated directory byte for byte. There are no
project-defined standard-library models, custom axioms, or generated-file
rewrites in this extraction.

The source denotation is in `lean/RwLog/Trusted/`. The pinned epoch-1 reference
and its fixed-sort bridge are in `lean/RwLog/Optimized/Epoch{Reference,Trace,Laws,Symbolic}.lean`.
`lean/AxiomAudit.lean` audits the reference theorems. The Rust image checker's
semantic theorem and its connection to query observations are open.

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
| `verified/runtime/sorts/src/` | Sort validation, projection, constraint checking, and sort-certificate search |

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
| M20 | One stock extraction and the reference axiom audit build with Lake. The certificate correctness audit remains open. |
| Remaining modules, fragments and acceptance cases | No end-to-end implementation claim. |
