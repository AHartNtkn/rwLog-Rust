# Optimization implementation

The [specification](optimization_specification.md) defines the acceptance
criteria. The extracted family gate satisfies the reference contract for accepted
typed sources under the stated capacity bounds. The native adapters and
remaining backend capabilities are tracked below.

## ACASE01 burn-down

- [x] Use stock pinned Charon and Aeneas with reproducible extraction.
- [x] Extract the actual gate's startup and service transitions and the
  protected cursor over the checked integer tape. Protected matching runs
  directly without runtime proof tapes.
- [x] Compose native leaves, fusion, and Cartesian traversal into finite
  protected rounds under the native capacity bounds.
- [x] Relate checked source structure and sort encoding to the fixed
  source interpretation, using the sort validator's actual success cases.
- [x] Extract public span readout and remove the eager native answer copy.
- [x] Require successful structural and sort checks to release a query.
  Check the native sort witness against the declarations taken from the
  accepted source tape. Inventory the remaining native startup adapters.
- [x] Prove finite and symbolic coverage, honest completion, and preservation
  of pinned reference termination on the live query path under arbitrary
  optimizer offers. Coverage holds after twice the protected credit threshold.
- [x] Check a shared family circuit against source subdemands and gate its
  early completion. A refused circuit leaves every advance credit available
  to the protected cursor.
- [x] Share compiled call bodies and compose exact families on a checked
  single join key. Use scoped unification for span-valued operands with
  a variable middle term.
- [x] Run indexed delta joins and deduplicate rows in recursive components and
  multi-key finite compositions over pairs of ground DAG handles. Verify finite
  derivations and closure before publishing tables through the family gate.
- [x] Evaluate compound ground guards using states computed from the checked
  tree automaton on the source DAG. Preserve first-match declarations and
  defaults, and reuse the same states in recursive table validation.
- [x] Check the spelling of the builtin disequality ID at startup. Decide
  ground disequalities by comparing the two canonical DAG handles.
- [x] Validate the canonical source term index and exact ground flags at
  startup. Accepted ground term handles identify their denotations uniquely.
- [x] Complete proven empty spans and tables without publishing an answer
  slot. Use exact empty operands to close conjunctions and compositions,
  including with recursive or unsupported siblings.
- [x] Compile span-valued circuit entries in a resumable shared DAG arena.
  Use the protected binding kernel for composition and intersection, and
  verify the generated endpoints and residual guards against the source.
- [x] Keep ground pairs and scoped DAG spans in the same resumable table
  checker. Verify symbolic sources and recursive delivery through calls,
  unions, and converse, including borrowed span readout and guarded
  membership. Converse shares the span's terms and residual guards.
- [x] Close recursive tables containing symbolic meets and compositions.
  Replay each required product with the shared unifier, checking the
  offered row or a refutation before accepting closure.
- [x] Carry projected symbolic endpoints through sequence demands and
  recursive calls. Check projection coverage in both join directions and
  prune constructor conflicts against the projected span.
- [x] Prune deeper constructor mismatches under ground and projected
  endpoints. Check a path to an incompatible pair one edge per credit.
- [x] Prune endpoint demands when a ground subterm fails a required sort
  or corresponding source and projected subterms have disjoint sorts.
  Replay the constructor path and scan the checked automaton one edge
  or state per credit.
- [x] Propagate sort constraints across both endpoints of a demand when
  their paths select a shared source subterm. Check both scoped paths
  before admitting the refutation.
- [x] Replay a seed with both endpoint restrictions. Compose projected
  rows and diagonal ground pairs in the same kernel, and close the seed
  when the combined bindings and guards are unsatisfiable.
- [ ] Propagate residual constraints through dependencies between
  distinct subterms.
- [x] Replay symbolic meet and sequence derivations for partial tables in
  the same checker used for finite closure. Share the replay arena across
  facts and use constructor buckets to select symbolic meet candidates.
- [x] Carry scoped rows through ground-restricted demands. Apply the endpoint
  restriction to the row relation and use the shared unifier to produce
  terms absent from the source when composing mixed rows.
- [x] Prune a symbolic seed under a ground endpoint restriction when its
  application shape or constructor cannot match the bound term.
- [x] Refute shared source terms in self-disequality guards, including
  hidden variables, before scheduling the span as a table seed.
- [x] Resume demand discovery, indexed delivery and table export across
  public advances. Resume fact, row, and closure checks over each late offer
  on the bound source before it can affect publication or completion.
- [x] Publish accepted derivations from a partial table while the protected
  cursor and symbolic compiler continue. Preserve earlier public slots when
  an exact family later settles the query.
- [x] Publish fresh root rows in multiple certified previews while one table
  is still saturating. Resume the same queue and fact indices after each
  preview.
- [x] Release derivation vectors after exact or partial table admission.
  Published tables retain the checked rows and demand index.
- [x] Store and export only reached finite-table demands. Validate their
  order and resolve closure dependencies by binary search in the checker.
- [x] Carry ground endpoint restrictions on table demands. Start a sequence
  from either side and open the other operand for observed middle keys.
- [x] Share one public advance budget across the native optimizer and the
  protected reference, with a retained reservation across calls.
- [x] Check family emptiness summaries during circuit validation so
  publication and empty-operand checks read one earlier summary.
- [x] Resume circuit admission under the graph reservation. Each slot checks
  one circuit entry, and the optimizer receives only its own granted slots.
- [x] Resume table validation across graph slots, including inside a join
  bucket and between closure dependencies.
- [x] Check ground membership through one family operation for finite tables,
  unary recurrences, first-order spans, and their compositions.
- [x] Match both endpoints of a symbolic span through one set of scoped
  bindings. Use the same matcher on generated joins, even when no source
  term fixes the middle column. Decide unary sort guards on bound source
  and generated terms using the checked tree automaton.
- [x] Decide disequality on compound terms after matching symbolic endpoints.
  Compare borrowed DAG views through the same slot bindings and fuel budget.
  Reject self-disequality even when its variable is absent from both endpoints.
- [x] Decide residual unary guards whose checked sort column is constant.
  Charge each column entry read against the membership budget.
- [x] Refute conjunctive sort requirements on the same residual argument
  when no checked automaton state satisfies them together.
- [x] Drop fused table rows when unification makes both operands of a
  residual disequality structurally equal. Use the same resumable DAG
  comparison as row replay and memoize node pairs across different
  sharing layouts before accepting the omission.
- [x] Project an explicitly sorted variable through different constructor
  contexts in a fused row. Use the checked automaton and check one node or
  guard per credit for each candidate state.
- [x] Check joint sort constraints over several explicitly sorted variables.
  Traverse their checked automaton states with a resumable depth-first search
  and abandon a partial assignment when a guard rules it out.
- [x] Project a sort guard through an application with one known child state.
  Check the other child's possible states before extending the assignment.
- [x] Discover variables inside compound sort guards while traversing the
  generated term DAG. Include their states in the same resumable joint
  search when no direct sort guard restricts them.
- [x] Refute a residual disequality when both operands reach the same checked
  singleton automaton state. Reuse the joint sort search and its cached states.
- [x] Replay omitted source leaves through the same resumable guard reducer
  used for fused rows, including leaves inside recursive demands.
- [x] Check single residual guards and continue automaton reduction when a
  join has bound every variable in the guard. Refute an omitted row using its
  computed ground states, with one arena node or guard per reduction credit.
- [x] Decide positive membership when the remaining guards are unary sorts
  on hidden variables. For each variable, find one inhabited automaton state
  that satisfies all its sort guards while preserving endpoint bindings.
- [x] Use the same per-slot state choice to evaluate compound sort guards and
  establish disequality when two operands reach different states.
- [x] Try alternative combinations of compatible states for hidden slots.
  Check each candidate against the shared guard evaluator within the caller's
  membership fuel, and leave unresolved results unknown.
- [x] Generate startup cardinality witnesses through a dependency worklist.
  Charge the indexed production traversal and bound coverage search by the
  ordered pairs that may fail its first candidate.
- [x] Share sort transition proposals across right states with identical
  membership columns. Charge active first-match lookups in transition
  validation and the first coverage attempt.
- [ ] Solve and project general mixed sort and disequality constraints.
- [x] Resume cardinality and emptiness observations across budgets on
  published family circuits. Count distinct pairs when checked column
  restrictions justify sums or products, and report unknown otherwise.
- [x] Materialize a checked family descriptor without copying its source
  terms, span guards, or table rows. Read finite table pairs by index.
- [x] Enumerate distinct pairs by rank across composite families with
  certified finite counts. Reuse count offsets and fixed-middle products.
- [ ] Extend exact family operations to additional symbolic formats and
  support restriction, projection and ground enumeration when a finite
  count is unavailable.

## Executable verification boundary

The stock extraction shares source, term and sort types between the gate,
the protected evaluator and the claim checkers in `RwlogCertificate`.
Stock extraction emits no external function templates. Typed startup uses
the native `Utf8Bytes` adapter. `NameBytesAt` records its only law,
returning the original spelling's exact UTF-8 bytes. The protected cursor
operates directly on the checked integer tape.

`SourceCertificate.check_source_sound` relates the typed query, relation
definitions and ordered sort declarations to the accepted tape. It covers
shadowed sort declarations. The gate's `start_source` proof ties the accepted
tape to the initialized cursor. `startup_checked_well_formed` connects the
extracted structural check, pending startup and release. The pending state
owns the encoded declarations and checks any submitted witness against them
before releasing the query. The admitted source retains the automaton and
membership columns from that accepted witness. `advance_publication` relates the public
prefix to actual protected step results. `advance_executes_native_run` lifts a
finite native prefix and its completion to the protected-only gate.
`DirectReference` proves finite readback through the actual guard cursor and
finite normalization, observation and restart of pinned rounds. The Cartesian
cursor preserves ordered coverage using the exact per-pair fusion result.
`finish_protected_prefix` proves the ordered sequence through a requested
depth or earlier pinned completion on actual extracted steps.
`checked_public_contract` relates successful extracted startup to all
successful protected-only service traces.
Its progress assumptions concern native arena, stack, depth and publication
capacity. `checked_family_contract` extends these results to the live
`query::Query` shell. It covers offers at every advance and uses the same
fixed interpretation for spans and family circuits.
`advance_budget` bounds the reserved graph slots and total charged slots
by the caller's budget. `FamilyCertificate.check_preserves` carries the
validated source prefix across circuit admission calls.
`Run.complete_after_reference` proves that any
successful sequence of advances that spends twice the reference plan's
credits reaches completion, with earlier completion allowed by a checked
family.
`FamilyCertificate.check_exact` proves that circuit composition preserves
the denotations of the checked source subdemands and that a family published
without an answer slot is empty. `TableCertificate.exact_pairs`
establishes recursive table exactness from the actual closure checker. It
uses the least fixed point for the upper inclusion and ordered derivations
for the lower inclusion. `GroundCertificate` ties the atomic guard decisions
to the trusted interpretation used by both checkers. `TableScan.checked_lookup`
proves that an accepted sparse table resolves exactly the stored demand keys.
`read_answer_decoded` checks the selected span's columns and guards. The
family readout exposes the circuit chosen by the gate without copying its nodes.
`public_contains_exact` relates definitive decisions on source-typed circuit
entries to their checked denotation. `public_root_contains` derives that typing
from the public trace and relates membership to the original query.
`FamilyCount.advance_exact` relates the resumable counts to the distinct
ground pairs denoted by each circuit and bounds work by the requested budget.
`FamilyViews.public_span` ties borrowed span endpoints and ordered guards
to the typed source. `FamilyViews.rows_enumerate` relates indexed table reads
to the table's exact relation.
`FamilyRankMeaning.cached_enumerates` proves that finite ranks enumerate
the family's distinct pairs. `FamilyRankRead.pair_at_exact` relates the
two native endpoint traversals to those ranks.

`lean/RwLog/Trusted/` defines the source denotation.
`lean/RwLog/Optimized/Epoch{Reference,Trace,Laws,Symbolic}.lean` contains the
pinned reference and its fixed-interpretation bridge. The Lean verification
build audits the exposed theorems.

## Live runtime inventory

`rwlog::start` checks the typed source and the ordered sort declarations.
The native source encoder interns terms by constructor and child handles.
The extracted source check validates the resulting shared DAG against the input,
checks a canonical descriptor order, and verifies ground flags against the DAG.
`Query::advance` runs the extracted gate with the protected lane enabled.
The live compiler uses an instruction-indexed demand map to identify active
dependencies and share compiled subexpressions. It composes singleton pairs,
source spans, and unary recurrence families through union, intersection, converse, calls,
and composition. Span-valued joins can compile without a fixed middle key.
A join retains both operand handles and any fixed key. The gate checks the instruction and
column evidence at each node before enabling publication and completion.
`AnswerFamily::contains` takes a ground term arena and a fuel budget.
It handles composite nodes, reuses the checked index to resolve ground terms,
and searches finite tables by canonical handle. The gate retains the checked
sort automaton, evaluates each ground source DAG node once, and indexes the
source guard decisions at startup. A false compound ground guard can certify
an empty span with variable endpoints. Ground DAG endpoints with accepted
guards supply singleton pairs.
Startup verifies the optional builtin `!=` ID against the original UTF-8
spelling. The guard cache decides ground disequality on canonical handles.
For symbolic spans, the checker matches both endpoints against borrowed DAG
views. Repeated variables must agree structurally. The same automaton decides
unary guards once their arguments are bound. Disequality reuses the binding
index and structural head comparison without substituting into new terms.
Exhausted fuel or a guard without a decision leaves membership undecided.
`AnswerFamily::cardinality` starts an observation with one circuit entry
per credit. It shares child counts, distinguishes infinite results, and only
adds counts for disjoint union operands. Counts for unsupported spans and
overlapping finite operands can remain unknown.
`AnswerFamily::materialize` returns a borrowed view of one circuit
descriptor. Span-valued circuit entries can borrow endpoints and guards
from a checked dynamic arena. Each compiler tick uses a graph credit, and
composition can construct terms absent from the source DAG. The
`checked_compiled_span` theorem relates the borrowed result to its source
subexpression. Checked tables use sorted source handles for ground rows and
borrow scoped row descriptors from an arena for symbolic rows.
Once the count is finite, `FamilyCount::pair_at` reads a rank under a work
budget. It uses child counts to select union branches and to split ranks
across fixed-middle products. Converse exchanges endpoint reads. A
successful read returns ground source handles without allocating rows.
`AnswerFamily::ground_pair` returns source handles for singletons and tables.
`AnswerFamily::source_node` reads their nodes from the checked source DAG.
When a conjunction or composition has a checked empty operand, the circuit
uses that operand as the certificate for an empty result. The optimizer can
skip the sibling demand.
For recursive ground-term demands and finite joins with multiple separator
keys, the native table scheduler processes new facts against consumer indexes
and shares rows across demanded components. Both native tables and certificate
entries scale with the number of reached demands. The native producer exports
entries ordered by instruction and both endpoint restrictions. The gate
checks that order and the closure of each observed middle-key demand.
The scheduler can start a sequence from the right when that endpoint is
bound or a finite seed is available there. A public-path
Rust regression checks that padding the program with 1,024 unused definitions
leaves the optimizer's charged graph work unchanged. The gate allocates slots
from one budget and retains the next reserved turn across calls. The native
optimizer resumes only with granted graph slots. The extracted checker uses
those reservations to resume admission of a pending offer. A table-check step
handles one fact, row, or closure obligation and can pause inside a matching
join bucket. A step can include binary probes. A span guard window takes one
indexed lookup regardless of its length.
While a root table is still saturating, the producer pauses to export a
preview with fresh rows and their supporting fact prefix. It offers the first
preview at 128 facts and requires at least twice the prior fact frontier for
another. Export copies one fact or visits one row per credit. When the
table cannot close, the final partial contains the fresh rows since the last
preview. Partial approval stops at the checked row checkpoint and establishes
source soundness from the supporting facts. The checker reproduces symbolic
meet and composition with the same scoped unifier used by the protected
lane. It checks the result against the offered DAG and drops its replay arena
and the supporting facts after admission. Exact table admission checks
products in the reached demands and discards the product witnesses with
the facts. The producer indexes both endpoints by constructor and probes
the smaller candidate group during a meet. Native snapshots pack reachable
canonical terms and guard windows while retaining span addresses. A
nonclosing table can offer a preview and let the circuit compiler try the
same query. The table remains available if that attempt cannot finish.
A sequence demand can restrict its inner operand to the projection of a
scoped row. The checked projection retains the row's variable scope and
guards. Constructor conflicts can close a branch at its source span.
The native producer compares each reached pair of DAG nodes at most once per
probe. Exact offers store the path to a constructor clash in a shared
buffer. The checker follows the path from the selected demand endpoint
and releases the witnesses after admission.
Sort refutations retain guard offsets. The checker resolves their sorts
on the demanded endpoints and verifies disjointness in the checked tree
automaton.
Join direction still favors ground restrictions and known finite seeds.
The public ledger records protected ranges and each family in service order.
Public answer positions use `u128`. Reference rows and family IDs retain
their existing native address type. When no graph work remains, the
protected reference can use the full budget.

| Crate under `verified/runtime/` | Unextracted code reachable from public startup or service |
| --- | --- |
| `engine` | `lib.rs` translates gate status and forwards readout. `optimization.rs` proposes family circuits for demanded instructions. `table.rs` opens restricted demands, deduplicates rows in ordered tables, and resumes delta delivery, replay, and certificate export. `source_tape.rs` interns spelling, proposes the integer tape, and releases the boxed source iteratively. `validation.rs` translates structural errors and proposes a sort witness using the pending startup's numeric declarations. |
| `certificate` | `source.rs` supplies the private UTF-8 adapter. The native table producer uses standard-library ordering for demand keys and reads the restricted seed's fusion tag in `table.rs` to keep readback writes contiguous. The extracted checker validates key order and closure independently. |
| `graph` | `source.rs` defines the typed interface. The structural checker and its stack operations are extracted through the live gate. |
| `sorts` | `tree_cardinality_synth.rs` proposes cardinality witnesses. Native setup calls helpers in `sort_mutual_automata.rs`, `sort_regular_automata.rs`, `tree_automata.rs` and `tree_cardinality.rs` outside the extracted checker roots. |

The live native trait implementations are `DefinitionNames` for
`SourceNames`, `ValidationMap` for `HashMap`, and `ConstructorSet` for
`BTreeSet` in `engine/src/validation.rs`.
`certificate/src/source.rs` implements the private `NameBytes` adapter
in `Utf8Bytes` with `String::as_bytes` and no ownership conversion.
The native facade also performs symbol lookup and error conversion.

The protected cursor publishes raw constrained rows, including repeated
derivations. Symbolic constraint reduction, deduplication and early
completion for additional families remain open.
