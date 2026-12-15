# Optimization implementation

The [specification](optimization_specification.md) defines the required runtime
and acceptance criteria. The public runtime retains one checked query entry and
the protected evaluator. The relational unit lowers reached expressions into multi-variable regions
and evaluates mixed finite and symbolic factors over shared ports.
The extracted driver can close a factor graph or a finite recursive
relation while protected evaluation is still pending.

**Verified** means the whole row has a checked theorem and a production path
within the specified domain. **Partial** records retained executable evidence
and a remaining requirement. **Open** means the required production capability
is missing. Specialized cases require the specified algorithm, parameterized
source encoding and mixed subdemand execution in §12.

## Required modules

| ID | Status | Running implementation and checked evidence | Remaining requirement |
| --- | --- | --- | --- |
| M01 | Verified | The extracted protected gate uses a checked typed source tape and fixed sort interpretation. `checked_public_contract` proves denotational equality, finite coverage and exact completed reports for its successful traces under the UTF-8 and capacity premises. [PublicContract](verified/lean/RwLogVerified/DirectReference/PublicContract.lean) | The combined driver preserves this contract under the service premises below. |
| M02 | Partial | The public source entry reads retained spans and a borrowed exact family. [Driver receipts](verified/lean/RwLogVerified/FactorPublic.lean) connect publication offsets to entry selection. The protected gate proves exact readback and relates status to its native steps. [Gate](verified/lean/RwLogVerified/Gate.lean), [Readout](verified/lean/RwLogVerified/DirectReference/Readout.lean) | Extend operational readout to the remaining family formats and prove total service of general region demands. |
| M03 | Partial | The protected evaluator and scoped products share one finite-term unifier. [FamilyCandidate](verified/lean/RwLogVerified/FamilyCandidate.lean) proves that the selected join candidate reaches most-general bindings or a contradiction given typed initial equations, prepared ports and space. [Term kernel](verified/runtime/term/src/direct.rs), [DirectTerm](verified/lean/RwLogVerified/DirectTerm) | Prove the complete import and projection invariants, trail and compact matching costs. Cover ACASE03–04 and ACASE25. |
| M04 | Partial | Reserved graph slots lower reached conjunctions into shared variable scopes, record existential separators, preserve choice and recursive call edges, and map converse by swapping the two visible arguments. The source-scope mathematics is in `Graph.compileWith_holds`. [Relational lowering](verified/runtime/relational/src/planner.rs), [Lowering effects](verified/lean/RwLogVerified/RelationalRegion.lean), [Graph semantics](lean/RwLog/Optimized/Graph.lean) | Prove exact normalization and interface restrictions on the extracted planner. Add alpha-normalized demand keys and checked goal e-class merges, and execute graph-backed answers in ACASE05 and ACASE31. |
| M09 | Partial | [Generic join](verified/runtime/relational/src/join.rs) probes the smallest incident domain, filters through every factor and caches extensions by ordered prefix IDs. [Variable domains](verified/lean/RwLogVerified/RelationalFrontier.lean), [separator keys](verified/lean/RwLogVerified/RelationalKey.lean), [projection](verified/lean/RwLogVerified/RelationalColumns.lean) | Prove complete enumeration and projection for whole regions, connect them to publication, and cover symbolic restrictions, semijoins, join ordering and mixed costs. |
| M08 | Open | The protected unifier can refute impossible finite-term equations in its own scope. [DirectTerm](verified/lean/RwLogVerified/DirectTerm) | Produce premise-complete explanations keyed by scope and snapshot. Generalize and replay them as watched exclusions on active demands, with subsumption, backjumping and restarts that preserve progress. Establish ACASE14–15 and ACASE45 end to end. |
| M05 | Partial | [Mixed demands](verified/runtime/relational/src/product.rs) join finite factors with unions of [scoped spans](verified/runtime/family/src/lib.rs) through shared region variables. The driver also publishes [immutable family cells](verified/runtime/driver/src/family.rs) with [checked algebra](verified/lean/RwLogVerified/FactorAlgebra.lean) and direct point restriction. [Readout](verified/lean/RwLogVerified/DirectReference/Readout.lean) | Supply one checked family interface for spans, products, circuits, automata, equality-linked grammars, closure summaries and transducers. Add registry, exact conversions and supported observations across mixed subdemands. Cover ACASE02 and ACASE06–09. |
| M13 | Partial | The checked source-sort automaton models constructor cases and defaults in the open signature. [GroundAutomaton](verified/lean/RwLogVerified/GroundAutomaton.lean), [SortRegularAutomata](verified/lean/RwLogVerified/SortCertificate/SortRegularAutomata.lean) | Compile recognized source subdemands to exact regular relation and transducer families. Expose direct automata operations and all required F06 evaluations, preimages and equivalence checks with alphabet and domain proofs. Cover ACASE08–09 and ACASE18. |
| M14 | Partial | [Dense indexed relations](verified/runtime/driver/src/closure.rs) compute finite closure on the checked ground DAG. The protected gate checks source-sort admissibility. [SortDecision](verified/lean/RwLogVerified/SortCertificate/SortDecision.lean) | Implement sparse, dense and circuit operations over certified finite domains or quotients, joint finite inference and compact graph closure. Ship a complete finite SAT/Horn path and verify its model and refutation transfer. Cover ACASE16 and ACASE19. |
| M15 | Open | The protected cursor unfolds the pinned source rounds and has a finite-observation theorem. [PublicContract](verified/lean/RwLogVerified/DirectReference/PublicContract.lean) | Integrate exact regular and arithmetic accelerators with boundary restrictions and transfer to adjacent demands. Check both inclusions and completion for admitted summaries. Cover ACASE20. |
| M06 | Partial | The checked sort automaton and disequality decisions feed finite patterns. [Pattern admission](verified/lean/RwLogVerified/RelationalPattern.lean) relates the admitted tuple or empty decision to the source. Protected fusion retains residual constraints. [Gate](verified/lean/RwLogVerified/Gate.lean), [GroundAutomaton](verified/lean/RwLogVerified/GroundAutomaton.lean), [CrossPair](verified/lean/RwLogVerified/DirectReference/CrossPair.lean) | Prove the dynamic DAG and sort state invariants needed to discharge every graph reduction. Complete folded and finite internal domains, exact solved-span projection, normalization and exception-aware inclusion with the §5.5 bound. Cover ACASE04, ACASE07 and ACASE24. |
| M07 | Open | Startup checks the canonical source DAG and ground flags. [SourceIndex](verified/lean/RwLogVerified/SourceIndex.lean) | Propagate shared relational upper and lower summaries using watched monotone updates. Add size, arithmetic and certified dependency reasoning, and prove that the summaries used to close a demand give exact completion. Cover ACASE07–08 and ACASE20. |
| M10 | Partial | [Finite components](verified/lean/RwLogVerified/ComponentRetention.lean) expand bound keys once and replay earlier and later facts to each continuation, including nonlinear joins. [Region demands](verified/runtime/relational/src/demand.rs) memoize projected finite rows per reached call body. Each variable demand specializes on its incident factor prefixes, with a separate read position for each activation. | Extend region keys with normalized restrictions and prove variant, converse, subsumptive and equivalent lookup. Carry answer, upper and support deltas, exact producer replay, derivation budgets and memoized unfolding. Close independent demand SCCs within a larger open query. Cover ACASE10–13 and ACASE42–44. |
| M11 | Partial | The extracted gate services a protected cursor and accounts for reservations of available graph slots. `checked_public_budget_contract` bounds required reference service across arbitrary available graph slots. [Gate](verified/lean/RwLogVerified/Gate.lean), [Portfolio](verified/lean/RwLogVerified/Portfolio.lean) | Put all required work on one resumable obligation graph with validated snapshot continuations. Prove bounded physical actions, fairness for persistent graph obligations, direction-symmetric service and supported policy portfolios. Credit bounds also need actual index, replay and export costs. Cover ACASE10–12, ACASE15 and ACASE46–48. |
| M12 | Open | Startup validates the indexed source tape against typed syntax and resolves checked calls. [SourceCertificate](verified/lean/RwLogVerified/SourceCertificate.lean) | Produce executable residual definitions for all F11 transformations, including certified saturation, unfold/fold, polyvariance, tupling and deforestation. Establish bounded online specialization and verified migration or replay of active dependents. Cover ACASE17–18, ACASE34–35 and ACASE50. |
| M16 | Open | The protected matcher preserves scoped variable identity. [DirectTerm](verified/lean/RwLogVerified/DirectTerm) | Implement a shared program choice across examples, reuse keyed by relevant environment observations, packed provenance of every accepted syntax witness, and refinement when examples arrive. Prove and run ACASE21–23 and ACASE32. |
| M17 | Open | The protected cursor keeps its suspended state across advances. [Protected machine](verified/runtime/certificate/src/machine.rs) | Reclaim and compact live table, delta and task state using explicit dependency lifetimes. Verify recoverable late reads, reconstruction, backpressure and peak live storage under ACASE26. |
| M18 | Partial | The serial Rust path uses native arrays for term DAGs and protected scope state. The extracted protected gate has a source refinement proof and documented boundary. [Term kernel](verified/runtime/term/src/direct.rs), [PublicContract](verified/lean/RwLogVerified/DirectReference/PublicContract.lean) | Implement and verify the worker ownership, publication and completion protocol for parallel execution. Integrate compact bitset and batched kernels and prove interleaving, capacity and overflow discipline across the actual boundary. Cover ACASE27 and ACASE33. |
| M19 | Open | The accepted source tape belongs to its running protected query. [Gate](verified/runtime/certificate/src/gate.rs) | Persist checked artifacts using equality-checked semantic identities. Implement snapshot revisions, transitive invalidation and incremental changes including deletion of cyclic support. Cover ACASE22, ACASE28–29 and ACASE36. |
| M20 | Partial | Pinned stock extraction checks protected startup, service and readout against the source denotation. The public proof accounts for the byte-view law and explicit capacity bounds. The Lean audit checks exported theorems. [PublicContract](verified/lean/RwLogVerified/DirectReference/PublicContract.lean), [Axiom audit](verified/lean/RwLogVerified.lean) | Extend these contracts and the audit to all integrated capabilities. Derive §11.1 operation and saturation bounds from physical indexes, scheduler, storage and certificate costs. Close the remaining manifest-wide obligations in ACASE01, ACASE33 and ACASE49. |
| M21 | Open | Canonical DAG nodes share identical subterms in the checked source tape. [SourceCertificate](verified/lean/RwLogVerified/SourceCertificate.lean) | Add the linear straight-line context representation with direct compressed equality, navigation and unary residual matching. Prove costs in grammar size and separate output forcing. Cover ACASE25. |
| M22 | Open | Startup validates the integer tape and sort facts available to future graph analysis. [Gate](verified/lean/RwLogVerified/Gate.lean) | Infer and consume certificates for functionality, relevance and conditional independence in active graph plans. Implement observation-algebra specialization, combined propagators and update equations with checked semantics. Cover ACASE23 and ACASE34–36. |

## Required fragments

| ID | Status | Running implementation and checked evidence | Remaining requirement |
| --- | --- | --- | --- |
| F01 | Partial | The extracted finite-term unifier has scope, termination and most-general-solution evidence. The checked source-sort automaton and protected residual guard readback preserve source interpretation. [DirectTerm](verified/lean/RwLogVerified/DirectTerm), [GroundAutomaton](verified/lean/RwLogVerified/GroundAutomaton.lean), [Readout](verified/lean/RwLogVerified/DirectReference/Readout.lean) | Integrate exact solved-span restriction and projection, normalized disequality, sort inclusion and exception-aware inclusion under §5.5. Establish compact operation costs and the single-exception-path bound. |
| F02 | Partial | [Finite membership](verified/lean/RwLogVerified/ComponentRead.lean) checks represented DAG pairs by direct address after closure. [Gate](verified/runtime/certificate/src/gate.rs) | Implement exact operations over indexed sparse, dense bitset and certified circuit formats with stated finite-domain or quotient evidence. Add cyclic multiway joins, a complete finite SAT/Horn solver, and ordered finite-slice enumeration with a checked frontier or total membership. |
| F03 | Partial | The checked sort automaton interprets source constructors, ordered cases and residual open-signature cases. [SortRegularAutomata](verified/lean/RwLogVerified/SortCertificate/SortRegularAutomata.lean), [GroundAutomaton](verified/lean/RwLogVerified/GroundAutomaton.lean) | Expose regular answer families, exact source encoding, direct Boolean and constructor operations, inverse restrictions, and aligned word-tuple composition and projection. Automatically compile recursive language families and refute the required infinite disjoint case using the automata path. |
| F04 | Open | Protected spans retain repeated variable identity and residual guards. [CrossPair](verified/lean/RwLogVerified/DirectReference/CrossPair.lean) | Deliver a common equality-linked constructor/choice grammar backend with exact restriction, union, quantified projection, membership, emptiness and fair enumeration. Prove compact mixed operation paths with F01–F03, including shared versus independent variable and joint-example families. |
| F05 | Partial | [Requested keys](verified/lean/RwLogVerified/DemandExhausted.lean) reach closure for ground recursion and selected bounded constructor demands. [Exact root](verified/lean/RwLogVerified/ComponentContract.lean) | Generalize to finite-height symbolic keys, per-component quiescence and deletion of support. |
| F06 | Open | The typed source supports ordinary relational composition. [SourceCertificate](verified/lean/RwLogVerified/SourceCertificate.lean) | Integrate all three specified transducer classes with exact source recognition and domain validation. Implement direct evaluation, pipelines, regular preimages and the class-specific equivalence algorithms. Exercise nontrivial source families for each through mixed subdemands. |
| F07 | Open | The protected lane interprets terms according to the checked source. [PublicContract](verified/lean/RwLogVerified/DirectReference/PublicContract.lean) | Implement checked numeral decoding and Presburger satisfiability, conjunction, projection and implication. Cover constant increments and boundary restrictions, symbolic congruence conflicts and propagation into neighboring joins with arithmetic costs. |
| F08 | Open | The source DAG shares identical subterms and the term kernel works over scoped handles. [Term arena](verified/runtime/term/src/arena.rs), [DirectTerm views](verified/lean/RwLogVerified/DirectTerm/Views.lean) | Implement linear straight-line context grammars and direct grammar-size equality and navigation. Verify exponential-depth unary prefix and residual operations and separately account for output expansion. |
| F09 | Open | Protected scopes distinguish a shared variable from independent variables. [DirectTerm](verified/lean/RwLogVerified/DirectTerm) | Implement joint example specialization with one program variable, reusable complete observation keys, packed all-syntax provenance, refinement and enumeration. Verify the finite candidate and total evaluation conditions, and preserve general symbolic progress. |
| F10 | Open | The protected unifier rejects inconsistent equations in its current scope. [DirectTerm](verified/lean/RwLogVerified/DirectTerm) | Produce explanations with exact premises and snapshot identities, generalize partial-assignment exclusions, watch and subsume clauses, and prove active replay, backjump and restart behavior. Demonstrate invalidation when a required premise is withdrawn. |
| F11 | Open | The source gate checks tape correspondence and resolution for the original definitions. [SourceCertificate](verified/lean/RwLogVerified/SourceCertificate.lean) | Implement every named transformation with executable residual definitions, exact scope and equivalence, conservative introductions, bounded specialization and dependent migration or replay. Supply a nontrivial parameterized production family per transformation. |
| F12 | Open | The source gate checks call resolution in one accepted source. [SourceCertificate](verified/lean/RwLogVerified/SourceCertificate.lean) | Attach semantic dependency certificates and use them to simplify queries, select separators and generate propagators. Implement immutable revision identities and verified recomputation or decremental maintenance for edits, including seed deletion from cycles. |

## Live runtime and verification boundary

The native `rwlog::start` facade proposes an integer tape for the ordered
typed source. The extracted gate checks structural well-formedness, tape
correspondence, canonical term ordering and ground flags. Pending startup
owns the sort declarations read from that tape. It releases the query after
the Rust sort-witness checker accepts those declarations, or after the gate
determines that the declaration list is empty.

### Recursive demands

The [dispatcher](verified/runtime/driver/src/select.rs) scans the checked
tape once at startup, including unused definitions. A self or forward call
can select the component. All spans must be unguarded. The component accepts
ground points with arbitrary relational operators. It also admits identity
and unary constructor steps when sequences end in a supported span and the
root has a finite bound. [Selection](verified/lean/RwLogVerified/ComponentDispatch.lean)
checks the address and queue arithmetic. A forward edge can occur on an
acyclic input too.

For the constructor fragment, a meet needs a bound on either operand.
A union or sequence needs bounds on both. Converse preserves a bound and
a call can inherit a previously established body bound. A constructor
step can have infinitely many outputs overall. For a specific output
in the source DAG, its input is a subterm of that output.
[Demand semantics](verified/lean/RwLogVerified/DemandSemantics.lean)
uses this inverse property to prove that the finite search loses no
witness for a selected root.

The [agenda](verified/runtime/driver/src/demand.rs) enumerates endpoint pairs
at the root. Each producer key consists of an instruction and two bound
handles. The first request expands its rule. A meet shares both handles,
a converse exchanges them and a call forwards them to its body. A sequence
tries one middle handle per expansion. Joins consult a direct right span
first when available. A successful first premise requests the second one
with the same middle handle. This also works when both premises read
the same recursive relation.

The [table](verified/runtime/driver/src/closure.rs) marks a fact once and
wakes its subscribers one at a time. Later consumers read that fact directly.
[Replay](verified/lean/RwLogVerified/ComponentRetention.lean) covers independent
arrival times and distinct continuation identities.
[Live.delivery_exact](verified/lean/RwLogVerified/LiveReplay.lean) identifies
the successful deliveries of each subscriber with the source expression
on its requested pair. This includes requests to infinite producers.
The proof makes no assumption that the requested fact already exists.
At queue exhaustion,
[Live.finite_requests](verified/lean/RwLogVerified/RuntimeExamples.lean)
establishes closure for requested keys and coverage of every root pair.
[Component.Started.exact](verified/lean/RwLogVerified/ComponentContract.lean)
identifies the root with the trusted least fixed point. Unrequested internal
cells can be absent. The closed table appends one borrowed relation, even
when empty. Previous protected rows retain their indices.

Let N count instructions and let W count DAG handles plus one, so the empty
term universe still permits service. The component allocates C = N W²
direct-address slots and bits. The selector checks that 32 C W fits in a
native word. Each paid slot allocates one cell or processes one agenda job.
[Live.finite_termination](verified/lean/RwLogVerified/RuntimeService.lean)
proves execution for every list of budgets and exact completion by
L = C + 24 C W positive requests. Zero grants may occur anywhere.
This needs room for L handles and for protected execution through that
finite prefix. No inner-cursor success premise is required.

[Live.reached_work and Live.finite_space](verified/lean/RwLogVerified/RuntimeSpace.lean)
bound each public prefix. With A allocated cells, D distinct requested
keys and B discovered facts, the charge k is at most A + 2 W² + 16 W D + B.
Live mutable vector entries are at most N + 2 + 11 k. This includes
consumed jobs, listeners, slots, bits, protected working storage and
published handles. Startup, immutable input, output traversal, allocator
slack, reallocations and the physical cost of a protected step fall
outside these counts.

[Public measurements](verified/runtime/engine/tests/relational_work.rs)
alternate budgets of 1 and 4,096. Entries below count charged slots.

| Workload | Previous | Demand queue |
| --- | ---: | ---: |
| Empty mutual cycle | 6 | 11 |
| Seeded loop | 360 | 139 |
| Converse and intersection | 3,600 | 632 |
| Nonlinear cycle of length 2 | 936 | 364 |
| Nonlinear cycle of length 4 | 7,800 | 1,639 |
| Nonlinear cycle of length 8 | 89,100 | 9,141 |

With grants of 32, the unrestricted constructor producer reached depths
1, 2, 4 and 8 after 230, 550, 2,118 and 13,734 charged slots. These counts
include repeated prefix emissions. [Live.producer_prefix](verified/lean/RwLogVerified/LiveDemand.lean)
gives coverage at any finite depth on successful runs with room for the
corresponding prefix. For the two point demands, [Live.demand_public](verified/lean/RwLogVerified/LiveDemand.lean)
proves a deadline at every positive depth under the checked tape layout
and capacity conditions. Both finish with the protected cursor still pending.

At depth 16 the constructor producer used 7,129 slots for a singleton
and 7,508 for a conflict. Two consumers with opposite operand orders and
a converse used 12,883 slots together. The queue still retains retired jobs
and allocates all C cells. The finite component drains one queue per query.
Separate publication for independently quiescent subcomponents of an
unbounded root, sparse storage and symbolic region subscriptions remain open.

### General regions and products

The [extracted driver](verified/runtime/driver/src/lib.rs) owns the
[family graph](verified/runtime/driver/src/family.rs) and the inner cursor.
The cursor advances the protected gate and grants its reserved slots to
the relational executor. Every successful public trace projects to a
protected trace with the same charge. While the family graph is under
construction the driver limits each positive call to one slot and performs
at most one constant-size family operation alongside that slot.

Each postorder instruction has one immutable result. Earlier cells can
feed several parents. A product layer shares a tail across constructor
choices. A point restriction peels one application per paid slot, retaining
only its current position and the original endpoints. The checked input
ensures ground handles are canonical. Forward references, recursive cycles
and unsupported operators can yield an open cell. Only an exact root can
close the public query early. This pass scans the tape up to the root,
including preceding declarations. Its cost depends on that prefix.

[Public observations](verified/lean/RwLogVerified/FactorPublic.lean) cover
every successful trace under the protected capacity assumptions.
[Progress](verified/lean/RwLogVerified/FactorProgress.lean) proves the full
`PublicContract` for both charged work and positive caller grants. Only trace existence
depends on `CursorTotal`. This requires
the inner cursor to return successfully for a single slot from every
reachable unfinished state. The additional family computation is proved
total given room for one cell. The general region executor still needs a
derivation of single-slot totality from physical capacity bounds.

The protected cursor executes the pinned reference rounds over the checked
integer tape with dense local bindings. Its work includes scoped term
matching, residual guard readback and traversal of the pinned expression.
The driver retains every protected row at its original index. It places a
nonempty exact family immediately after those rows and freezes the range.
The denotation is their union. An exact empty cell adds no answer. Multiple
derivations can yield repeated spans.

The gate reserves graph service while the relational unit has work.
A credit lowers one reached source instruction or advances one demand. Conjunction and composition map into a region with a single
shared variable scope. Each composition allocates one private middle slot.
Choices keep their alternative regions and calls reuse the region reserved
for their checked definition. The planner indexes factors by variable
incidence. [Relational lowering](verified/runtime/relational/src/planner.rs)

After lowering, the [demand table](verified/runtime/relational/src/demand.rs)
stores finite tuples by trie key and scoped spans by local DAG. Ground
factors restrict the same ports used by symbolic factors. For a mixed
region the [join layout](verified/runtime/relational/src/product.rs)
keeps the finite port assignment and adds one private selector per union
containing a symbolic alternative. It charges the selected product to
the same demand. A sealed child can supply either representation to a
parent. Active recursion still prevents sealing a dependent table.

The [product unit](verified/runtime/family/src/lib.rs) allocates one
variable per region port and a fresh import memo per factor. Repeated
source handles inside one factor share the same node. Matching uses
the [existing finite-term solver](verified/runtime/term/src/direct.rs).
Projection follows binding links, interns applications by their child
handles and evaluates the checked sort automaton bottom up. Unresolved
guards share the output DAG with the columns. [Port restrictions](verified/runtime/relational/src/restriction.rs)
propagate mandatory finite assignments through shared subterms before
selector insertion. [Admission](verified/lean/RwLogVerified/RelationalAdmission.lean)
preserves matching alternatives under valid domains. General selectors can
still enumerate a Cartesian product when no restriction propagates.

At each variable the join indexes a demand by its slot and the current
trie prefixes of all incident factors in incidence order. Each probe tests
one candidate from the smallest domain. A successful candidate retains
the vector of child prefixes for reuse. Backtracking restores just the
incident prefixes. The output trie indexes the entire projected tuple.
A slot can touch all incident factors, so the slot bound alone does not
bound physical work independently of the query width.

The extracted planner uses an arena radix index for reached source
positions and an arena queue with a free list for its frontier. The
relational extraction owns these types and reads fixed-width numeric
records from the gate, which owns the source, terms, and sort automaton.
The radix proof counts concrete lookup and insertion loop steps, bounded
by the key width. The queue proof gives exact FIFO appends and pops and
proves when a push reuses an existing slot. The budget proof bounds the
combined lowering and demand trace by the graph slots granted by the gate.
[RelationalGrant](verified/lean/RwLogVerified/RelationalGrant.lean) proves
the converse for any concrete graph trace long enough to spend the grant.
The extracted driver executes its prefix and preserves the remaining work
and probe counts. [Radix](verified/lean/RwLogVerified/RelationalIndex.lean), [FIFO](verified/lean/RwLogVerified/RelationalQueue.lean), [Graph budget](verified/lean/RwLogVerified/RelationalAdvance.lean)
The exact family graph and closed finite relations publish via the driver. An idle general join or
a partially filled table cannot trigger public completion.

| Retained path | Checked evidence |
| --- | --- |
| Typed startup and fixed source interpretation | `SourceCertificate.check_source_sound` and `Gate.startup_checked_well_formed` connect structure, the integer tape and admitted ordered sorts. [SourceCertificate](verified/lean/RwLogVerified/SourceCertificate.lean), [Gate](verified/lean/RwLogVerified/Gate.lean) |
| Native sort model | The source-sort witness checker validates native proposals. The exact open-signature model includes the default constructor behavior. [SortWellFormedNative](verified/lean/RwLogVerified/SortCertificate/SortWellFormedNative.lean), [GroundAutomaton](verified/lean/RwLogVerified/GroundAutomaton.lean) |
| Scoped execution | [FamilyScope](verified/lean/RwLogVerified/FamilyScope.lean) covers dense port allocation and scope reset. [RegionArena](verified/lean/RwLogVerified/RegionArena.lean) and [RegionSolve](verified/lean/RwLogVerified/RegionSolve.lean) connect arena growth and decisions to the extracted unifier. [FamilyGuards](verified/lean/RwLogVerified/FamilyGuards.lean) proves the meaning of decisive guard reductions under interning, typing and state cache invariants. The import and projection traversals still need to establish these invariants. |
| Selected product | [FamilyProjection](verified/lean/RwLogVerified/FamilyProjection.lean) proves that the solver’s substitution represents exactly the projected tuples satisfying the imported equations and guards. [FamilyReadback](verified/lean/RwLogVerified/FamilyReadback.lean) proves ordered column readback with a populated memo. [FamilyGuardStep](verified/lean/RwLogVerified/FamilyGuardStep.lean) proves that each successful guard step preserves the full conjunction for every valuation, or rejects all valuations. |
| Graph table writes | [FamilyTick](verified/lean/RwLogVerified/FamilyTick.lean) connects matching, rejection and insertion to the extracted demand stack. Given an active candidate with exhausted projection and space, a one-slot graph grant in `Cursor.advance` appends its span and preserves every other table. General region writes remain internal until exact projection and exhaustion are established. |
| Protected execution and readback | `Gate.advance_publication` relates the returned range to native step emissions. `checked_public_contract` gives equality with the pinned reference, pointwise and derivation-indexed coverage, honest completion and preservation of pinned termination for successful protected traces under its stated premises. [Gate](verified/lean/RwLogVerified/Gate.lean), [PublicContract](verified/lean/RwLogVerified/DirectReference/PublicContract.lean) |
| Protected reservation and extraction | `Portfolio.reference_reservation` bounds reserved reference service. Stock pinned Charon and Aeneas generate Lean for the executable gate, cursor, term operations and sort checks. `checked_public_budget_contract` transports ACASE01 to every trace measured in total spent slots. The Lean audit states their axioms. [Portfolio](verified/lean/RwLogVerified/Portfolio.lean), [extraction script](verified/extract-runtime.sh), [axiom audit](verified/lean/RwLogVerified.lean) |

The native code reachable from the public entry points has these roles.

| Native code | Runtime boundary |
| --- | --- |
| [engine/src/lib.rs](verified/runtime/engine/src/lib.rs) | Owns the extracted query and strings. Adapts typed source, numeric answer indices, borrowed term access, status tags and counters. The extracted driver selects the status, range and answer variant. |
| [engine/src/ports.rs](verified/runtime/engine/src/ports.rs) | The `Index`, `Arena`, `Sorts` and `Product` implementations forward to the extracted radix, term system, checked automaton and product methods. The seven [gate entries](verified/runtime/certificate/src/system.rs) expose the shared system operations to stock extraction. The literal [Lean bindings](verified/lean/RwLogVerified/FamilyPorts.lean) must agree with the native adapters. |
| [engine/src/source_tape.rs](verified/runtime/engine/src/source_tape.rs) | Proposes the integer tape, symbol and term indexes, and sort declaration records. Startup checks the proposal against the typed source. |
| [engine/src/validation.rs](verified/runtime/engine/src/validation.rs) | Implements `DefinitionNames` through the native name set and generates the untrusted sort witness. Extracted startup checks the witness against the accepted declarations. |
| `Protected for PlanTape` and `Relational<PlanTape> for Execution` in [engine/src/lib.rs](verified/runtime/engine/src/lib.rs) | Native bindings project root and grant fields and forward calls to the two extracted units. Their literal bindings in `CombinedService` must agree with these methods. |
| `family::Source`, `closure::Extent` and `Counters` for `PlanTape` in [engine/src/lib.rs](verified/runtime/engine/src/lib.rs) | Forward checked records, instruction count, terms, ground flags and protected spent and range fields. [Component.extent](verified/lean/RwLogVerified/ComponentBase.lean) projects the instruction length. [FactorDriver](verified/lean/RwLogVerified/FactorDriver.lean) instantiates these ports. |
| `PlanTape` in [engine/src/lib.rs](verified/runtime/engine/src/lib.rs) | Borrows the checked terms and guards, forwards numeric records and maps the extracted ground seed decision to the pattern availability flag. [Reader bindings](verified/lean/RwLogVerified/RelationalSource.lean) describe these cross-unit calls. |
| [certificate/src/source.rs](verified/runtime/certificate/src/source.rs) | Implements `Utf8Bytes` with `String::as_bytes`. The `NameBytesAt` law requires the exact UTF-8 bytes of each original source name. |
| [certificate/src/gate.rs](verified/runtime/certificate/src/gate.rs) | Native entry adapter `Query::start` calls the extracted generic startup with `Utf8Bytes`. Accessors borrow the admitted tape and the protected gate. |

The public contract states arena, stack, depth and publication capacity
premises. Full graph normalization, totality and physical work bounds for
the general indexed join remain open.

## Acceptance cases

These rows track [§12 of the specification](optimization_specification.md#12-acceptance-cases).

| Case | Status | Checked evidence and remaining work |
| --- | --- | --- |
| ACASE01 | Verified | `DirectReference.checked_public_contract` proves equality, pointwise and derivation-indexed coverage, honest completion and preservation of pinned reference termination for the extracted protected path under the UTF-8 and capacity premises. `checked_public_budget_contract` gives the same guarantees over actual spent slots under arbitrary graph availability. [Live.checked_start](verified/lean/RwLogVerified/RuntimeStart.lean) and [Live.Started.public_contract](verified/lean/RwLogVerified/RuntimeContract.lean) lift the contract to both variants. Only the general region path retains the inner service premise for trace existence. |
| ACASE02 | Partial | [IdentityFamily](verified/lean/RwLogVerified/IdentityFamily.lean) proves exact sorted diagonal readout, pinned termination and zero with no rows. Native small-grant runs exercise both. Prove the graph product and its operational readout for these queries. |
| ACASE03 | Partial | [ScopeFamily](verified/lean/RwLogVerified/ScopeFamily.lean) proves mixed public observation equality for one-sided renaming and independent template reuse. Native workloads compare sparse and dense spellings. Finish the corresponding solved graph span proof. |
| ACASE04 | Partial | [OccursFamily](verified/lean/RwLogVerified/OccursFamily.lean) proves no finite solution, pinned round-zero finality and eventual completion on successful mixed runs. [FamilyTick](verified/lean/RwLogVerified/FamilyTick.lean) proves rejection without a table write from the imported shared-port equations, including bounded driver grants through the rejection. Derive these premises from the source and prove that the empty table seals. |
| ACASE05 | Partial | [FiniteFamilies](verified/lean/RwLogVerified/FiniteFamilies.lean) proves the common-witness query empty on mixed public runs and shows the split-witness query admits every input. Native runs measure candidate probes in both directions. Connect the shared-port proof to the graph result and its publication. |
| ACASE06 | Partial | [FactorBoolean](verified/lean/RwLogVerified/FactorBoolean.lean) proves the singleton for every assignment, named call and converse, and cardinality 2^n at the unrestricted nil input. For the compact postorder tape, `fixed_grants` and `unrestricted_grants` prove completion by 5n + 12 successful positive grants, allowing arbitrary zero-work polls. The bounds are 5n + 12 total slots, 4n + 5 family cells and 10n + 24 source term, cell and protected publication records combined. [Public measurements](verified/runtime/engine/tests/relational_work.rs) require factored publication, bounded readout and completion through 128 coordinates. Derive inner service totality and bound the other live arenas and physical index work. |
| ACASE07 | Partial | [FiniteFamilies](verified/lean/RwLogVerified/FiniteFamilies.lean) distinguishes equal projections and proves the exact survivors under disequality on the mixed public path. Native runs measure both fixtures. Connect the dynamic projection and guard proofs to the graph result. |
| ACASE08 | Open | Compile parity languages and execute empty intersection by their two-state automata product on the production graph. The checked sort automaton supplies a different operation. |
| ACASE09 | Open | Add the equality-linked grammar representation and exact restriction and projection for shared and independent word instantiations. |
| ACASE10 | Partial | [Live.demand_public](verified/lean/RwLogVerified/LiveDemand.lean) proves exact singleton and constructor-conflict completion at every positive depth on every sufficiently funded schedule with the protected evaluator still pending. [The producer is infinite](verified/lean/RwLogVerified/DemandExample.lean). Extend independent completion to consumers under an unrestricted sibling in the same region. |
| ACASE11 | Verified | [Live.unseeded_public](verified/lean/RwLogVerified/RuntimeExamples.lean) covers the checked three-instruction layout of p = q, q = p and query p. The empty fixed point is published with three cells within 75 slots under the finite capacity premises. The protected cursor stays pending. [Live.seeded_public](verified/lean/RwLogVerified/RuntimeExamples.lean) gives the singleton for p = (a,b) ∪ p. [Both pinned computations diverge](verified/lean/RwLogVerified/RecursiveExample.lean). |
| ACASE12 | Partial | [Live.producer_prefix](verified/lean/RwLogVerified/LiveDemand.lean) gives a finite capacity condition and coverage threshold for every constructor depth on successful public traces. Prove trace existence for the unrestricted general cursor and represent the continuing obligations in its own table. |
| ACASE13 | Partial | [Live.replay_deadline](verified/lean/RwLogVerified/LiveReplay.lean) proves delivery at the public deadline for selected queries with divergent protected evaluation. Every subscribed ground pair is decided against the source denotation, even on an infinite producer. [Join replay](verified/lean/RwLogVerified/ComponentRetention.lean) covers independent prefixes. Extend to general symbolic subscriptions and all requested syntax. |
| ACASE14 | Open | Produce and reuse the exclusion justified by the constructor clash alone, including a demand that lacks its necessary premise. |
| ACASE15 | Open | Implement checkpointed learning, sound retained lemmas, and fair service across restarts. |
| ACASE16 | Partial | [Production measurements](verified/runtime/engine/tests/relational_work.rs) exercise triangle restriction and path reuse in both directions at sizes 8 and 32. Prove the full parameterized source-to-projection theorem, including distinct separator assignments, and publish those graph results through the gate. |
| ACASE17 | Open | Implement certified bidirectional map fusion with the intermediate-list elimination and work evidence. |
| ACASE18 | Open | Recognize the word transformation and execute verified regular-output restriction and exact transducer preimage within a surrounding plan. |
| ACASE19 | Open | Add the checked finite Boolean solver, parity instances, and finite-domain evidence that leaves unrestricted outside terms available. |
| ACASE20 | Open | Recognize and admit a symbolic arithmetic or regular closure summary with both directions of equality to the least fixed point. |
| ACASE21 | Open | Add synthesis grammar families and demonstrate that equal evaluation preserves both program syntax witnesses. |
| ACASE22 | Open | Add checked example-signature refinement that distinguishes agreement at one argument from agreement at a larger set of arguments. |
| ACASE23 | Open | Add context-sensitive synthesis reuse with extended argument and environment signatures or a proved congruence. |
| ACASE24 | Open | Implement exception-aware inclusion across the specified child languages and prove the exact result and the single-exception-path bound. |
| ACASE25 | Open | Add compressed linear context grammars and direct equality, navigation and unary prefix matching with separate compressed costs. |
| ACASE26 | Open | Add reclamation with paused-consumer retention or reconstruction guarantees and prove preservation of progress and exact answers. |
| ACASE27 | Open | Add worker messages, in-flight accounting, global completion, and fair-interleaving refinement. |
| ACASE28 | Open | Add source revisions and exact deletion of facts whose only surviving support is a recursive cycle. |
| ACASE29 | Open | Add dependency-qualified persisted artifacts and selective invalidation or re-proving across definition changes. |
| ACASE30 | Partial | The checked source-sort model covers unmentioned symbols with its default transition. Supply finite-backend dispatch on an unseen symbol and preserve unrestricted answers. |
| ACASE31 | Partial | [Converse](verified/lean/RwLogVerified/RelationalConverse.lean) compares eventual membership and completed answers on actual mixed traces. Extend production coverage across all preceding cases and prove graph publication preserves the law. |
| ACASE32 | Open | Execute one synthesis workload combining specialization, grammars, examples, propagation, learning, multiway tables, delayed enumeration, parallel service, and persistent reuse. |
| ACASE33 | Partial | The retained gate and protected evaluator share a pinned stock extraction with the checked source and sort path. The audit covers `checked_public_contract` and its declared boundary. Extend it to every integrated replacement capability and its native support. |
| ACASE34 | Open | Compile a source-proved parity summary, shape and size constraints into a checked propagator and account for the repeated deductions it eliminates. |
| ACASE35 | Open | Add certified functionality and totality rewrites, checked goal merging, and answer-preserving migration of an open consumer. |
| ACASE36 | Open | Add exact versioned incrementality for additions and deletions, prove dependency-qualified retention, and preserve old answer identities across revisions. |
| ACASE37 | Open | Provide a checked finite-sublevel enumerator and total membership or a complete frontier certificate. Verify rank order, ties and complete extraction. |
| ACASE38 | Open | Compile forbidden subterms to exact regular avoidance, wake it under substitution, and prove default coverage for unseen symbols. |
| ACASE39 | Open | Add independent transition products and prove reachability retains all Boolean endpoints under action-order normalization. |
| ACASE40 | Open | Add checked source encodings and exact finite set and map operations, including right-biased union and preservation of noncanonical syntax. |
| ACASE41 | Open | Implement finite source-derived Horn saturation with exact closure and consequence checks, lower-stratum decisions, subsumption and removal and equivalence evidence. |
| ACASE42 | Open | The public budget meters service. Add source derivation grades and exact incremental budget raises, decreases and allocation-aware join reuse. |
| ACASE43 | Open | Add memoized depth-indexed unfolding, depth and version accounting, safe early rejection and exact unrestricted early completion on the required nonlinear recursion. |
| ACASE44 | Partial | The demand queue retains subscribers across arbitrary budget boundaries. Account for migration, empty probes, duplicates and subsumption on general producer streams. |
| ACASE45 | Open | Replay checked closure refutations under proved weakening, with bounded re-evaluation and source-budget-aware exclusions. |
| ACASE46 | Partial | `Portfolio.reference_reservation` proves the protected reservation for the two-slot policy. Add distinct configurable policies, cooperative checked work reuse, countable dyadic and adaptive reservation evidence, and nested production integration. |
| ACASE47 | Open | Register exact finite snapshots from two growing streams and resume their joins while the unrestricted producers continue, with proof of premise retention or reconstruction. |
| ACASE48 | Open | Couple converse schedules, canonical demands, adaptive choices and charged work and storage. Exercise the internal selective restriction, self-converse case and parallel coupling. |
| ACASE49 | Partial | [Live.reached_work](verified/lean/RwLogVerified/RuntimeSpace.lean) charges allocation, the root domain, requested keys and published facts for the finite component. Extend the bound to symbolic candidate and prefix counts, failed probes, revisions, budgets and subsumption. |
| ACASE50 | Open | Implement certified untouched-parameter projection and checked compiled recursion for closed finite expansion and denesting or sliding, with the stated rejection cases. |
