# Optimization implementation

The [specification](optimization_specification.md) defines the completion
criteria. This manifest records the executable paths and proofs available so far.

| Spec | Executable path | Correctness and resource evidence |
| --- | --- | --- |
| §1 | `eval::Unfolding::evaluate` | `unfolding_evaluate_spec` proves exact reference rounds for the extracted Rust. `unfolding_evaluate_observation` proves sound pairs and honest completion. `memoized_round_covers_reference` covers each reference span at a sufficient representable depth with arena room. `Epoch1.pairs_eq_reference` transports the ground denotation to the epoch-1 specification. |
| §2 | `Optimized.compile`, `normalizeProgram`, `normalize`, `factor`, `Graph.projectSlots` | `compile_pairs` proves normalization, factoring, and scoped graph lowering preserve the current ground semantics. `Graph.holds_of_projectSlots_eq` and `Graph.holds_renameFree` check projection and transport of graph interfaces. The Lean acceptance module checks a composition interface. |
| §3.1–3.2 | `Optimized.TermView`, `unary_context` | Scoped term views and delayed substitution are verified in Lean. The Rust reader refines scoped head inspection, keeps positive unary children compressed, and agrees with forcing under any binding environment. The extracted Rust uniform-context operations have separate equality, root, child, composition, and prefix residual proofs. Rust tests exercise depth `2^60` and bounded integer behavior. |
| §4.2 | `FiniteFactors` | Lean factor products have exact restriction, enumeration, and projection proofs. The Boolean-product theorems count factor records and the work of coordinate restrictions. Rust `finite_factors` refines the model with one byte per coordinate. `singleton_of_fixed_spec` verifies extraction of the unique tuple after all coordinates are fixed, without expanding the product. |
| §6.2–6.3 | `Table.saturate`, `Productivity.infer` | `Table.saturate_least` and `Table.saturate_done` prove least closure and completion over a certified finite carrier. Delta and snapshot lemmas account for replay and binary combination ownership. `Productivity.rejects_mutual_cycle` proves an empty call cycle is rejectable. `evaluate_certified` uses an extracted checker to close a query immediately when its certificate is accepted. |
| §6.5 | `gradedAnswers`, `eval::Unfolding::evaluate` | `mem_gradedAnswers` proves exact source weights, and `iUnion_levelPairs` connects their levels to the whole relation. `unfolding_evaluate_graded_spec` ties the Rust graded entry point to source levels. `selectGrade_gradedAnswers` proves order-preserving restriction of a completed upper budget. Rust unfolding retains a snapshot-local cache of exact call results keyed by definition and depth. `MemoGrows` accounts for fresh keys, and the runtime tests check cache reuse and stable completion flags. The tick comparison measures arena operations. |

The graph, term-view, factor, and finite-table implementations above provide
verified building blocks for integration with the Rust round entry point.
The remaining work includes mixed answer formats, compact matching through
publication, constraint solving and learning, demand scheduling, integrated
specialized compilation, parallel and revision protocols, total resource
accounting, and the remaining parameterized acceptance cases.
