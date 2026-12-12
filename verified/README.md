# Rust source queries

The `rwlog` crate in `runtime/engine` accepts an ordered `SourceProgram` and
an `Expr` with source string names. Call `rwlog::start` with a validation
budget to validate the whole source and open the query. Query validation can
reject malformed declarations or report that the budget was insufficient.

`Query::advance` runs a bounded number of scheduler actions and returns the
range of newly published rows in `Query::answers`. A row contains ordered
columns and residual constraints. Variables are local to each row and
existentially quantified together. A missing column permits every ground
value. Column and constraint term IDs can be inspected through
`Query::node` and `Query::symbol`. The answer prefix remains valid while the
query resumes.

The compiler interns terms and resolves recursive calls on one relational
graph. A conjunction can infer ground restrictions for either operand. The
agenda routes those restrictions through calls and scoped nodes, with each
normalized demand retaining its own answers. One queue delivers row deltas,
pairs compatible rows, resumes substitutions and constraints, and publishes
new rows. `Pending`, `Complete`, and runtime failure are
distinct. Completion returns an empty emission range when no new rows
were published in that call.

Build and run the recursive counting example from the repository root. The
argument is the number of answers to display.

```sh
cargo run --locked --manifest-path verified/runtime/Cargo.toml --example count -- 4
cargo test --locked --manifest-path verified/runtime/Cargo.toml --workspace --all-targets
```

## Verification

Lean defines the source semantics and the pinned reference evaluator.
Charon and Aeneas extract the runtime's term, graph, answer, agenda, and sort
kernels independently. Lean checks their contracts in one audit. See the
[implementation manifest](../optimization_implementation.md) for the status
of refinement and the end-to-end theorems.

```sh
cd verified/lean
lake build --wfail
```

With Nix flakes available, run the extraction checks from the repository root.

```sh
source verified/versions.env
flake="github:AeneasVerif/aeneas/$AENEAS_COMMIT"
nix shell --impure --expr "import ./verified/aeneas.nix \"$flake\"" \
  -c verified/extract-runtime.sh --check
```

Pass a kernel name such as `graph` after `--check` to check only that extraction.

The Nix expression builds the pinned translator with the Lean trait binder
fix and support for importing an extracted dependency. The answer extraction
uses `lean-models/answers-graph.json` to import the graph's arena, nodes, ground
keys, and their Rust operations. The source validator imports the same graph
source types and the shared validation error through
`lean-models/validation-source.json`. The `engine` extraction begins at
`rwlog::start` and `Query::advance` and links the graph, answer, and validation
models through `lean-models/engine.json`. The build uses the pinned Charon
and preserves generated Lean files verbatim.
