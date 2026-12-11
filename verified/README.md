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

Lean defines the source semantics and the reference evaluator. The modular
Rust runtime uses scoped numeric terms, a compiled graph, and shared symbolic
answers. The term kernel is extracted independently by Charon and Aeneas.
The checked sort algorithms share source with the existing verified sort
kernels. The scheduler, compiler, and row operations have separate proof
boundaries. See the [implementation manifest](../optimization_implementation.md)
for the status of their refinement and the end-to-end theorems.

The earlier implementation and its verification are in `rust/` and
`lean/RwlogCore`. Its depth-round entry points belong to that implementation.

```sh
cd verified/lean
lake build --wfail RuntimeAudit RuntimeSortAudit
```

With Nix flakes available, run the extraction checks from the repository root.

```sh
source verified/versions.env
flake="github:AeneasVerif/aeneas/$AENEAS_COMMIT"
nix shell "$flake#aeneas" "$flake#charon" -c verified/extract-runtime.sh --check
nix shell "$flake#aeneas" "$flake#charon" -c verified/extract.sh --check
```
