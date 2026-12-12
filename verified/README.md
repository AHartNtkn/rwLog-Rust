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
graph. The graph policy routes restrictions through calls and scoped nodes,
retains answers per demand, and delivers row deltas. A protected reference
policy independently resumes the pinned epoch algorithm. The extracted Rust
gate owns the published prefix and completion status. Currently it accepts
only protected emissions. A row can retain its original guards and occur
more than once through different derivations. `Pending`, `Complete`, and
runtime failure are distinct.

Build and run the recursive counting example from the repository root. The
argument is the number of answers to display.

```sh
cargo run --locked --manifest-path verified/runtime/Cargo.toml --example count -- 4
cargo test --locked --manifest-path verified/runtime/Cargo.toml --workspace --all-targets
```

## Verification

Lean defines the source semantics and verifies the pinned reference evaluator.
Stock Charon and Aeneas extract the gate, protected reference and
certificate checks together so they share the same types. Sort admissibility
is extracted separately. At startup, the gate checks the exact owned tape
against the typed program and query. The checker uses a thin UTF-8 view of
the stock Lean model of Rust's `String`. The protected cursor computes over
the integer tape and binds dense slots without proof tapes. The
[implementation manifest](../optimization_implementation.md) records
verified behavior and the remaining public-path proof obligations.

```sh
cd verified/lean
lake build --wfail
```

With Nix flakes available, run the extraction checks from the repository root.

```sh
source verified/versions.env
flake="github:AeneasVerif/aeneas/$AENEAS_COMMIT"
nix shell "$flake#aeneas" "$flake#charon" -c verified/extract-runtime.sh --check
```

The extraction check compares generated Types and Funs files byte for byte. Run the same
command without `--check` to regenerate it.
