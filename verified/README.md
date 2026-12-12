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
policy independently resumes the pinned epoch algorithm. The protected policy publishes through the current query wrapper.
The wrapper discards graph results until their evidence can be checked.
`Pending`, `Complete`, and runtime failure are distinct.

Build and run the recursive counting example from the repository root. The
argument is the number of answers to display.

```sh
cargo run --locked --manifest-path verified/runtime/Cargo.toml --example count -- 4
cargo test --locked --manifest-path verified/runtime/Cargo.toml --workspace --all-targets
```

## Verification

Lean defines the source semantics and verifies the pinned reference evaluator.
Stock Charon and Aeneas extract three verification units. The term and row
checker and the source sort admissibility checker use the stock library
models. The source tape checker adds one UTF-8 view of the stock Lean model
of Rust's `String`. At `start`, the checker compares the typed input with the
indexed tape, including exact spellings, embedded NULs, and declaration and
sort-case order. A rejected tape causes a validation error. The protected
reference lane retains the checked expression and term tape and assigns dense
local slots when it reads a span. Connecting those local slots to the checked
raw variable IDs requires a separate sparse renaming proof.
Lean proves the optimizer certificate contracts and the sort checker's
finite-intersection contract under source decoding. The protected policy
uses the ordinary solver without producing proof tapes. Direct verification
of the protected execution and public gatekeeper is in progress. The
[implementation manifest](../optimization_implementation.md) records the
status of the checker and the live query path.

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
