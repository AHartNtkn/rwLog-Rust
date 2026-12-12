# Rust source queries

The `rwlog` crate in `runtime/engine` accepts an ordered `SourceProgram` and
an `Expr` with source string names. Call `rwlog::start` with a validation
budget to validate the whole source and open the query. Query validation can
reject malformed declarations or report that the budget was insufficient.

`Query::advance` runs a bounded number of scheduler actions and returns
the range of newly published answers. Read an answer with
`query.answers().get(index)`. The borrowed answer view materializes only
the selected result.

- `Answer::Span` contains ordered columns and residual constraints.
  Variables are local to the span and existentially quantified together.
  Inspect term and symbol IDs with `Query::node` and `Query::symbol`.
- `Answer::Recurrence` contains the symbol IDs of an exact unary
  recurrence. `recurrence_contains` checks ground membership with an
  explicit observation budget.

The extracted gate checks every proposed recurrence against the validated
source. An accepted exact family is emitted with `Complete`. A refused
proposal costs one slot, after which the protected cursor follows the
pinned epoch algorithm. Protected spans can retain their guards and can
occur through multiple derivations. `Pending`, `Complete`, and runtime
failure have distinct statuses.

Run the counting example from the repository root. It displays the
certified recurrence when the gate accepts it. The numeric argument
bounds the number of spans printed if evaluation uses the protected cursor.

```sh
cargo run --locked --manifest-path verified/runtime/Cargo.toml --example count -- 4
cargo test --locked --manifest-path verified/runtime/Cargo.toml --workspace --all-targets
```

## Verification

Lean defines the source semantics and verifies the pinned reference evaluator.
Stock Charon and Aeneas extract the gate, protected reference and
certificate checks together so they share the same types. At startup, the
gate checks source structure and the exact owned tape against the typed
program and query. It releases the query after checking sort admissibility
against the ordered declarations from that tape. The typed Rust entry supplies
a private byte-view adapter whose only operation is `String::as_bytes`. The source
correctness theorem assumes that this adapter returns the input spelling's
exact UTF-8 bytes. Stock extraction uses the generic adapter interface.
The protected cursor computes over the integer tape with dense local
bindings. The [implementation manifest](../optimization_implementation.md) records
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

The extraction check compares the generated `Types.lean` and `Funs.lean`
files byte for byte. Omit `--check` to regenerate them.
