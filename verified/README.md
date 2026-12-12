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
- `Answer::Family` names a checked family circuit. Use `query.answers().node(id)`
  to inspect singleton pairs, unary recurrences, unions, intersections, and
  converses through the same interface. Calls refer to the compiled family
  for their body. A join node identifies both operands and the proved shared
  key, which represents the product of the two restrictions at that key.
  A table node holds a finite relation over source symbols. Read its pairs by
  index with `query.answers().ground_pair(id, index)`.

The extracted gate checks a proposed circuit against the validated source
during startup. Each link targets the checked family of the required
subexpression. Recursive ground-symbol demands use indexed delta tabling.
The checker validates a finite derivation for each retained row and checks
that the tables are closed under their source rules.
Positive service emits an accepted circuit with `Complete`.
Queries outside the compiler's supported fragment and rejected circuits use
the protected cursor. Protected spans can retain their guards and occur
through multiple derivations. `Pending`, `Complete`, and runtime failure
have distinct statuses.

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
