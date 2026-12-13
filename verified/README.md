# Rust source queries

The `rwlog` crate in `runtime/engine` accepts an ordered `SourceProgram` and
an `Expr` with source string names. Call `rwlog::start` with a validation
budget to check the whole source and open the query. Startup distinguishes
invalid source declarations from an exhausted validation budget.

`Query::advance(work)` services a bounded number of actions and returns the
newly published answer positions in `Advance::emitted`. The range indexes
the cumulative sequence returned by `query.answers()`. Read a position with
`query.answers().get(index)`.

An `Answer::Span` contains ordered columns and residual constraints. Its
local variables are existentially quantified together. Inspect term and
symbol handles with `Query::node` and `Query::symbol`. Reading a span
materializes its columns and constraints. Different derivations can publish
the same span.

The protected cursor supplies the published spans and terminal status.
`Pending` allows further service, `Complete` reports the final relation
represented by the retained spans, and `Failed` reports a runtime error.
The relational unit uses reserved service slots to lower reached source
instructions into scoped regions and join finite ground factors one
variable at a time. It checks the smallest incident domain against the
other factors, caches extensions by separator and reuses projected rows
of shared calls. A mixed region uses the same join for finite restrictions
and branch selection. A scoped product matches the selected factors,
projects their shared bindings and retains unresolved constraints. The
result is an indexed finite relation or a union of local DAG spans. A call
can consume either representation. Recursive cycles still require protected
service. Graph results currently feed other graph demands only.

`Advance::graph_work` counts the slots reserved for the graph during this
call. `join_probes` counts tested candidates and `separator_reuses` counts
cache hits. A candidate can require several index lookups. The relational
unit and its containers have a separate stock extraction.

Run the counting example from the repository root. The argument bounds
the number of protected spans printed.

```sh
cargo run --locked --manifest-path verified/runtime/Cargo.toml --example count -- 4
cargo test --locked --manifest-path verified/runtime/Cargo.toml --workspace --all-targets
```

## Verification

Lean defines the source semantics and verifies the pinned reference.
Stock Charon and Aeneas extract the driver, relational execution, scoped
products and protected gate in four separate units. The driver initializes the
relational state and hands it the budget granted by the protected gate. The gate checks source structure and validates the owned
integer tape against the typed program and query. It checks sort
admissibility against the ordered declarations read from that tape before
releasing the query.

The typed Rust entry uses a private `String::as_bytes` adapter. Source
correspondence uses the `NameBytesAt` law requiring the exact UTF-8 bytes of
each original spelling. The protected cursor computes over the checked
integer tape with dense local bindings. Its Lean contract states the native
capacity premises and proves source soundness, finite observation,
reference equivalence and honest completion. The implementation tracker
records the retained proof boundary and remaining specification requirements.
[Implementation tracker](../optimization_implementation.md)

```sh
cd verified/lean
lake build --wfail
```

With Nix flakes available, run the extraction check from the repository root.

```sh
source verified/versions.env
flake="github:AeneasVerif/aeneas/$AENEAS_COMMIT"
nix shell "$flake#aeneas" "$flake#charon" -c verified/extract-runtime.sh --check
```

The check compares generated `Types.lean` and `Funs.lean` byte for byte.
Select `driver`, `family`, `relational` or `gate` after `--check` to check one unit.
Omit `--check` to regenerate the selected files.
