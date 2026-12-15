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

An `Answer::Factored` borrows an immutable exact family. Its `root` is
`Cell::Identity`, `Cell::Point(x, y)`, or `Cell::Product(a, b, tail, flipped)`.
Read point endpoints with `Factors::term` in the source DAG. For a product,
each layer wraps its tail with either symbol `a` or `b`. Equal symbols mean
a single choice. Resolve names with `Query::symbol`, follow `Some(id)` with
`Factors::cell(id)`, and use the input unchanged at `None`. A flipped root
swaps the two endpoints. This readout shares the tail across both choices.

An `Answer::Finite` borrows the closed relation of a recursive query.
Use `Finite::terms()` to inspect its source DAG and `Finite::contains(x, y)`
to look up a pair of term indices. The relation occupies one entry, even
when it has zero pairs. `AnswerFamily::len()` counts entries, including
any earlier protected spans. It does not count distinct pairs.

A self or forward call can select the demand queue for ground relations.
It also handles unguarded identity and unary constructor steps when
each sequence ends in a supported span and the root has a finite bound.
For example, intersecting an infinite constructor chain with a point
can finish while the protected cursor remains pending. Requests carry
both endpoints through calls, converse, union, intersection and composition.
Each key expands once. Subscribers resume as their facts arrive, and
late readers use the retained facts. Each charged slot allocates one
table cell or processes one event. When the queue drains, the exact
root relation becomes available. See [recursive demands](../optimization_implementation.md#recursive-demands)
for the selection rule and the verified work and storage bounds.

On other inputs the extracted driver pairs each paid slot with at most one family instruction
or one constructor comparison. While compiling, a positive grant can return
after one slot. A supported root ends service immediately and appends its
family after all earlier spans. An empty factor cell closes without appending.
Unsupported roots leave the protected cursor in charge of completion.
`Pending` allows further service, `Complete` reports the union of all retained
answers, and `Failed` reports a runtime error.

The relational unit uses reserved service slots to lower reached source
instructions into scoped regions and join finite ground factors one
variable at a time. It checks the smallest incident domain against the
other factors, caches extensions by separator and reuses projected rows
of shared calls. A mixed region uses the same join for finite restrictions
and branch selection. A scoped product matches the selected factors,
projects their shared bindings and retains unresolved constraints. The
result is an indexed finite relation or a union of local DAG spans. A call
can consume either representation. Cycles outside the finite evaluator still require protected
service. General region tables feed other graph demands. The driver can
publish the exact product graph independently of region saturation.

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
products and protected gate in four separate units. The driver owns the exact family graph, publication ranges,
completion rule and grant to the relational executor. The gate checks source structure and validates the owned
integer tape against the typed program and query. It checks sort
admissibility against the ordered declarations read from that tape before
releasing the query.

The typed Rust entry uses a private `String::as_bytes` adapter. Source
correspondence uses the `NameBytesAt` law requiring the exact UTF-8 bytes of
each original spelling. The protected cursor computes over the checked
integer tape with dense local bindings. Its Lean contract states the native
capacity premises and proves source soundness, finite observation,
reference equivalence and honest completion. The combined driver proves
the same universal guarantees for successful public traces. For the finite
evaluator, [Live.finite_termination](lean/RwLogVerified/RuntimeService.lean)
proves service for arbitrary lists of budgets and a deadline in positive
grants under explicit finite capacity assumptions. On the general region
path, existence of arbitrarily long service or earlier completion still
requires single-slot totality of the inner cursor.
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
