# Verified Rust evaluator

The Rust library in `rust/` evaluates symbolic spans with sort and disequality
constraints. `eval::Unfolding` owns a program snapshot and arena. Each call to
`evaluate` takes a query and a depth and returns exact spans, a completion flag,
and the updated snapshot. Later calls reuse previously evaluated definitions at
the same depth, including subproblems shared by different depth requests.
`evaluate_graded` returns spans with their source proof weights at the requested
budget. `evaluate_certified` can finish an empty query early when the supplied
Boolean flags pass the productivity check.

Run the recursive counting example and tests from the repository root.

```sh
cd verified/rust
cargo run --locked --example count -- 3
cargo test --locked --no-run
timeout 30 cargo test --locked
```

Charon translates the same Rust library that Cargo runs. Aeneas extracts its
Lean model into `lean/RwlogCore/`. The proofs `RwLogVerified.unfolding_evaluate_spec` and
`RwLogVerified.unfolding_evaluate_observation` connect the extracted Rust
evaluator to `RwLog.Naive.round` and the ground semantics. They preserve both
the exact spans and the completion flag as the arena and memo grow. The proof assumes that inputs represent a program and query in the
arena and that the machine counters and indices have room for the round.

With Elan installed, run the Lean build and axiom audit.

```sh
cd verified/lean
lake build --wfail
```

The extraction script takes the pinned Charon and Aeneas versions on `PATH`.
With Nix flakes available, use these commands from the repository root.

```sh
source verified/versions.env
flake="github:AeneasVerif/aeneas/$AENEAS_COMMIT"
nix shell "$flake#aeneas" "$flake#charon" -c verified/extract.sh --check
```

Omit `--check` to regenerate the Lean files after editing the Rust library.
