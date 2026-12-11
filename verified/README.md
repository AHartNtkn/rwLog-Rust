# Verified Rust evaluator

The Rust library in `rust/` runs the same increasing-depth search as
`RwLog.Naive`. The `eval::round` entry point takes a definition table, a query
and a depth. It returns symbolic spans and a flag indicating whether all calls
were explored. An open round can be followed by a fresh round at the next
depth. Spans preserve sort and disequality constraints in their stores.

Run the recursive counting example and tests from the repository root.

```sh
cd verified/rust
cargo run --locked --example count -- 3
cargo test --locked --no-run
timeout 30 cargo test --locked
```

Charon translates the same Rust library that Cargo runs. Aeneas extracts its
Lean model into `lean/RwlogCore/`. The handwritten
`RwLogVerified.round_spec` proof relates the extracted function to
`RwLog.Naive.round`, including the exact spans and completion flag.
`RwLog.Naive.Correct` connects those rounds to the ground semantics of the
language. The proof assumes that inputs represent a program and query in the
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
