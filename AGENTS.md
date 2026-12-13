# Engineering & Verification Guide

The goal of this repository is a **single, high-performance, Lean-verified Rust implementation of rwLog** that satisfies [`optimization_specification.md`](optimization_specification.md) end-to-end against the trusted semantics in `lean/RwLog/Trusted/`.

---

## 1. Verify the Live Public Entry Point First

- **Work top-down from the public Rust API (`start` / `advance`), not bottom-up.**
  Establish an end-to-end correctness theorem on the actual public entry point—covering soundness, completeness, symbolic coverage, honest completion, and preservation of reference termination—even on a minimal runtime core, and keep that theorem closed on every change. Prove liveness properties (completeness, symbolic coverage, and termination preservation) **universally** over arbitrary untrusted optimizer offers, budgets, and schedules, not existentially by disabling optimization.
- **No unverified integration gaps.** Internal datatype lemmas, abstract proofs over opaque traits, and standalone leaf checkers do not verify the engine until they are connected to the live public entry point.
- **Integrate every change behind the verified boundary.** New optimizations, representations, and backends must connect directly into the verified public path as they are built.

---

## 2. Verify the Actual Algorithms Directly in Stock Aeneas

- **Directly extract and verify every algorithm whose correctness, termination, fragment completeness, or resource bound is required by `optimization_specification.md`:**
  - This includes the public entry / query orchestrator, scheduling and fairness logic, the protected reference lane, demand-driven tabling, indexed joins, constraint solving, learning/replay, compilation, and specialized fragment solvers (M01–M22, F01–F12).
  - Certificate-gating alone can prove soundness, not fragment completeness, termination, or complexity bounds. Reserve certificate-gating strictly for optional untrusted heuristics or genuinely external oracles (never as a substitute for verifying required algorithms), and keep any certificate checking budgeted, resumable, and witness-free after validation.
- **Build our own extractable sublinear containers with a clean swappable boundary:**
  - Implement reusable, safe, `Vec`/index-backed sublinear data structures in the stock-Aeneas-friendly subset (radix tries, arena B-trees, flat open-addressed index tables, ring-buffer deques, union-find) rather than depending on unextractable `std::collections` internals.
  - Expose minimal container traits (`get`, `insert`, `remove`, `len`, etc.) so our directly extracted, Lean-verified containers are the default verified production implementation—with zero unverified gap—while allowing `unsafe`/fast container implementations to be swapped in behind the same boundary if profiling ever requires it.
  - Extract and verify the actual engine and algorithm code directly (not just standalone checkers or proofs over opaque callback traits).
- **Keep verified extractions modular and non-redundant:**
  - Partition verified crates/units into clean, non-overlapping extractions rather than growing one monolithic generated file.
  - Reuse verified kernels and containers across modules, and delete superseded special-case code and proofs as general mechanisms replace them.

---

## 3. Keep the TCB Minimal and the Toolchain Stock

- **Use stock Charon and Aeneas** with deterministic, reproducible extraction. Do not patch extractor sources, post-process generated Lean files, or hand-model Rust `std` collection internals in Lean. Write directly verified code using clean flat Rust and our own extractable containers rather than bending the toolchain.
- **Zero `sorry`s and zero custom `axiom`s** across the repository, checked by axiom audits (`#print axioms`).
- **One clean extraction per verified unit.** Delete superseded code, extractions, and proof layers in the same change rather than maintaining parallel stacks.

---

## 4. One Executable Implementation

- **Rust is the sole executable runtime.**
- **Lean is for specification, reference semantics, abstract mathematical laws, and proofs about the extracted Rust code.** Do not build parallel executable optimizer stacks in Lean.

---

## 5. Build Shared Core Architecture and Preserve Performance

- **Core architecture before leaf features:** Build the shared foundations required by `optimization_specification.md`—a single hint-free public API with automatic internal dispatch, compositional subexpressions, compact/polymorphic answer representations, sublinear indexed lookups, structural sharing on fork, and pluggable solver interfaces—before adding specialized leaf optimizations.
- **Generalize core representations before polishing narrow fragments:** Establish the general first-order model required by the spec (dynamic term arenas, symbolic spans and constraints, multi-variable relational interfaces, and parameterized demands) rather than building deep stacks of verified operations over artificially restricted subsets that must later be re-proved.
- **Keep hot paths fast:** Core lookup structures must meet their asymptotic complexity requirements (sublinear/indexed, not linear scans). Do not attach heavy verification bookkeeping or provenance tracking to hot runtime state; keep any runtime certificates compact and allocation-free to check.

---

## 6. Workflow Discipline

- **Measure progress by end-to-end acceptance cases** in `optimization_specification.md` closed at the public Rust entry point. Keep any open-gap notes short and actionable.
- **Parallelize along settled interfaces only:** Use subagents to parallelize proving and implementation across stabilized, integrated boundaries on the critical path—not to build unintegrated side modules or speculative proof frameworks.
- **Do not write unit tests for formally verified behavior:** Correctness of extracted Rust code and the verified public query interface is proved in Lean, not tested with unit tests. Restrict Rust tests and benchmarks to properties Lean does not prove—such as unextracted witness/certificate generators producing accepted witnesses, performance and asymptotic scaling, bounded stack/memory usage, and concurrency stress.
- **Verify locally:** Run Cargo builds, extraction replay checks, Lean builds, and axiom audits locally; do not add GitHub Actions workflows.
