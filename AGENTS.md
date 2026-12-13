# Engineering & Verification Guide

The goal of this repository is a **single, high-performance, Lean-verified Rust implementation of rwLog** that satisfies [`optimization_specification.md`](optimization_specification.md) end-to-end against the trusted semantics in `lean/RwLog/Trusted/`.

---

## 1. Verify the Live Public Entry Point First

- **Work top-down from the public Rust API (`start` / `advance`), not bottom-up.**
  Establish an end-to-end correctness theorem on the actual public entry point—covering soundness, completeness, symbolic coverage, honest completion, and preservation of reference termination—even on a minimal runtime core, and keep that theorem closed on every change. Prove liveness properties (completeness, symbolic coverage, and termination preservation) **universally** over arbitrary untrusted optimizer offers, budgets, and schedules, not existentially by disabling optimization.
- **No unverified integration gaps.** Internal datatype lemmas, abstract proofs over opaque traits, and standalone leaf checkers do not verify the engine until they are connected to the live public entry point.
- **Integrate every change behind the verified boundary.** New optimizations, representations, and backends must connect directly into the verified public path as they are built.

---

## 2. Match the Verification Strategy to the Property

Every component that affects public outputs or completion must be verified—either by **direct extraction** into Lean or by **gating its results through a directly extracted checker**:

- **Directly extract liveness, gating, and checking logic:**
  - The public entry / query gatekeeper (startup, dispatch, publication, and completion gating).
  - Any fallback or completeness-preserving execution lane needed to guarantee completeness, symbolic coverage, honest completion, and termination preservation—runtime soundness checks alone cannot establish liveness or completeness.
  - Certificate and exact-family checkers, plus small pure decision kernels (such as sort admissibility).
  - Write directly extracted Rust in a clean, flat, Aeneas-friendly subset (slices, `Vec`, integer indices, explicit structs/enums, straightforward ownership).
- **Certificate-gate complex or `std`-heavy fast paths when direct extraction is impractical:**
  - Indexed joins, hash-based tables, learning/replay, specialized solvers, and concurrent execution may live outside extraction **only if** they cannot directly publish answers or declare completion.
  - Every answer, compact answer family, pruning, or completion claim produced by unextracted code must be validated by the directly extracted gatekeeper and checker before taking effect.
- **Keep the extracted checking surface compact, reusable, and budgeted:**
  - Reuse existing verified kernels and prefer small, general, composable checkers over adding new extracted modules or duplicating proof stacks per backend.
  - Make certificate validation budgeted and resumable so large untrusted offers cannot starve protected progress or violate per-call work bounds, and discard transient derivation witnesses once verification succeeds.
- **Do not invert the boundary:**
  - Do not bolt runtime proof-tape generation onto a small reference/fallback lane that is cleaner and faster to verify directly.
  - Do not leave unextracted fast paths ungated.

---

## 3. Keep the TCB Minimal and the Toolchain Stock

- **Use stock Charon and Aeneas** with deterministic, reproducible extraction. Do not patch extractor sources, post-process generated Lean files, or hand-model Rust `std` collection internals in Lean. If a function needs direct extraction, simplify its Rust implementation rather than bending the toolchain.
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
