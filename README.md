# rwLog formalization

rwLog is a relational language based on term rewriting. This Lean project defines
the syntax, sorts, and ground semantics of the language and verifies an
executable reference evaluator.

- [Trusted syntax and semantics](lean/RwLog/Trusted/) define programs, the
  least-fixed-point meaning of recursive calls, and the runtime correctness laws.
- [Span semantics](lean/RwLog/SpanLayer/) connect symbolic span derivations to
  the ground relations they denote. [The kernel](lean/RwLog/Kernel/) implements
  and verifies span composition and intersection.
- [The naive evaluator](lean/RwLog/Naive/) enumerates spans at increasing call
  depths. Its proofs establish soundness, completeness, and honest exhaustion.
- [The axiom audit](lean/AxiomAudit.lean) checks the main theorems for
  dependencies beyond Lean's standard axioms.

With Elan installed, this command builds the formalization and runs the axiom audit.

```sh
cd lean
lake build --wfail
```

The Lean toolchain and mathlib revision are pinned in the project files.

The Rust runtime accepts symbolic source queries and advances them over a
shared relational graph. See its
[build, run, and verification instructions](verified/README.md).
