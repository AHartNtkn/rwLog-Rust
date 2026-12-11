import RwLog.Optimized.EpochReference
import RwLog.Optimized.Graph
import RwLog.Optimized.Normalize
import RwLog.Optimized.Functional

/-!
# Relational compilation

Normalize the program and factor the query before scoped lowering. The
compiled query uses inferred functionality and totality of span definitions.
Each definition stays shared by name in the recursive graph.
-/

namespace RwLog.Optimized

structure CompiledQuery where
  program : GraphProgram
  query : Graph

def CompiledQuery.pairs (c : CompiledQuery) : PRel :=
  c.program.pairs c.query

def compile (P : Program) (q : Rel) : CompiledQuery :=
  let normalized := normalizeProgram P
  let query := compileGraph (factor (normalize q))
  ⟨compileProgramGraph normalized, Functional.compileProgramQuery normalized query⟩

theorem compile_pairs (P : Program) (q : Rel) : (compile P q).pairs = P.pairs q :=
  (Functional.compileProgramQuery_lowered (normalizeProgram P) _).trans
    ((compileProgramGraph_pairs (normalizeProgram P) (factor (normalize q))).trans
      ((factor_pairs (normalizeProgram P) (normalize q)).trans (normalize_pairs P q)))

end RwLog.Optimized
