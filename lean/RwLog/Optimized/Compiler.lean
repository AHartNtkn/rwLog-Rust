import RwLog.Optimized.EpochReference
import RwLog.Optimized.Graph
import RwLog.Optimized.Normalize

/-!
# Relational compilation

Normalize the program and factor the normalized query before lowering them to the scoped graph.
Each definition stays shared by name in the recursive graph.
-/

namespace RwLog.Optimized

structure CompiledQuery where
  program : GraphProgram
  query : Graph

def CompiledQuery.pairs (c : CompiledQuery) : PRel :=
  c.program.pairs c.query

def compile (P : Program) (q : Rel) : CompiledQuery :=
  ⟨compileProgramGraph (normalizeProgram P), compileGraph (factor (normalize q))⟩

theorem compile_pairs (P : Program) (q : Rel) : (compile P q).pairs = P.pairs q :=
  (compileProgramGraph_pairs (normalizeProgram P) (factor (normalize q))).trans
    ((factor_pairs (normalizeProgram P) (normalize q)).trans (normalize_pairs P q))

end RwLog.Optimized
