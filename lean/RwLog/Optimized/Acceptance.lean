import RwLog.Optimized.Compiler
import RwLog.Optimized.Graded
import RwLog.Optimized.Table
import RwLog.Optimized.Productivity
import RwLog.Optimized.UnaryContext

namespace RwLog.Optimized

private def counting : Program :=
  ⟨[("count", .or (RelOf.at_ (.sym "z")) (.seq (.call "count") (RelOf.rw (.var 0) (.app (.sym "s") (.var 0)))))], []⟩

#guard (gradedAnswers counting 1 (.call "count")).isEmpty
#guard (gradedAnswers counting 2 (.call "count")).map Prod.fst == [2]
#guard (gradedAnswers counting 3 (.call "count")).map Prod.fst == [2]
#guard (gradedAnswers counting 4 (.call "count")).map Prod.fst == [2, 4]
#guard selectGrade 2 (gradedAnswers counting 4 (.call "count")) =
  gradedAnswers counting 2 (.call "count")

private def chain : Rel := .seq (.call "a") (.call "b")

#guard (compileGraph chain).freeSlots == [0, 1]

private def next (x : Bool) : Finset Bool := { !x }

#guard (Table.saturate (SemiNaive.unary next) (∅ : Finset Bool) {false, true}).known = ∅
#guard (Table.saturate (SemiNaive.unary next) {false} {false, true}).known = {false, true}

private def unseededCycle : Program := ⟨[("p", .call "q"), ("q", .call "p")], []⟩

#guard Productivity.rejects unseededCycle (.call "p")

end RwLog.Optimized
