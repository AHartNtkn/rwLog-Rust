import RwlogEngine.Entry
import RwLogVerified.RuntimeRowArena

/-! Semantic observations of the actual arena and retained rows in a query. -/

namespace RwLogVerified.NativeObservation

open Aeneas Aeneas.Std RwLog
open RuntimeRowArena (Captured decode meaning)
open rwlog_engine (Query)

private def termNode : rwlog_native_graph.rwlog_term.view.Node → Runtime.Term.Node
  | .Var slot => .Var slot
  | .Sym symbol => .Sym symbol
  | .App left right => .App left right

def termSlice (arena : rwlog_native_graph.arena.Arena) : Slice Runtime.Term.Node :=
  Slice.from (arena.nodes.val.map termNode) (by simp)

def rowFields (row : rwlog_native_answers.Answer) : rwlog_answers.Answer :=
  ⟨row.width, row.visible_width, row.columns, row.constraints⟩

/-- Read a retained answer in the query's own term arena. -/
noncomputable def answerDenotation (M : Interp) (names : Nat → Sym)
    (query : Query) (row : rwlog_native_answers.Answer) : Set RwLogAnswers.Assignment :=
  meaning M (termSlice query.engine.plan.arena) names (rowFields row)

def rootDenotation (M : Interp) (names : Nat → Sym) (query : Query) :
    Set RwLogAnswers.Assignment :=
  fun σ => ∃ row ∈ query.rootRows, answerDenotation M names query row σ

/-- The semantic relation of a snapshot is read from its actual public answer slice. -/
theorem answers_denotation (M : Interp) (names : Nat → Sym) (query : Query)
    {rows : Slice rwlog_native_answers.Answer} (returned : query.answers = .ok rows)
    (σ : RwLogAnswers.Assignment) :
    rootDenotation M names query σ ↔
      ∃ row ∈ rows.val, answerDenotation M names query row σ := by
  have read := query.answers_readout
  rw [returned, WP.spec_ok] at read
  simp [rootDenotation, read]

def emittedRows (report : rwlog_engine.engine.Advance) (query : Query) :
    List rwlog_native_answers.Answer :=
  (query.rootRows.take report.emitted.«end».val).drop report.emitted.start.val

def emittedDenotation (M : Interp) (names : Nat → Sym)
    (report : rwlog_engine.engine.Advance) (query : Query) : Set RwLogAnswers.Assignment :=
  fun σ => ∃ row ∈ emittedRows report query, answerDenotation M names query row σ

private theorem termSlice_prefix {before after : rwlog_native_graph.arena.Arena}
    (extension : before.nodes.val <+: after.nodes.val) :
    RwLogAnswers.PrefixAt (termSlice before) (termSlice after) := by
  obtain ⟨tail, appended⟩ := extension
  apply RwLogAnswers.PrefixAt.of_append (tail.map termNode)
  simp [termSlice, ← appended]

theorem answerDenotation_stable {M : Interp} {names : Nat → Sym} {query next : Query}
    {row : rwlog_native_answers.Answer}
    (extension : query.engine.plan.arena.nodes.val <+: next.engine.plan.arena.nodes.val)
    (captured : Captured (termSlice query.engine.plan.arena) names (rowFields row)) :
    answerDenotation M names query row = answerDenotation M names next row := by
  have room : row.width.val ≤ 2 ^ UScalarTy.Usize.numBits :=
    Nat.le_of_lt (by simpa [UScalarTy.Usize_numBits_eq] using row.width.bv.isLt)
  have same := captured.decode_stable (termSlice_prefix extension) row.width.val row.width.val
    (Nat.le_refl _) (Nat.le_refl _) room room
  unfold answerDenotation meaning
  rw [show (rowFields row).width.val = row.width.val from rfl, same]

/-- Once the native transition preserves rows and extends the arena, its
    emitted interval accounts for the exact addition to the root relation. -/
theorem advance_root_denotation {M : Interp} {names : Nat → Sym} {query next : Query}
    {work : Usize} {report : rwlog_engine.engine.Advance}
    (returned : query.advance work = .ok (report, next))
    (retained : query.rootRows <+: next.rootRows)
    (extension : query.engine.plan.arena.nodes.val <+: next.engine.plan.arena.nodes.val)
    (captured : ∀ row ∈ query.rootRows,
      Captured (termSlice query.engine.plan.arena) names (rowFields row))
    (σ : RwLogAnswers.Assignment) :
    rootDenotation M names next σ ↔
      rootDenotation M names query σ ∨ emittedDenotation M names report next σ := by
  obtain ⟨first, last⟩ := Query.advance_row_interval returned
  obtain ⟨added, appended⟩ := retained
  have emitted : emittedRows report next = added := by
    unfold emittedRows
    rw [last, List.take_length, first, ← appended]
    simp
  unfold rootDenotation emittedDenotation
  rw [← appended, emitted]
  constructor
  · rintro ⟨row, member, meaningAt⟩
    rcases List.mem_append.mp member with prior | fresh
    · exact .inl ⟨row, prior, (answerDenotation_stable extension (captured row prior)).symm ▸ meaningAt⟩
    · exact .inr ⟨row, fresh, meaningAt⟩
  · rintro (⟨row, prior, meaningAt⟩ | ⟨row, fresh, meaningAt⟩)
    · exact ⟨row, List.mem_append_left _ prior,
        answerDenotation_stable extension (captured row prior) ▸ meaningAt⟩
    · exact ⟨row, List.mem_append_right _ fresh, meaningAt⟩

end RwLogVerified.NativeObservation
