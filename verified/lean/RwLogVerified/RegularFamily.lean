import RwLogVerified.AnswerEntry
import RwLogVerified.WordPairIntersection

/-!
# Mixed regular answer families

A word report fixes its input to nil. Converting it to a pair report builds
the two-state nil automaton and retains the reachable product of its two
output starts. Intersecting the two formats then preserves ground membership.
-/

open Aeneas Aeneas.Std Result
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.RegularFamily

open RwLog.Optimized.WordAutomata (DFA encode)
open RwLog.Optimized.WordPair (language)
open WordAutomata (model rowAt)
open WordAutomataIntersection (left right)
open WordPairRestriction (ReportAt)
open WordPairSource (borrowed views_spec materialized_endpoint)
open WordPairRows (materialize_bounded_spec)

private abbrev nilStart : word_automata.Row := ⟨1#usize, 1#usize, true⟩
private abbrev nilSink : word_automata.Row := ⟨1#usize, 1#usize, false⟩

private theorem nil_language (table : word_automata.Intersection)
    (hvalid : WordAutomata.Valid (left table)) (hstart : table.first = 0#usize)
    (hrows : table.rows.val = [nilStart, nilSink]) :
    language (model (left table) hvalid) = {Term.sym "nil"} := by
  let dfa := model (left table) hvalid
  have row (state : WordAutomata.States (left table)) : rowAt (left table) state =
      if state.val = 0 then nilStart else nilSink := by
    have hi := state.isLt
    have hlen : (left table).rows.val.length = 2 := by
      simpa [WordAutomataIntersection.left, Vec.deref] using congrArg List.length hrows
    have h := List.getElem?_eq_getElem state.isLt
    change (left table).rows.val[state.val]? = some (rowAt (left table) state) at h
    have hlist : (left table).rows.val = [nilStart, nilSink] := by
      simpa [WordAutomataIntersection.left, Vec.deref] using hrows
    let index := state.val
    have he := (congrArg (fun (rows : List word_automata.Row) => rows[index]?) hlist).symm.trans h
    change [nilStart, nilSink][state.val]? = some (rowAt (left table) state) at he
    rcases (show state.val = 0 ∨ state.val = 1 by omega) with h0 | h1
    · simpa [h0] using he.symm
    · simpa [h1] using he.symm
  have transition (state : WordAutomata.States (left table)) (bit : Bool) :
      (dfa.step state bit).val = 1 := by
    cases bit with
    | false =>
      change (rowAt (left table) state).zero.val = 1
      rw [row state]
      split <;> rfl
    | true =>
      change (rowAt (left table) state).one.val = 1
      rw [row state]
      split <;> rfl
  have accept (state : WordAutomata.States (left table)) :
      dfa.accepting state = decide (state.val = 0) := by
    change (rowAt (left table) state).accepting = _
    rw [row state]
    split <;> simp_all [nilStart, nilSink]
  have run (word : List Bool) (state : WordAutomata.States (left table)) :
      (dfa.runFrom state word).val = if word = [] then state.val else 1 := by
    induction word generalizing state with
    | nil => simp [DFA.runFrom]
    | cons bit rest ih =>
      rw [DFA.runFrom_cons, ih, transition]
      simp
  have accepted (word : List Bool) : dfa.accepts word = true ↔ word = [] := by
    have hs : dfa.start.val = 0 := by
      change table.first.val = 0
      rw [hstart]
      rfl
    rw [DFA.accepts, accept, run, hs]
    cases word <;> simp
  ext term
  change (∃ word, encode word = term ∧ dfa.accepts word = true) ↔ term = .sym "nil"
  simp only [accepted]
  constructor
  · rintro ⟨_, rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨[], rfl, rfl⟩

/-- The native conversion preserves the exact denotation of a source word report. -/
theorem from_words_spec {nm : Option Nat → Sym} {P : Program} {q : Rel}
    (input : word_grammar.Report) (h : WordGrammarNative.ExactAt nm P q input)
    (capacity : Usize) : word_pair_source.Report.from_words input capacity ⦃ result =>
      match result with
      | .Ok output => ReportAt nm (P.pairs q) output ∧ output.alphabet = input.alphabet ∧
          output.left.rows.val.length = 2 ∧ 2 ≤ capacity.val ∧ output.right.rows.val.length ≤ capacity.val
      | .Err _ => True ⦄ := by
  unfold word_pair_source.Report.from_words
  split
  · exact (WP.spec_ok _).mpr trivial
  · rename_i hcap
    change ¬ capacity.val < 2 at hcap
    have cap : 2 ≤ capacity.val := by omega
    step with views_spec input as ⟨alphabet, first, second, halphabet, hfirst, hsecond⟩
    subst alphabet first second
    step with materialize_bounded_spec (left input.language) (right input.language)
      h.checked.left_valid h.checked.right_valid capacity as ⟨output, houtput⟩
    cases output with
    | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch, WordAutomataIndex.residual_same]
    | Ok output =>
      obtain ⟨houtput, houtputCap⟩ := houtput
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have room : 2 < Usize.max := by scalar_tac
      have emptyRoom : (Vec.new word_automata.Row).val.length < Usize.max := by simp; omega
      step with Vec.push_spec (Vec.new word_automata.Row) nilStart emptyRoom as ⟨rows, hrows⟩
      have hrows' : rows.val = [nilStart] := by simpa using hrows
      have oneRoom : rows.val.length < Usize.max := by simp [hrows']; omega
      step with Vec.push_spec rows nilSink oneRoom as ⟨rows', hrows''⟩
      have htable : rows'.val = [nilStart, nilSink] := by simp [hrows'', hrows']
      step with WordAutomataIntersection.validate_spec rows' 0#usize 0#usize as ⟨nilTable, hnil⟩
      cases nilTable with
      | none => exact (WP.spec_ok _).mpr trivial
      | some table =>
        obtain ⟨rfl, hc⟩ := hnil table rfl
        rw [WP.spec_ok]
        refine ⟨⟨⟨hc.left_valid, houtput.checked.left_valid⟩, h.alphabet, ?_⟩,
          rfl, by rw [htable]; rfl, cap, houtputCap⟩
        rw [materialized_endpoint P q input h output houtput]
        ext p
        change (p.1 = .sym "nil" ∧ p.2 ∈ language (model (left output) houtput.checked.left_valid)) ↔
          p ∈ (RwLog.Optimized.WordPair.Report.mk .independent
            (model (left _) hc.left_valid) (model (left output) houtput.checked.left_valid)).den
        simp only [RwLog.Optimized.WordPair.Report.mem_independent,
          nil_language _ hc.left_valid rfl htable, Set.mem_singleton_iff]

def regularAlphabet : answer.Family → Option word_automata.Alphabet
  | .Words report => some report.alphabet
  | .WordPairs report => some report.alphabet
  | .Recurrence _ | .BooleanProduct _ => none

def IntersectionAt (nm : Option Nat → Sym) (R S : PRel)
    (a b : Option word_automata.Alphabet) (capacity : Usize) : answer.RegularIntersection → Prop
  | .Exact out work => ReportAt nm (R ∩ S) out ∧
      work.left_visits.val ≤ capacity.val ∧ work.right_visits.val ≤ capacity.val
  | .Unsupported => a = none ∨ b = none
  | .IncompatibleAlphabets => a ≠ b
  | .Limited _ => True

private theorem IntersectionAt.symm {nm : Option Nat → Sym} {R S : PRel}
    {a b : Option word_automata.Alphabet} {capacity : Usize} {out : answer.RegularIntersection}
    (h : IntersectionAt nm R S a b capacity out) : IntersectionAt nm S R b a capacity out := by
  cases out with
  | Exact _ _ => simpa [IntersectionAt, Set.inter_comm] using h
  | Unsupported => simpa [IntersectionAt, or_comm] using h
  | IncompatibleAlphabets => exact Ne.symm h
  | Limited _ => trivial

private theorem intersect_pairs_spec {nm : Option Nat → Sym} {R S : PRel}
    (a b : word_pair_source.Report) (ha : ReportAt nm R a) (hb : ReportAt nm S b) (capacity : Usize) :
    answer.intersect_pairs a b capacity ⦃ IntersectionAt nm R S (.some a.alphabet) (.some b.alphabet) capacity ⦄ := by
  unfold answer.intersect_pairs
  step with WordPairIntersection.intersect_ref_spec a b ha hb capacity as ⟨out, hout⟩
  cases out with
  | Exact _ _ => exact (WP.spec_ok _).mpr ⟨hout.1.1, hout.2⟩
  | IncompatibleAlphabets => exact (WP.spec_ok _).mpr fun he => hout (Option.some.inj he)
  | Limited _ => exact (WP.spec_ok _).mpr trivial

private theorem intersect_word_spec {nm : Option Nat → Sym} {P : Program} {q : Rel} {R : PRel}
    (a : word_pair_source.Report) (b : word_grammar.Report) (ha : ReportAt nm R a)
    (hb : WordGrammarNative.ExactAt nm P q b) (capacity : Usize) :
    answer.intersect_word a b capacity ⦃ IntersectionAt nm R (P.pairs q) (.some a.alphabet) (.some b.alphabet) capacity ⦄ := by
  unfold answer.intersect_word
  step with from_words_spec b hb capacity as ⟨out, hout⟩
  cases out with
  | Err _ => exact (WP.spec_ok _).mpr trivial
  | Ok words =>
    obtain ⟨hw, halphabet, _, _, _⟩ := hout
    simpa only [halphabet] using intersect_pairs_spec a words ha hw capacity

/-- Supported typed families produce the exact intersection of their source queries. -/
theorem intersect_regular_spec {nm : Option Nat → Sym} {P : Program} {q r : Rel}
    (a b : answer.Family) (ha : AnswerEntry.FamilyAt nm P q a) (hb : AnswerEntry.FamilyAt nm P r b)
    (capacity : Usize) : answer.Family.intersect_regular a b capacity ⦃
      IntersectionAt nm (P.pairs q) (P.pairs r) (regularAlphabet a) (regularAlphabet b) capacity ⦄ := by
  unfold answer.Family.intersect_regular
  cases a with
  | Recurrence _ => exact (WP.spec_ok _).mpr (Or.inl rfl)
  | BooleanProduct _ => exact (WP.spec_ok _).mpr (Or.inl rfl)
  | WordPairs a =>
    cases b with
    | Recurrence _ => exact (WP.spec_ok _).mpr (Or.inr rfl)
    | BooleanProduct _ => exact (WP.spec_ok _).mpr (Or.inr rfl)
    | Words b => exact intersect_word_spec a b (ReportAt.of_source ha) hb capacity
    | WordPairs b => exact intersect_pairs_spec a b (ReportAt.of_source ha) (ReportAt.of_source hb) capacity
  | Words a =>
    cases b with
    | Recurrence _ => exact (WP.spec_ok _).mpr (Or.inr rfl)
    | BooleanProduct _ => exact (WP.spec_ok _).mpr (Or.inr rfl)
    | WordPairs b =>
      exact WP.spec_mono (intersect_word_spec b a (ReportAt.of_source hb) ha capacity) fun _ h => h.symm
    | Words b =>
      step with from_words_spec a ha capacity as ⟨out, hout⟩
      cases out with
      | Err _ => exact (WP.spec_ok _).mpr trivial
      | Ok words =>
        obtain ⟨hw, halphabet, _, _, _⟩ := hout
        simpa only [regularAlphabet, halphabet] using intersect_word_spec words b hw hb capacity

end RwLogVerified.RegularFamily
