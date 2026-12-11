import RwLogVerified.ContextIndex.Views
import RwLogVerified.ContextIndex.Locate

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.ContextIndex

open RwLogVerified.ContextGrammar (Symbols decodeHead decodeLeaf)
open RwLog.Optimized.ContextGrammar (Leaf)

def sourceHead (names : Symbols) (leaf : context_grammar.Leaf) (word : List Sym) (rank : Nat) :
    Option (Sum Sym Leaf) :=
  if rank < word.length then word[rank]?.map Sum.inl
  else if rank = word.length then some (.inr (decodeLeaf names leaf))
  else none

def ProbeAt (names : Symbols) (words : List (List Sym)) (view : View) (rank : U64)
    (budget : Usize) (report : context_index.Probe) : Prop :=
  match report.head with
  | .Err .InvalidView => WordAt words view.path = none ∧ report.visited.val = 0
  | .Err .OutsideView => False
  | .Err .VisitLimit => ∃ word, WordAt words view.path = some word ∧ rank.val < word.length ∧
      report.visited.val = budget.val ∧ budget.val ≤ view.path.root.val
  | .Ok found => ∃ word, WordAt words view.path = some word ∧
      found.map (decodeHead names) = sourceHead names view.leaf word rank.val ∧
      report.visited.val ≤ budget.val ∧ report.visited.val ≤ view.path.root.val + 1 ∧
      (0 < report.visited.val ↔ rank.val < word.length)

private theorem wordAt_rank {path : Segment} {sub full : List Sym}
    {rank : Nat} {head : Sym} (he : sub = (full.drop path.start.val).take path.length.val)
    (hb : rank < path.length.val) (hread : sub[rank]? = some head) :
    full[path.start.val + rank]? = some head := by
  rw [he, List.getElem?_take_of_lt hb, List.getElem?_drop] at hread
  exact hread

/-- A constructor probe follows a single compressed path and returns the
exact rank observation. The reported count excludes descriptor validation. -/
theorem at_rank_spec (names : Symbols) (index : Index) (words : List (List Sym))
    (view : View) (rank : U64) (budget : Usize) (h : At names index words) :
    context_index.at_rank index view rank budget ⦃ out => ProbeAt names words view rank budget out ⦄ := by
  unfold context_index.at_rank
  step with valid_spec names index view.path words h as ⟨valid, hvalid⟩
  split
  · rename_i hv
    obtain ⟨word, hword⟩ := hvalid.mp hv
    have hlength := wordAt_length hword
    split
    · have he : rank.val = word.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨word, hword, by simp [sourceHead, he, decodeHead], Nat.zero_le _, Nat.zero_le _, by simp [he]⟩
    · split
      · have he : word.length < rank.val := by scalar_tac
        have hn : ¬rank.val < word.length := by omega
        have hne : rank.val ≠ word.length := by omega
        rw [WP.spec_ok]
        exact ⟨word, hword, by simp [sourceHead, hn, hne], Nat.zero_le _, Nat.zero_le _, by simp [hn]⟩
      · have hi : rank.val < view.path.length.val := by scalar_tac
        have hindex : rank.val < word.length := hlength.symm ▸ hi
        let expected := word[rank.val]
        have hget : word[rank.val]? = some expected := List.getElem?_eq_getElem hindex
        obtain ⟨full, hfull, hfit, hwordEq⟩ := wordAt_parts hword
        have hre : full[view.path.start.val + rank.val]? = some expected := wordAt_rank hwordEq hi hget
        have hmax := wordAt_end_bound names index words view.path word h hword
        step with U64.add_spec (x := view.path.start) (y := rank) (by omega) as ⟨offset, hoffset⟩
        have hs : full[offset.val]? = some expected := by rwa [hoffset]
        step with locate_spec names index words view.path.root offset budget full expected h hfull hs
          as ⟨answer, remaining, hlocated⟩
        obtain ⟨hremain, hvor, hreport⟩ := hlocated
        cases answer with
        | Err error =>
          cases error with
          | InvalidView | OutsideView => exact False.elim hreport
          | VisitLimit =>
            obtain ⟨hzero, hlimited⟩ := hreport
            simp only [bind_ok]
            step with Usize.sub_spec (x := budget) (y := remaining) hremain as ⟨visits, hvisits, _⟩
            exact ⟨word, hword, hindex, by rw [hvisits, hzero, Nat.sub_zero], hlimited⟩
        | Ok symbol =>
          obtain ⟨hname, hpositive⟩ := hreport
          simp only [bind_ok]
          step with Usize.sub_spec (x := budget) (y := remaining) hremain as ⟨visits, hvisits, _⟩
          have hbudget : visits.val ≤ budget.val := by omega
          refine ⟨word, hword, ?_, hbudget, hvisits.symm ▸ hvor, ?_⟩
          · simp [sourceHead, hindex, decodeHead, hname]
          · have hpos : 0 < visits.val := by omega
            simp [hpos, hindex]
  · rename_i hv
    rw [WP.spec_ok]
    refine ⟨?_, rfl⟩
    cases hw : WordAt words view.path with
    | none => rfl
    | some word => exact False.elim (hv (hvalid.mpr ⟨word, hw⟩))

theorem root_spec (names : Symbols) (index : Index) (words : List (List Sym))
    (view : View) (budget : Usize) (h : At names index words) :
    context_index.root index view budget ⦃ out => ProbeAt names words view 0#u64 budget out ⦄ := by
  exact at_rank_spec names index words view 0#u64 budget h

/-- A budget of one visit per input rule suffices for every valid rank probe. -/
theorem ProbeAt.visit_bound {names : Symbols} {index : Index} {words : List (List Sym)}
    {view : View} {rank : U64} {budget : Usize} {report : context_index.Probe}
    (ha : At names index words) (h : ProbeAt names words view rank budget report) :
    report.visited.val ≤ min budget.val index.rules.val.length ∧
      (report.head = .Err .VisitLimit → budget.val < index.rules.val.length) := by
  have hroot {word : List Sym} (hw : WordAt words view.path = some word) :
      view.path.root.val < index.rules.val.length := by
    obtain ⟨label, hlabel, _, _⟩ := wordAt_parts hw
    exact ha.count.symm ▸ (List.getElem?_eq_some_iff.mp hlabel).1
  unfold ProbeAt at h
  cases he : report.head with
  | Ok found =>
    rw [he] at h
    obtain ⟨word, hw, _, hbudget, hsteps, _⟩ := h
    exact ⟨Nat.le_min.mpr ⟨hbudget, hsteps.trans (hroot hw)⟩, by simp⟩
  | Err err =>
    rw [he] at h
    cases err with
    | InvalidView => exact ⟨h.2.symm ▸ Nat.zero_le _, by simp⟩
    | OutsideView => exact False.elim h
    | VisitLimit =>
      obtain ⟨word, hw, _, htick, hbudget⟩ := h
      have hr := hbudget.trans_lt (hroot hw)
      exact ⟨htick.symm ▸ Nat.le_min.mpr ⟨le_rfl, hr.le⟩, fun _ => hr⟩

end RwLogVerified.ContextIndex
