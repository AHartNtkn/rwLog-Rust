import RwLogVerified.ContextPrefix.Model
import RwLogVerified.Store

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog

namespace RwLogVerified.ContextPrefix

open RwLogVerified.ContextGrammar (Symbols decodeHead)
open ContextIndex (Index View WordAt)

theorem usize_cast_bound (n : Usize) : n.val ≤ UScalar.max .U64 := by
  have := usize_le_u64
  scalar_tac

private structure ConstructorAt (names : Symbols) (view : View) (word : List Sym)
    (rank : U64) (budget : Usize) (probe : context_index.Probe) : Prop where
  room : probe.visited.val ≤ budget.val
  work : probe.visited.val ≤ view.path.root.val + 1
  result : match probe.head with
    | .Ok (some (.Constructor symbol)) => word[rank.val]? = some (names symbol.val)
    | .Err .VisitLimit => probe.visited.val = budget.val
    | _ => False

private theorem constructor_probe_spec (names : Symbols) (index : Index) (words : List (List Sym))
    (view : View) (word : List Sym) (rank : U64) (budget : Usize)
    (h : ContextIndex.At names index words) (hw : WordAt words view.path = some word)
    (hr : rank.val < word.length) :
    context_index.at_rank index view rank budget ⦃ probe => ConstructorAt names view word rank budget probe ⦄ := by
  step with ContextIndex.at_rank_spec names index words view rank budget h as ⟨probe, hp⟩
  cases he : probe.head with
  | Err error =>
    rw [ContextIndex.ProbeAt, he] at hp
    cases error with
    | InvalidView =>
      have hnone : WordAt words view.path = none := hp.1
      rw [hw] at hnone
      contradiction
    | OutsideView => exact False.elim hp
    | VisitLimit =>
      obtain ⟨_, _, _, hspent, hbound⟩ := hp
      exact ⟨hspent.symm ▸ le_rfl, hspent.symm ▸ hbound.trans (Nat.le_add_right _ _), by rwa [he]⟩
  | Ok head =>
    rw [ContextIndex.ProbeAt, he] at hp
    obtain ⟨observed, hobs, hsrc, hroom, hbound, _⟩ := hp
    have hsame := Option.some.inj (hobs.symm.trans hw)
    subst observed
    have hget : word[rank.val]? = some word[rank.val] := List.getElem?_eq_getElem hr
    cases head with
    | none =>
      simp [ContextIndex.sourceHead, hr] at hsrc
    | some head =>
      cases head with
      | Leaf leaf =>
        simp [ContextIndex.sourceHead, hr, decodeHead] at hsrc
      | Constructor symbol =>
        have hname : names symbol.val = word[rank.val] := by
          simpa [ContextIndex.sourceHead, hr, decodeHead] using hsrc
        refine ⟨hroom, hbound, ?_⟩
        rw [he]
        show word[rank.val]? = some (names symbol.val)
        rwa [hname]

private structure Checking (front word : List Sym) (root budget : Usize) (state : Usize × Usize) : Prop where
  index : state.2.val ≤ front.length
  matched : Agrees front word state.2.val
  remaining : state.1.val ≤ budget.val
  visits : budget.val - state.1.val ≤ state.2.val * (root.val + 1)

/-- Each checked constructor consumes one comparison. The shared visit
budget is decremented by the exact number of rows the rank probe visited. -/
theorem scan_spec {names : Symbols} (hNames : Function.Injective names) (index : Index) (words : List (List Sym))
    (target : View) (prefixSymbols : Slice U32) (word : List Sym) (budget : Usize)
    (h : ContextIndex.At names index words) (hw : WordAt words target.path = some word)
    (hfit : prefixSymbols.val.length ≤ word.length) :
    context_prefix.scan index target prefixSymbols budget ⦃ out =>
      Scanned (spelled names prefixSymbols) word target.path.root budget out ⦄ := by
  have hlen : (spelled names prefixSymbols).length = prefixSymbols.val.length := by simp [spelled]
  have inner : context_prefix.scan_loop index target prefixSymbols budget 0#usize ⦃ out =>
      Scanned (spelled names prefixSymbols) word target.path.root budget ⟨out.1, out.2.1, out.2.2⟩ ⦄ := by
    unfold context_prefix.scan_loop
    apply loop.spec_decr_nat (fun (state : Usize × Usize) => prefixSymbols.val.length - state.2.val)
      (Checking (spelled names prefixSymbols) word target.path.root budget)
    · rintro ⟨remaining, compared⟩ ⟨hindex, hprevious, hroom, hwork⟩
      unfold context_prefix.scan_loop.body
      dsimp only at hindex hprevious hroom hwork ⊢
      split
      · have hi : compared.val < prefixSymbols.val.length := by scalar_tac
        step with UScalar.cast_inBounds_spec .U64 compared (usize_cast_bound compared) as ⟨rank, hrank⟩
        have hr : rank.val < word.length := hrank.symm ▸ hi.trans_le hfit
        step with constructor_probe_spec names index words target word rank remaining h hw hr as ⟨probe, hprobe⟩
        step with Usize.sub_spec (x := remaining) (y := probe.visited) hprobe.room as ⟨more, hmore, _⟩
        have hm : more.val ≤ budget.val := by have := hprobe.room; omega
        have hspent : budget.val - more.val = budget.val - remaining.val + probe.visited.val := by
          have := hprobe.room
          omega
        have hstepWork : budget.val - more.val ≤ (compared.val + 1) * (target.path.root.val + 1) := by
          rw [hspent, Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add hwork hprobe.work
        have hresult := hprobe.result
        cases he : probe.head with
        | Err error =>
          rw [he] at hresult
          cases error with
          | InvalidView | OutsideView => exact False.elim hresult
          | VisitLimit =>
            have hzero : more.val = 0 := by rw [hmore, hresult, Nat.sub_self]
            have hh : compared.val < (spelled names prefixSymbols).length := by rwa [hlen]
            rw [WP.spec_ok]
            exact ⟨hm, hindex, hstepWork, hzero, hh, hprevious⟩
        | Ok head =>
          rw [he] at hresult
          cases head with
          | none => exact False.elim hresult
          | some head =>
            cases head with
            | Leaf _ => exact False.elim hresult
            | Constructor symbol =>
              have hseen : word[compared.val]? = some (names symbol.val) := by rwa [← hrank]
              step with Slice.index_usize_spec prefixSymbols compared hi as ⟨expected, hexpected⟩
              have hfirst : (spelled names prefixSymbols)[compared.val]? = some (names expected.val) := by
                rw [spelled, List.getElem?_map, List.getElem?_eq_getElem hi, ← hexpected]
                rfl
              have hmax : prefixSymbols.val.length ≤ Usize.max := prefixSymbols.property
              step with Usize.add_spec (x := compared) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
              have hn : next.val ≤ (spelled names prefixSymbols).length := by omega
              have hd : prefixSymbols.val.length - next.val < prefixSymbols.val.length - compared.val := by omega
              have hnextWork : budget.val - more.val ≤ next.val * (target.path.root.val + 1) := hnext.symm ▸ hstepWork
              split
              · have hneq : names expected.val ≠ names symbol.val := by
                  intro hh
                  have := hNames hh
                  scalar_tac
                have hbad : (spelled names prefixSymbols)[compared.val]? ≠ word[compared.val]? := by
                  rw [hfirst, hseen]
                  exact fun heq => hneq (Option.some.inj heq)
                rw [WP.spec_ok]
                exact ⟨hm, hn, hnextWork, compared.val, hnext, hprevious, hbad⟩
              · have hsame : expected.val = symbol.val := by scalar_tac
                have hh : (spelled names prefixSymbols)[compared.val]? = word[compared.val]? := by
                  rw [hfirst, hseen, hsame]
                have hcheck : Agrees (spelled names prefixSymbols) word next.val := hnext.symm ▸ hprevious.succ hh
                rw [WP.spec_ok]
                exact ⟨⟨hn, hcheck, hm, hnextWork⟩, hd⟩
      · have he : compared.val = (spelled names prefixSymbols).length := by
          rw [hlen]
          scalar_tac
        rw [WP.spec_ok]
        exact ⟨hroom, hindex, hwork, he, he ▸ hprevious⟩
    · exact ⟨Nat.zero_le _, Agrees.zero _ _, le_rfl, by simp⟩
  unfold context_prefix.scan
  step with inner as ⟨status, compared, remaining, hscan⟩
  exact hscan

end RwLogVerified.ContextPrefix
