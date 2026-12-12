import RwLogVerified.DirectReference.ReadScope
import RwLogVerified.DirectTerm.Expansion

/-! The actual source or solved inspection strictly decreases along delayed
links and application edges. The same immutable input term can be resumed
after output arena growth. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_certificate.rwlog_term
open Runtime.Term (Node View TermAt HeadAt ViewRank RankedEnv)

inductive ReadOrder (ctx : ReadContext) : (View → Nat) → Prop where
  | source (kind : ctx.scope = .Source) : ReadOrder ctx (fun view => 3 ^ view.term.val)
  | solved (bank : alloc.vec.Vec (Option View)) (rank : View → Nat)
      (kind : ctx.scope = .Solved bank)
      (ordered : ∀ v, Runtime.Term.ValidView ctx.base ctx.spell bank.val.length v →
        ViewRank ctx.base ctx.spell bank.deref v (rank v)) : ReadOrder ctx rank

theorem ordered_solver_readback (ctx : ReadContext) (bank : alloc.vec.Vec (Option View))
    (scope : ctx.scope = .Solved bank) (ranked : RankedEnv ctx.base ctx.spell bank.val.length bank.val ctx.subst) :
    ∃ rank, ReadOrder ctx rank := by
  have rankedDeref : RankedEnv ctx.base ctx.spell bank.deref.val.length bank.deref.val ctx.subst := by
    simpa only [Runtime.Term.deref_list] using ranked
  obtain ⟨rank, views⟩ := Runtime.Term.ranked_views rankedDeref
  exact ⟨rank, .solved bank rank scope (by simpa only [Runtime.Term.ValidView, Runtime.Term.deref_list] using views)⟩

theorem ReadOrder.positive {ctx : ReadContext} {rank : View → Nat} {v : View} {pat : Pat}
    (order : ReadOrder ctx rank) (source : ctx.Input v pat) : 0 < rank v := by
  cases order with
  | source _ => exact Nat.pow_pos (by decide)
  | solved bank _ kind ordered =>
    rw [ReadContext.Input, kind] at source
    obtain ⟨t, termAt, _⟩ := source
    exact (ordered _ ⟨t, termAt⟩).positive

def HeadWork (rank : View → Nat) (root : View) : Option view.Hop → Prop
  | some (.Link next) => rank next < rank root
  | some (.Ready (.App left right)) => rank left + rank right < rank root
  | _ => True

private theorem old_head {ctx : ReadContext} {nodes : Slice Node} {width : Nat} {v : View} {head : view.Head}
    (retained : Keeps ctx.base nodes) (source : Runtime.Term.ValidView ctx.base ctx.spell width v)
    (current : HeadAt nodes width v head) : HeadAt ctx.base width v head := by
  obtain ⟨original, known⟩ := Runtime.Term.valid_head source
  rw [Runtime.Term.head_unique current (head_kept retained known)]
  exact known

/-- Both the raw source decoder and the live binding hop expose edges that
strictly decrease the protected readback work rank. -/
theorem inspect_order_spec (ctx : ReadContext) (nodes : Slice Node) (v : View) (p : Pat)
    (rank : View → Nat) (order : ReadOrder ctx rank) (retained : Keeps ctx.base nodes)
    (input : ctx.Input v p) : ctx.scope.inspect ctx.source nodes v ⦃ report => HeadWork rank v report ⦄ := by
  cases order with
  | source kind =>
    rw [ReadContext.Input, kind] at input
    obtain ⟨raw, exactTerm, ignored⟩ := input
    clear ignored
    simp only [readback.Scope.inspect, kind, readback.source_head, Runtime.Term.slice_get_list]
    cases exactTerm with
    | var stored =>
      rw [stored, bind_ok]
      rename_i index
      change (do
        let h ← ok (some (view.Head.Var index))
        match h with
        | none => ok none
        | some head => ok (some (view.Hop.Ready head))) ⦃ result => HeadWork _ v result ⦄
      simp only [bind_ok, WP.spec_ok, HeadWork]
    | sym stored spellingAt =>
      rw [stored, bind_ok]
      rename_i index spelling
      change (do
        let h ← ok (some (view.Head.Sym index))
        match h with
        | none => ok none
        | some head => ok (some (view.Hop.Ready head))) ⦃ result => HeadWork _ v result ⦄
      simp only [bind_ok, WP.spec_ok, HeadWork]
    | app stored leftBefore rightBefore fn arg =>
      rw [stored, bind_ok]
      rename_i left right fnRaw argRaw
      change (do
        let h ← if left < v.term then
          if right < v.term then ok (some (view.Head.App ⟨left, 0#usize⟩ ⟨right, 0#usize⟩)) else ok none
          else ok none
        match h with
        | none => ok none
        | some head => ok (some (view.Hop.Ready head))) ⦃ result => HeadWork _ v result ⦄
      simp only [leftBefore, rightBefore, ite_true, bind_ok, WP.spec_ok, HeadWork]
      let smaller := v.term.val - 1
      have enough : smaller + 1 = v.term.val := by dsimp [smaller]; scalar_tac
      have leftBound : left.val ≤ smaller := by dsimp [smaller]; scalar_tac
      have rightBound : right.val ≤ smaller := by dsimp [smaller]; scalar_tac
      have leLeft := Nat.pow_le_pow_right (by decide : 0 < 3) leftBound
      have leRight := Nat.pow_le_pow_right (by decide : 0 < 3) rightBound
      have positive : 0 < 3 ^ smaller := Nat.pow_pos (by decide)
      rw [← enough, Nat.pow_succ]
      omega
  | solved bank rank kind ordered =>
    rw [ReadContext.Input, kind] at input
    obtain ⟨p, raw, _⟩ := input
    have original : Runtime.Term.ValidView ctx.base ctx.spell bank.val.length v := ⟨p, raw⟩
    have originalDeref : Runtime.Term.ValidView ctx.base ctx.spell bank.deref.val.length v := by
      simpa only [Runtime.Term.deref_list] using original
    have work := ordered v original
    simp only [readback.Scope.inspect, kind]
    step with Runtime.Term.hop_spec nodes bank.deref v as ⟨outcome, actual⟩
    cases outcome with
    | Err error => exact (WP.spec_ok _).mpr trivial
    | Ok hop =>
      cases hop with
      | Link next =>
        obtain ⟨index, root, value⟩ := actual
        have previous := old_head retained originalDeref root
        obtain ⟨estimate, lower, represented⟩ := work.hop_lt ⟨index, previous, value⟩
        have admitted : Runtime.Term.ValidView ctx.base ctx.spell bank.val.length next := by
          obtain ⟨term, _, termAt, _⟩ := represented
          rw [← Runtime.Term.deref_list bank]
          exact ⟨term, termAt⟩
        have exactRank := (ordered _ admitted).unique represented
        exact (WP.spec_ok _).mpr (show rank next < rank v by omega)
      | Ready head =>
        cases head with
        | Var _ | Sym _ => exact (WP.spec_ok _).mpr trivial
        | App left right =>
          obtain ⟨first, second, leftAt, rightAt, size⟩ :=
            work.app_sum (old_head retained originalDeref actual.1)
          have leftValid : Runtime.Term.ValidView ctx.base ctx.spell bank.val.length left := by
            obtain ⟨term, _, fn, _⟩ := leftAt
            rw [← Runtime.Term.deref_list bank]
            exact ⟨term, fn⟩
          have rightValid : Runtime.Term.ValidView ctx.base ctx.spell bank.val.length right := by
            obtain ⟨term, _, arg, _⟩ := rightAt
            rw [← Runtime.Term.deref_list bank]
            exact ⟨term, arg⟩
          have a := (ordered _ leftValid).unique leftAt
          have b := (ordered _ rightValid).unique rightAt
          exact (WP.spec_ok _).mpr (show rank left + rank right < rank v by omega)

end RwLogVerified.DirectReference
