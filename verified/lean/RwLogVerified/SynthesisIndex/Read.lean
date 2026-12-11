import RwLogVerified.SynthesisIndex.Build

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.SynthesisIndex

open RwLog.Optimized.Synthesis (Atom Syntax Provenance)
open RwLog.Optimized.SynthesisIndex (Index)

abbrev Token := synthesis_index.Token

/-- Prefix syntax preserves the constructors and exact environment slot in the
selected source program. -/
inductive Encodes {slots : Nat} : Syntax slots → List Token → Prop where
  | atom {raw : NativeAtom} {value : Atom slots} : atom slots raw = .ok value →
      Encodes (.atom value) [.Atom raw]
  | add {l r : Syntax slots} {left right : List Token} : Encodes l left → Encodes r right →
      Encodes (.add l r) (.Add :: (left ++ right))

theorem children_ok {slots : Nat} {model : List (Index slots)} {left right : Usize}
    {l r : Index slots} (h : children model left right = .ok (l, r)) :
    model[left.val]? = some l ∧ model[right.val]? = some r := by
  unfold children at h
  cases hl : model[left.val]? with
  | none => simp [hl] at h
  | some a =>
    cases hr : model[right.val]? with
    | none => simp [hl, hr] at h
    | some b =>
      simp only [hl, hr, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩

private theorem describe_children {slots : Nat} {model : List (Index slots)} {left right : Usize}
    {build : Index slots → Index slots → Index slots} {idx : Index slots}
    (h : (children model left right).map (fun (a, b) => build a b) = .ok idx) :
    ∃ l r, model[left.val]? = some l ∧ model[right.val]? = some r ∧ idx = build l r := by
  cases hc : children model left right with
  | error error => simp [hc, Except.map] at h
  | ok pair =>
    obtain ⟨l, r⟩ := pair
    obtain ⟨hl, hr⟩ := children_ok hc
    exact ⟨l, r, hl, hr, by simpa only [hc, Except.map, Except.ok.injEq] using h.symm⟩

theorem RowsAt.plan {slots limit : Nat} {rows : List Row} {model : List (Index slots)}
    (h : RowsAt limit rows model) {id : Nat} {idx : Index slots}
    (hi : model[id]? = some idx) :
    ∃ hb : id < rows.length, describe model rows[id].node = .ok idx ∧
      rows[id].count.val = idx.count ∧ idx.count ≤ limit := by
  have hb := (List.getElem?_eq_some_iff.1 hi).1
  rw [← h.length_eq] at hb
  obtain ⟨found, hf, hp, hc, hl⟩ := h.entry_isSome id hb
  rw [hi] at hf
  cases hf
  exact ⟨hb, hp, hc, hl⟩

private theorem describe_exact {slots : Nat} {model : List (Index slots)} {node : Node}
    {idx : Index slots} (h : ∀ x ∈ model, x.ExactCount) (hd : describe model node = .ok idx) :
    idx.ExactCount := by
  cases node with
  | Empty =>
    have he : idx = empty slots := by simpa [describe] using hd.symm
    subst idx
    intro i
    simp [empty]
  | Atom raw =>
    cases ha : atom slots raw with
    | error error => simp [describe, Except.map, ha] at hd
    | ok a =>
      have he : idx = one a := by simpa [describe, Except.map, ha] using hd.symm
      subst idx
      intro i
      cases i <;> simp [one, RwLog.Optimized.SynthesisIndex.singleton]
  | Sum l r =>
    obtain ⟨a, b, ha, hb, rfl⟩ := describe_children (build := sum) hd
    have hexA := h a (List.mem_of_getElem? ha)
    have hexB := h b (List.mem_of_getElem? hb)
    intro i
    change (if i < a.count then a.read i else b.read (i - a.count)).isSome = true ↔ i < a.count + b.count
    split
    · rw [hexA]
      omega
    · rw [hexB]
      omega
  | Product l r =>
    obtain ⟨a, b, ha, hb, rfl⟩ := describe_children (build := product) hd
    have hexA := h a (List.mem_of_getElem? ha)
    have hexB := h b (List.mem_of_getElem? hb)
    intro i
    unfold product RwLog.Optimized.SynthesisIndex.product
    dsimp only
    split
    · rename_i inside
      have positive : 0 < b.count := by
        by_contra! zero
        have hz : b.count = 0 := by omega
        simp [hz] at inside
      have hleft := (hexA _).2 ((Nat.div_lt_iff_lt_mul positive).2 inside)
      have hright := (hexB _).2 (Nat.mod_lt i positive)
      cases ha : a.read (i / b.count) <;> cases hb : b.read (i % b.count) <;> simp_all
    · simp_all

theorem RowsAt.exact {slots limit : Nat} {rows : List Row} {model : List (Index slots)}
    (h : RowsAt limit rows model) : ∀ idx ∈ model, idx.ExactCount := by
  induction h with
  | nil => simp
  | snoc _ hd _ _ ih =>
    intro idx hm
    rcases List.mem_append.1 hm with hm | hm
    · exact ih idx hm
    · rw [List.mem_singleton] at hm
      subst idx
      exact describe_exact ih hd

private theorem read_node_spec (rows : Slice Row) (id : Usize) (hb : id.val < rows.val.length) :
    synthesis_index.read_node rows id ⦃ out => out = rows.val[id.val].node ⦄ := by
  unfold synthesis_index.read_node
  step with Slice.index_usize_spec rows id hb as ⟨row, hrow⟩
  rw [hrow]

def PushCheck (before after : Vec Token) (token : Token) (limit : Usize)
    (out : core.result.Result Unit Error) : Prop :=
  after.val.length ≤ limit.val ∧
  match out with
  | .Ok _ => after.val = before.val ++ [token]
  | .Err error => error = .TokenLimit ∧ after = before

private theorem push_token_spec (buffer : Vec Token) (token : Token) (limit : Usize)
    (hb : buffer.val.length ≤ limit.val) (hc : limit.val < Usize.max) :
    synthesis_index.push_token buffer token limit ⦃ out after => PushCheck buffer after token limit out ⦄ := by
  unfold synthesis_index.push_token
  dsimp only
  split
  · rw [WP.spec_ok]
    exact ⟨hb, rfl, rfl⟩
  · rename_i hl
    have hpush : buffer.val.length < Usize.max := by omega
    step with Vec.push_spec buffer token hpush as ⟨after, he⟩
    exact ⟨by simp [he]; scalar_tac, he⟩

def ReadCapacity (error : Error) : Prop :=
  error = .DepthLimit ∨ error = .VisitLimit ∨ error = .TokenLimit

def Emitted {slots : Nat} (idx : Index slots) (ordinal : U128) (before after : Vec Token)
    (visits remaining tokenLimit : Usize) (out : core.result.Result Unit Error) : Prop :=
  remaining.val ≤ visits.val ∧ after.val.length ≤ tokenLimit.val ∧
  match out with
  | .Ok _ => ∃ program tokens, idx.read ordinal.val = some program ∧
      Encodes program tokens ∧ after.val = before.val ++ tokens
  | .Err error => ReadCapacity error

private theorem emitted_atom {slots : Nat} (idx : Index slots) (raw : NativeAtom)
    (ordinal : U128) (before after : Vec Token) (visits remaining tokenLimit : Usize)
    (out : core.result.Result Unit Error) (h : describe (slots := slots) [] (.Atom raw) = .ok idx)
    (hi : ordinal.val < idx.count) (hv : remaining.val ≤ visits.val)
    (hp : PushCheck before after (.Atom raw) tokenLimit out) :
    Emitted idx ordinal before after visits remaining tokenLimit out := by
  refine ⟨hv, hp.1, ?_⟩
  cases out with
  | Err error => exact Or.inr (Or.inr hp.2.1)
  | Ok _ =>
    cases ha : atom slots raw with
    | error error => simp [describe, Except.map, ha] at h
    | ok a =>
      have he : idx = one a := by simpa [describe, Except.map, ha] using h.symm
      subst idx
      have hz : ordinal.val = 0 := by
        change ordinal.val < 1 at hi
        omega
      exact ⟨.atom a, [.Atom raw], by simp [one, RwLog.Optimized.SynthesisIndex.singleton, hz], .atom ha, hp.2⟩

/-- Every selected row contributes to the bounded visit counter. Success
appends only this ordinal's source syntax to the temporary token buffer. -/
theorem emit_spec {slots cap : Nat} (rows : Slice Row) (model : List (Index slots))
    (id : Usize) (idx : Index slots) (ordinal : U128) (depth visits : Usize)
    (buffer : Vec Token) (tokenLimit : Usize) (hrows : RowsAt cap rows.val model)
    (hroot : model[id.val]? = some idx) (hi : ordinal.val < idx.count)
    (hbuf : buffer.val.length ≤ tokenLimit.val) (htcap : tokenLimit.val < Usize.max) :
    synthesis_index.emit rows id ordinal depth visits buffer tokenLimit ⦃ out remaining after =>
      Emitted idx ordinal buffer after visits remaining tokenLimit out ⦄ := by
  generalize hd : depth.val = d
  induction d using Nat.strong_induction_on generalizing id idx ordinal depth visits buffer with
  | h d ih =>
    rw [synthesis_index.emit]
    split
    · rw [WP.spec_ok]
      exact ⟨le_rfl, hbuf, Or.inl rfl⟩
    · rename_i hdepth
      split
      · rw [WP.spec_ok]
        exact ⟨le_rfl, hbuf, Or.inr (Or.inl rfl)⟩
      · rename_i hv
        step with Usize.sub_spec (x := visits) (y := 1#usize) (by scalar_tac) as ⟨remaining, hr⟩
        have hrem : remaining.val ≤ visits.val := by scalar_tac
        obtain ⟨hbound, hplan, _, _⟩ := hrows.plan hroot
        step with read_node_spec rows id hbound as ⟨node, hnode⟩
        rw [← hnode] at hplan
        cases node <;> dsimp only
        case Empty =>
          have he : idx = empty slots := by simpa [describe] using hplan.symm
          subst idx
          exact False.elim (Nat.not_lt_zero _ hi)
        case Atom raw =>
          have hsrc : describe (slots := slots) [] (.Atom raw) = .ok idx := hplan
          cases raw <;> dsimp only
          case Zero =>
            step with push_token_spec buffer (.Atom .Zero) tokenLimit hbuf htcap as ⟨out, after, hp⟩
            exact emitted_atom idx .Zero ordinal buffer after visits remaining tokenLimit out hsrc hi hrem hp
          case Argument =>
            step with push_token_spec buffer (.Atom .Argument) tokenLimit hbuf htcap as ⟨out, after, hp⟩
            exact emitted_atom idx .Argument ordinal buffer after visits remaining tokenLimit out hsrc hi hrem hp
          case Environment i =>
            step with push_token_spec buffer (.Atom (.Environment i)) tokenLimit hbuf htcap as ⟨out, after, hp⟩
            exact emitted_atom idx (.Environment i) ordinal buffer after visits remaining tokenLimit out hsrc hi hrem hp
        case Sum left right =>
          obtain ⟨l, r, hl, hright, rfl⟩ := describe_children (build := sum) hplan
          obtain ⟨hle, _, hcount, _⟩ := hrows.plan hl
          step with Slice.index_usize_spec rows left hle as ⟨lrow, hread⟩
          have hleftCount : lrow.count.val = l.count := hread ▸ hcount
          change ordinal.val < l.count + r.count at hi
          split
          · rename_i hlt
            have hord : ordinal.val < l.count := by scalar_tac
            step with Usize.sub_spec (x := depth) (y := 1#usize) (by scalar_tac) as ⟨less, hless⟩
            have hstep : less.val < d := by scalar_tac
            step with ih less.val hstep left l ordinal less remaining buffer hl hord hbuf rfl
              as ⟨out, rest, after, hstate⟩
            refine ⟨hstate.1.trans hrem, hstate.2.1, ?_⟩
            cases out with
            | Err _ => exact hstate.2.2
            | Ok _ =>
              obtain ⟨prog, tokens, hresult, hencode, hafter⟩ := hstate.2.2
              exact ⟨prog, tokens, by simpa [sum, RwLog.Optimized.SynthesisIndex.append, hord] using hresult,
                hencode, hafter⟩
          · rename_i hge
            have hord : ¬ordinal.val < l.count := by scalar_tac
            step with U128.sub_spec (x := ordinal) (y := lrow.count) (by scalar_tac) as ⟨offset, hoffset⟩
            have hval : offset.val = ordinal.val - l.count := by rwa [hleftCount] at hoffset
            have hvalid : offset.val < r.count := by omega
            step with Usize.sub_spec (x := depth) (y := 1#usize) (by scalar_tac) as ⟨less, hless⟩
            have hstep : less.val < d := by scalar_tac
            step with ih less.val hstep right r offset less remaining buffer hright hvalid hbuf rfl
              as ⟨out, rest, after, hstate⟩
            refine ⟨hstate.1.trans hrem, hstate.2.1, ?_⟩
            cases out with
            | Err _ => exact hstate.2.2
            | Ok _ =>
              obtain ⟨prog, tokens, hresult, hencode, hafter⟩ := hstate.2.2
              exact ⟨prog, tokens, by simpa [sum, RwLog.Optimized.SynthesisIndex.append, hord, hval] using hresult,
                hencode, hafter⟩
        case Product left right =>
          obtain ⟨l, r, hl, hright, rfl⟩ := describe_children (build := product) hplan
          obtain ⟨hri, _, hcount, _⟩ := hrows.plan hright
          step with Slice.index_usize_spec rows right hri as ⟨rrow, hread⟩
          have hrightCount : rrow.count.val = r.count := hread ▸ hcount
          change ordinal.val < l.count * r.count at hi
          have hpositive : 0 < r.count := by
            by_contra! h
            have hz : r.count = 0 := by omega
            simp [hz] at hi
          step with push_token_spec buffer .Add tokenLimit hbuf htcap as ⟨out, started, hstarted⟩
          cases out with
          | Err err =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual, WP.spec_ok]
            exact ⟨hrem, hstarted.1, Or.inr (Or.inr hstarted.2.1)⟩
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            step with U128.div_spec (x := ordinal) (y := rrow.count) (by scalar_tac) as ⟨leftOrdinal, hlord⟩
            have hlval : leftOrdinal.val = ordinal.val / r.count := by rwa [hrightCount] at hlord
            have hlin : leftOrdinal.val < l.count := by
              rw [hlval]
              exact (Nat.div_lt_iff_lt_mul hpositive).2 hi
            step with Usize.sub_spec (x := depth) (y := 1#usize) (by scalar_tac) as ⟨less, hless⟩
            have hstep : less.val < d := by scalar_tac
            step with ih less.val hstep left l leftOrdinal less remaining started hl hlin hstarted.1 rfl
              as ⟨leftOut, leftRemaining, leftBuffer, hleft⟩
            cases leftOut with
            | Err err =>
              simp only [bind_ok, residual, WP.spec_ok]
              exact ⟨hleft.1.trans hrem, hleft.2.1, hleft.2.2⟩
            | Ok _ =>
              simp only [bind_ok]
              obtain ⟨leftProgram, leftTokens, hlprogram, hltokens, hlbuffer⟩ := hleft.2.2
              step with U128.rem_spec (x := ordinal) (y := rrow.count) (by scalar_tac)
                as ⟨rightOrdinal, hrord⟩
              have hrval : rightOrdinal.val = ordinal.val % r.count := by rwa [hrightCount] at hrord
              have hrin : rightOrdinal.val < r.count := by rw [hrval]; exact Nat.mod_lt _ hpositive
              step with ih less.val hstep right r rightOrdinal less leftRemaining leftBuffer
                hright hrin hleft.2.1 rfl as ⟨rightOut, rest, after, hrightOut⟩
              refine ⟨hrightOut.1.trans (hleft.1.trans hrem), hrightOut.2.1, ?_⟩
              cases rightOut with
              | Err _ => exact hrightOut.2.2
              | Ok _ =>
                obtain ⟨rightProgram, rightTokens, hrprogram, hrtokens, hrbuffer⟩ := hrightOut.2.2
                refine ⟨.add leftProgram rightProgram, .Add :: (leftTokens ++ rightTokens), ?_,
                  .add hltokens hrtokens, ?_⟩
                · change (if ordinal.val < l.count * r.count then
                    (do
                      let a ← l.read (ordinal.val / r.count)
                      let b ← r.read (ordinal.val % r.count)
                      some (Syntax.add a b)) else none) = _
                  rw [← hlval, ← hrval]
                  simp [hi, hlprogram, hrprogram]
                · rw [hrbuffer, hlbuffer, hstarted.2]
                  simp [List.append_assoc]

end RwLogVerified.SynthesisIndex
