import RwLogVerified.GuardCoverage

open Aeneas Aeneas.Std Result RwLog rwlog_certificate

namespace RwLogVerified.SpanFusion

open Images (ArenaAt Node substitution)
open Rows (RowAt decode)
open GuardCoverage (ExactGuards)

/-- All slots that affect the denotation of a span, including guard-only slots. -/
def slots (s : RwLog.Span) : List Nat :=
  s.l.vars ++ s.r.vars ++ s.c.flatMap Term.vars

/-- Grounding the image of each used slot realizes the premise valuation. -/
def Realizes (s : RwLog.Span) (images : Nat → Pat)
    (resultValues premiseValues : Nat → GTerm) : Prop :=
  ∀ slot ∈ slots s, (images slot).bind resultValues = premiseValues slot

/-- Equality of the checked slot images suffices for all endpoint and guard variables. -/
theorem realizes_of_slot_images {term : Usize → Pat} {premise output : rows.Span}
    {witness : rows.RowImages} {values premiseValues : Nat → GTerm}
    (checked : RowAt term premise output witness)
    (realize : ∀ (i : Nat) (leaf : Image) (slot : Nat),
      witness.images.val[i]? = some leaf → leaf.reason = .Slot →
      term leaf.template = .var slot → (term leaf.output).bind values = premiseValues slot) :
    Realizes (decode term premise) (substitution witness.slots term) values premiseValues := by
  intro slot appears
  have members : slot ∈ (premise.left :: premise.right :: premise.guards.val).flatMap
      (fun id => (term id).vars) := by
    simpa [slots, decode, List.flatMap_map, Function.comp_def, List.append_assoc] using appears
  obtain ⟨template, present, used⟩ := List.mem_flatMap.mp members
  obtain ⟨i, leaf, found, why, decoded, binding⟩ := checked.support template present slot used
  rw [substitution, binding]
  exact realize i leaf slot found why decoded

/-- All compatible pairs of premise valuations factor through the result images
for intersection. The valuations of the two premises have separate scopes. -/
def MeetGenerality (term : Usize → Pat) (left right : rows.Span) (lw rw : rows.RowImages) : Prop :=
  ∀ lv rv : Nat → GTerm,
    (term left.left).bind lv = (term right.left).bind rv →
    (term left.right).bind lv = (term right.right).bind rv →
    ∃ values : Nat → GTerm,
      Realizes (decode term left) (substitution lw.slots term) values lv ∧
      Realizes (decode term right) (substitution rw.slots term) values rv

/-- For composition, compatible valuations agree at the shared middle. -/
def ComposeGenerality (term : Usize → Pat) (left right : rows.Span) (lw rw : rows.RowImages) : Prop :=
  ∀ lv rv : Nat → GTerm,
    (term left.right).bind lv = (term right.left).bind rv →
    ∃ values : Nat → GTerm,
      Realizes (decode term left) (substitution lw.slots term) values lv ∧
      Realizes (decode term right) (substitution rw.slots term) values rv

private theorem Realizes.bind_left {s : RwLog.Span} {images : Nat → Pat} {values premise : Nat → GTerm}
    (h : Realizes s images values premise) :
    s.l.bind (fun slot => (images slot).bind values) = s.l.bind premise :=
  Term.bind_congr fun slot member => h slot (by simp [slots, member])

private theorem Realizes.bind_right {s : RwLog.Span} {images : Nat → Pat} {values premise : Nat → GTerm}
    (h : Realizes s images values premise) :
    s.r.bind (fun slot => (images slot).bind values) = s.r.bind premise :=
  Term.bind_congr fun slot member => h slot (by simp [slots, member])

private theorem Realizes.holds {s : RwLog.Span} {images : Nat → Pat} {values premise : Nat → GTerm}
    (h : Realizes s images values premise) {M : Interp} (premiseHolds : ∀ guard ∈ s.c, guard.bind premise ∈ M) :
    ∀ guard ∈ s.c, guard.bind (fun slot => (images slot).bind values) ∈ M := by
  intro guard member
  have same : guard.bind (fun slot => (images slot).bind values) = guard.bind premise :=
    Term.bind_congr fun slot used =>
      h slot (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨guard, member, used⟩)))
  rw [same]
  exact premiseHolds guard member

/-- Factorizing any two matching premise valuations yields a result valuation.
Exact guard coverage transfers their independently grounded guard stores. -/
theorem intersection_reverse {term : Usize → Pat} {left right result : rows.Span} {lw rw : rows.RowImages}
    (leftAt : RowAt term left result lw) (rightAt : RowAt term right result rw)
    (guards : ExactGuards (decode term left) (decode term right) (decode term result)
      (substitution lw.slots term) (substitution rw.slots term))
    (general : MeetGenerality term left right lw rw) (M : Interp) :
    (decode term left).denAt M ∩ (decode term right).denAt M ⊆ (decode term result).denAt M := by
  rintro pair ⟨⟨lv, leftL, leftR, leftHolds⟩, ⟨rv, rightL, rightR, rightHolds⟩⟩
  obtain ⟨values, realizeLeft, realizeRight⟩ := general lv rv (leftL.symm.trans rightL) (leftR.symm.trans rightR)
  refine ⟨values, ?_, ?_, (guards.holds_iff M values).mpr
    ⟨realizeLeft.holds leftHolds, realizeRight.holds rightHolds⟩⟩
  · change pair.1 = (term result.left).bind values
    rw [leftAt.left, Term.bind_bind]
    exact leftL.trans realizeLeft.bind_left.symm
  · change pair.2 = (term result.right).bind values
    rw [rightAt.right, Term.bind_bind]
    exact rightR.trans realizeRight.bind_right.symm

/-- Any composed pair has a concrete intermediate value, providing the single
compatibility premise required of the factorization witness. -/
theorem composition_reverse {term : Usize → Pat} {left right result : rows.Span} {middle : Usize}
    {lw rw : rows.RowImages}
    (leftAt : RowAt term left {result with right := middle} lw)
    (rightAt : RowAt term right {result with left := middle} rw)
    (guards : ExactGuards (decode term left) (decode term right) (decode term result)
      (substitution lw.slots term) (substitution rw.slots term))
    (general : ComposeGenerality term left right lw rw) (M : Interp) :
    PRel.comp ((decode term left).denAt M) ((decode term right).denAt M) ⊆ (decode term result).denAt M := by
  rintro pair ⟨_, ⟨lv, leftL, leftR, leftHolds⟩, ⟨rv, rightL, rightR, rightHolds⟩⟩
  obtain ⟨values, realizeLeft, realizeRight⟩ := general lv rv (leftR.symm.trans rightL)
  refine ⟨values, ?_, ?_, (guards.holds_iff M values).mpr
    ⟨realizeLeft.holds leftHolds, realizeRight.holds rightHolds⟩⟩
  · change pair.1 = (term result.left).bind values
    rw [show term result.left = _ from leftAt.left, Term.bind_bind]
    exact leftL.trans realizeLeft.bind_left.symm
  · change pair.2 = (term result.right).bind values
    rw [show term result.right = _ from rightAt.right, Term.bind_bind]
    exact rightR.trans realizeRight.bind_right.symm

/-- Successful native row and guard checks, together with factorization,
certify exact symbolic intersection for any interpretation. -/
theorem intersection_exact_spec (nodes : Slice Node) (left right result : rows.Span)
    (lw rw : rows.RowImages) (backlinks : Slice rows.GuardBacklink) {spell : Usize → Sym} {term : Usize → Pat}
    (arena : ArenaAt nodes spell term) (general : MeetGenerality term left right lw rw)
    (accepted : rows.check_intersection nodes left right result lw rw = .ok true) (M : Interp) :
    rows.check_guard_coverage result lw.guards rw.guards backlinks ⦃ covered => covered = true →
      (decode term result).denAt M = (decode term left).denAt M ∩ (decode term right).denAt M ⦄ := by
  have forward := Rows.check_intersection_spec nodes left right result lw rw arena M
  rw [accepted, WP.spec_ok] at forward
  apply WP.spec_mono (GuardCoverage.intersection_coverage_spec nodes left right result lw rw backlinks arena accepted)
  intro _ coverage yes
  obtain ⟨leftAt, rightAt, guards⟩ := coverage yes
  exact le_antisymm (forward rfl) (intersection_reverse leftAt rightAt guards general M)

/-- Successful native row and guard checks, together with factorization,
certify exact symbolic composition for any interpretation. -/
theorem composition_exact_spec (nodes : Slice Node) (left right result : rows.Span) (middle : Usize)
    (lw rw : rows.RowImages) (backlinks : Slice rows.GuardBacklink) {spell : Usize → Sym} {term : Usize → Pat}
    (arena : ArenaAt nodes spell term) (general : ComposeGenerality term left right lw rw)
    (accepted : rows.check_composition nodes left right result middle lw rw = .ok true) (M : Interp) :
    rows.check_guard_coverage result lw.guards rw.guards backlinks ⦃ covered => covered = true →
      (decode term result).denAt M = PRel.comp ((decode term left).denAt M) ((decode term right).denAt M) ⦄ := by
  have forward := Rows.check_composition_spec nodes left right result middle lw rw arena M
  rw [accepted, WP.spec_ok] at forward
  apply WP.spec_mono
    (GuardCoverage.composition_coverage_spec nodes left right result middle lw rw backlinks arena accepted)
  intro _ coverage yes
  obtain ⟨leftAt, rightAt, guards⟩ := coverage yes
  exact le_antisymm (forward rfl) (composition_reverse leftAt rightAt guards general M)

end RwLogVerified.SpanFusion
