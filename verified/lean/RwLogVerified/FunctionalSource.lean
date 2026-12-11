import RwLog.Optimized.Functional
import RwLogVerified.FinitePlan

/-!
# Checked functionality and domain coverage at the source boundary

The two rewrites have different evidence. A functional shared-input join
becomes a diagonal image computed with one call. An existential test
disappears only when its diagonal guard lies inside the call's domain.
-/

open Aeneas Aeneas.Std Result
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.FunctionalSource

open RwLog.Optimized.Functional (IsFunctional checkSpan checkSpan_sound)
open rwlog_core.functional_source

variable {nm : Option Nat → Sym} {names : Nat → Name}

def topSpan : Span := ⟨.var 0, .var 1, []⟩

def guardSpan (pattern : Pat) : Span := ⟨pattern, pattern, []⟩

def identitySpan : Span := guardSpan (.var 0)

def sharedInput (key : Name) : Rel := .seq (.conv (.call key)) (.call key)

def diagonalImage (key : Name) : Rel :=
  .and (.seq (.conv (.call key)) (.span topSpan)) (.span identitySpan)

def guardedTest (key : Name) (guard : Pat) : Rel :=
  .and (.span (guardSpan guard)) (.seq (.call key) (.span topSpan))

def domain (pattern : Pat) : Set GTerm := {ground | ∃ assignment, ground = pattern.bind assignment}

def coversInput (input guard : Pat) : Prop :=
  (∃ index, input = .var index) ∨ input = guard

def Covers (relation : PRel) (guard : Pat) : Prop :=
  ∀ ground ∈ domain guard, ∃ output, (ground, output) ∈ relation

private theorem top_exact (M : Interp) : topSpan.denAt M = Set.univ := by
  ext pair
  constructor
  · intro _
    trivial
  · intro _
    refine ⟨fun i => if i = 0 then pair.1 else pair.2, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · simp [topSpan]

private theorem guard_exact (M : Interp) (guard : Pat) (pair : GTerm × GTerm) :
    pair ∈ (guardSpan guard).denAt M ↔ pair.1 = pair.2 ∧ pair.1 ∈ domain guard := by
  constructor
  · rintro ⟨σ, hl, hr, _⟩
    exact ⟨hl.trans hr.symm, σ, hl⟩
  · rintro ⟨he, σ, hl⟩
    exact ⟨σ, hl, he.symm.trans hl, fun _ h => (List.not_mem_nil h).elim⟩

private theorem identity_exact (M : Interp) :
    identitySpan.denAt M = {pair : GTerm × GTerm | pair.1 = pair.2} := by
  ext pair
  rw [identitySpan, guard_exact]
  exact ⟨And.left, fun he => ⟨he, fun _ => pair.1, rfl⟩⟩

/-- Two calls with the same input and separate outputs become a single
image call and equality of the visible outputs. -/
theorem fuse_exact (P : Program) (key : Name) (hf : IsFunctional (P.pairs (.call key))) :
    P.pairs (sharedInput key) = P.pairs (diagonalImage key) := by
  change (P.pairs (.call key)).inv.comp (P.pairs (.call key)) =
    ((P.pairs (.call key)).inv.comp (topSpan.denAt P.sorts.interp)) ∩ identitySpan.denAt P.sorts.interp
  rw [top_exact, identity_exact]
  ext pair
  constructor
  · rintro ⟨middle, hl, hr⟩
    exact ⟨⟨middle, hl, trivial⟩, hf hl hr⟩
  · rintro ⟨⟨middle, hl, _⟩, he⟩
    have he' : pair.1 = pair.2 := he
    exact ⟨middle, hl, he' ▸ hl⟩

/-- The existential witness is constructed for each guarded input,
independently of functionality. -/
theorem span_covers (M : Interp) (source : Span) (guard : Pat)
    (hc : source.c = []) (hi : coversInput source.l guard) :
    Covers (source.denAt M) guard := by
  rintro ground ⟨σ, hground⟩
  rcases hi with ⟨index, hv⟩ | he
  · let assign : Nat → GTerm := fun _ => ground
    refine ⟨source.r.bind assign, assign, ?_, rfl, ?_⟩
    · change ground = source.l.bind assign
      rw [hv]
      rfl
    · intro c hc'
      rw [hc] at hc'
      exact (List.not_mem_nil hc').elim
  · refine ⟨source.r.bind σ, σ, ?_, rfl, ?_⟩
    · change ground = source.l.bind σ
      rwa [he]
    · intro c hc'
      rw [hc] at hc'
      exact (List.not_mem_nil hc').elim

theorem erase_exact (P : Program) (key : Name) (guard : Pat)
    (ht : Covers (P.pairs (.call key)) guard) :
    P.pairs (guardedTest key guard) = P.pairs (.span (guardSpan guard)) := by
  change (guardSpan guard).denAt P.sorts.interp ∩
    (P.pairs (.call key)).comp (topSpan.denAt P.sorts.interp) =
      (guardSpan guard).denAt P.sorts.interp
  rw [top_exact]
  ext pair
  constructor
  · exact And.left
  · intro hg
    obtain ⟨output, houtput⟩ := ht pair.1 ((guard_exact _ _ _).mp hg).2
    exact ⟨hg, output, houtput, trivial⟩

/-- Outside a partial call's domain, the guarded existential test refutes
the input even if the guard accepts it. -/
theorem outside_refuted (P : Program) (key : Name) (guard : Pat) (ground : GTerm)
    (hout : ∀ output, (ground, output) ∉ P.pairs (.call key)) :
    (ground, ground) ∉ P.pairs (guardedTest key guard) := by
  rintro ⟨_, mid, hcall, _⟩
  exact hout mid hcall

private theorem call_span (P : Program) (key : Name) (source : Span)
    (h : P.body key = .span source) :
    P.pairs (.call key) = source.denAt P.sorts.interp := by
  change P.meaningAt P.sorts.interp key = _
  rw [P.meaningAt_eq, h]
  rfl


private structure Reads (before after : store.Store) (allowance : Nat) : Prop where
  inv : Inv after
  nodes : after.nodes.val = before.nodes.val
  ticks : after.ticks.val ≤ before.ticks.val + allowance

private theorem Reads.refl (arena : store.Store) (h : Inv arena) (allowance : Nat) :
    Reads arena arena allowance := ⟨h, rfl, Nat.le_add_right _ _⟩

private theorem Reads.kept {before after : store.Store} {allowance : Nat}
    (h : Kept before after allowance) : Reads before after allowance :=
  ⟨h.inv, h.nodes, h.ticks.le⟩

private theorem Reads.trans {before mid after : store.Store} {a b : Nat}
    (h : Reads before mid a) (h' : Reads mid after b) : Reads before after (a + b) := by
  refine ⟨h'.inv, h'.nodes.trans h.nodes, ?_⟩
  have ta := h.ticks
  have tb := h'.ticks
  omega

private theorem Reads.mono {before after : store.Store} {a b : Nat}
    (h : Reads before after a) (hb : a ≤ b) : Reads before after b :=
  ⟨h.inv, h.nodes, h.ticks.trans (Nat.add_le_add_left hb _)⟩

private theorem Reads.room {before after : store.Store} {a b : Nat}
    (h : Reads before after a) (hr : Room before (a + b)) : Room after b := by
  have ht := h.ticks
  unfold Room at hr ⊢
  omega

private def UsageAt (pattern : Pat) (usage : Usage) : Prop :=
  (usage.root = true → 0 ∈ pattern.vars) ∧
    (usage.other = false → ∀ v ∈ pattern.vars, v = 0 ∧ usage.root = true)

private theorem UsageAt.constant (key : Sym) : UsageAt (.sym key) ⟨false, false⟩ := by
  simp [UsageAt, Term.vars]

private theorem UsageAt.root : UsageAt (.var 0) ⟨true, false⟩ := by
  simp [UsageAt, Term.vars]

private theorem UsageAt.unknown (pattern : Pat) : UsageAt pattern ⟨false, true⟩ := by
  simp [UsageAt]

private theorem UsageAt.app {left right : Pat} {a b : Usage}
    (ha : UsageAt left a) (hb : UsageAt right b) :
    UsageAt (.app left right) ⟨a.root || b.root, a.other || b.other⟩ := by
  constructor
  · intro hr
    rcases Bool.or_eq_true_iff.mp hr with h | h
    · exact List.mem_append.mpr (Or.inl (ha.1 h))
    · exact List.mem_append.mpr (Or.inr (hb.1 h))
  · intro hone v hv
    obtain ⟨halone, hblone⟩ := Bool.or_eq_false_iff.mp hone
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨rfl, hroot⟩ := ha.2 halone v hv
      exact ⟨rfl, Bool.or_eq_true_iff.mpr (Or.inl hroot)⟩
    · obtain ⟨rfl, hroot⟩ := hb.2 hblone v hv
      exact ⟨rfl, Bool.or_eq_true_iff.mpr (Or.inr hroot)⟩

private theorem leaf_app {nodes : List store.Node} {term : Nat} {pattern : Pat}
    {left right : store.TermId} (h : Repr nm nodes term pattern)
    (hnode : nodes[term]? = some (.App left right)) :
    ∃ a b, pattern = .app a b ∧ Repr nm nodes left.val a ∧ Repr nm nodes right.val b := by
  cases h with
  | var hv =>
    obtain ⟨node, hn, hvar⟩ := hv.node
    rw [hnode] at hn
    cases hn
    exact hvar.elim
  | sym hn | nil hn =>
    rw [hnode] at hn
    cases hn
  | app hn ha hb =>
    rw [hnode] at hn
    cases hn
    exact ⟨_, _, rfl, ha, hb⟩

private def leftOver (result : Option (Usage × Usize)) : Nat :=
  match result with
  | none => 0
  | some (_, remaining) => remaining.val

private structure VarScan (nm : Option Nat → Sym) (arena out : store.Store)
    (pattern : Pat) (fuel : Nat) (result : Option (Usage × Usize)) : Prop where
  inv : Inv out
  nodes : out.nodes.val = arena.nodes.val
  bound : leftOver result ≤ fuel
  charge : out.ticks.val + leftOver result ≤ arena.ticks.val + fuel
  facts : match result with
    | none => True
    | some (usage, _) => UsageAt pattern usage

private theorem active_scan_aux (n : Nat) :
    ∀ (arena : store.Store) (term : store.TermId) (pattern : Pat) (fuel : Usize),
      fuel.val = n → Inv arena → Repr nm arena.nodes.val term.val pattern →
      Room arena fuel.val →
      functional_source.variables arena term fuel ⦃ result out => VarScan nm arena out pattern fuel.val result ⦄ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro arena term pattern fuel hn hi ht hr
    rw [functional_source.variables]
    split
    · exact (WP.spec_ok _).mpr ⟨hi, rfl, Nat.zero_le _, Nat.le_add_right _ _, trivial⟩
    have hpos : 0 < fuel.val := by scalar_tac
    step with Usize.sub_spec (x := fuel) (y := 1#usize) (by scalar_tac) as ⟨remaining, hremaining⟩
    have hrem : remaining.val + 1 = fuel.val := by scalar_tac
    step with read_spec arena term hi ht.lt (hr.mono hpos) as ⟨node, first, hnode, hfirst⟩
    have hfirstRoom : Room first remaining.val := by
      have hc := hfirst.ticks
      unfold Room at hr ⊢
      omega
    have done (usage : Usage) (husage : UsageAt pattern usage) :
        VarScan nm arena first pattern fuel.val (.some (usage, remaining)) := by
      have hcost := hfirst.ticks
      refine ⟨hfirst.inv, hfirst.nodes, ?_, ?_, husage⟩ <;> simp only [leftOver] <;> omega
    cases node
    case V0 =>
      have he := ht.unique (Repr.var (VarAt.zero hnode))
      exact (WP.spec_ok _).mpr (done _ (he.symm ▸ UsageAt.root))
    case Sym f =>
      have he := ht.unique (Repr.sym hnode)
      exact (WP.spec_ok _).mpr (done _ (he.symm ▸ UsageAt.constant (nm (some f.val))))
    case Nil =>
      have he := ht.unique (Repr.nil hnode)
      exact (WP.spec_ok _).mpr (done _ (he.symm ▸ UsageAt.constant (nm none)))
    case App left right =>
      obtain ⟨a, b, rfl, ha, hb⟩ := leaf_app ht hnode
      have hsub : remaining.val < n := by omega
      step with ih remaining.val hsub first left a remaining rfl hfirst.inv
        (hfirst.nodes.symm ▸ ha) hfirstRoom as ⟨firstResult, middle, hleft⟩
      have hmiddle := hleft.nodes.trans hfirst.nodes
      have hclock := hfirst.ticks
      cases firstResult with
      | none =>
        have hc := hleft.charge
        dsimp [leftOver] at hc
        exact (WP.spec_ok _).mpr ⟨hleft.inv, hmiddle, Nat.zero_le _, by simp only [leftOver]; omega, trivial⟩
      | some entry =>
        obtain ⟨leftUse, residual⟩ := entry
        have hless : residual.val < n := by
          have hs : residual.val ≤ remaining.val := hleft.bound
          omega
        have hcost : middle.ticks.val + residual.val ≤ first.ticks.val + remaining.val := hleft.charge
        have hroom : Room middle residual.val := by
          unfold Room at hr ⊢
          omega
        step with ih residual.val hless middle right b residual rfl hleft.inv
          (hmiddle.symm ▸ hb) hroom as ⟨secondResult, out, hright⟩
        have hn' := hright.nodes.trans hmiddle
        cases secondResult with
        | none =>
          have hc := hright.charge
          dsimp [leftOver] at hc
          exact (WP.spec_ok _).mpr ⟨hright.inv, hn', Nat.zero_le _, by simp only [leftOver]; omega, trivial⟩
        | some entry =>
          obtain ⟨rightUse, final⟩ := entry
          have hlast : final.val ≤ residual.val := hright.bound
          have hbefore : residual.val ≤ remaining.val := hleft.bound
          have hc : out.ticks.val + final.val ≤ middle.ticks.val + residual.val := hright.charge
          have happ := UsageAt.app hleft.facts hright.facts
          have hfuel : final.val ≤ fuel.val := by omega
          have hticks : out.ticks.val + final.val ≤ arena.ticks.val + fuel.val := by omega
          have hresult : VarScan nm arena out (.app a b) fuel.val
              (some (⟨leftUse.root || rightUse.root, leftUse.other || rightUse.other⟩, final)) :=
            ⟨hright.inv, hn', hfuel, hticks, happ⟩
          cases leftUse with
          | mk root other =>
            cases root <;> cases other <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
            all_goals exact (WP.spec_ok _).mpr hresult
    all_goals exact (WP.spec_ok _).mpr (done _ (UsageAt.unknown pattern))

private theorem variables_spec (arena : store.Store) (term : store.TermId) (pattern : Pat)
    (fuel : Usize) (hi : Inv arena) (ht : Repr nm arena.nodes.val term.val pattern)
    (hr : Room arena fuel.val) :
    functional_source.variables arena term fuel ⦃ result out => VarScan nm arena out pattern fuel.val result ⦄ :=
  active_scan_aux fuel.val arena term pattern fuel rfl hi ht hr


private theorem definition_spec (arena : store.Store) (definitions : Slice eval.Expr)
    (P : Program) (key : Usize) (h : ProgramAt nm names arena definitions P) :
    functional_source.definition definitions key ⦃ result =>
      match result with
      | none => True
      | some raw => ∃ source, P.body (names key.val) = .span source ∧
          SpanAt nm arena.nodes.val raw source ⦄ := by
  unfold functional_source.definition
  dsimp only
  split
  · exact (WP.spec_ok _).mpr trivial
  have hi : key.val < definitions.val.length := by scalar_tac
  step with Slice.index_usize_spec definitions key hi as ⟨definition, he⟩
  have hdef := h key.val
  rw [List.getElem?_eq_getElem hi, ← he] at hdef
  cases definition
  case Span raw =>
    generalize hbody : P.body (names key.val) = body at hdef
    cases hdef with
    | span hat => exact (WP.spec_ok _).mpr ⟨_, rfl, hat⟩
  all_goals exact (WP.spec_ok _).mpr trivial

private theorem nil_constraint {nodes : List store.Node} {key : Nat} {constraints : RwLog.Store}
    (h : Repr nm nodes key (encList (nm none) constraints))
    (hn : nodes[key]? = some .Nil) : constraints = [] :=
  encList_of_not_app h hn (by intro x y he; cases he)

private theorem top_shape_spec (arena : store.Store) (raw : span.Span) (source : Span)
    (hi : Inv arena) (h : SpanAt nm arena.nodes.val raw source) (hr : Room arena 4) :
    top_shape arena raw ⦃ bit out => Reads arena out 4 ∧ (bit = true → source = topSpan) ⦄ := by
  unfold top_shape
  step with read_spec arena raw.c hi h.c.lt (hr.mono (by decide)) as ⟨c, first, hc, k₁⟩
  have h₁ := Reads.kept k₁
  cases c
  case Nil =>
    simp only [bind_ok, ↓reduceIte]
    step with read_spec first raw.l h₁.inv (h₁.nodes.symm ▸ h.l.lt) (h₁.room (hr.mono (by decide)))
      as ⟨l, second, hl, k₂⟩
    have h₂ := h₁.trans (Reads.kept k₂)
    cases l
    case V0 =>
      simp only [bind_ok, ↓reduceIte]
      step with read_spec second raw.r h₂.inv (h₂.nodes.symm ▸ h.r.lt)
        (h₂.room (hr.mono (by decide))) as ⟨r, third, ht, k₃⟩
      have h₃ := h₂.trans (Reads.kept k₃)
      cases r
      case VR parent =>
        have hr' : arena.nodes.val[raw.r.val]? = some (.VR parent) := h₂.nodes ▸ ht
        have hparent : parent.val < third.nodes.val.length := by
          rw [h₃.nodes]
          exact (hi.shape.fits _ _ hr').1.trans h.r.lt
        step with read_spec third parent h₃.inv hparent (h₃.room hr)
          as ⟨carried, out, hcarry, k₄⟩
        have h₄ := h₃.trans (Reads.kept k₄)
        cases carried
        case V0 =>
          have hzero : source.l = .var 0 := h.l.unique (.var (.zero (h₁.nodes ▸ hl)))
          have hone : source.r = .var 1 := h.r.unique (.var (.right hr' (.zero (h₃.nodes ▸ hcarry))))
          have hn := nil_constraint h.c hc
          have he : source = topSpan := by cases source; simp_all only [topSpan]
          exact (WP.spec_ok _).mpr ⟨h₄, fun _ => he⟩
        all_goals exact (WP.spec_ok _).mpr ⟨h₄, fun h => (Bool.false_ne_true h).elim⟩
      all_goals exact (WP.spec_ok _).mpr ⟨h₃.mono (by decide), fun h => (Bool.false_ne_true h).elim⟩
    all_goals
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).mpr ⟨h₂.mono (by decide), fun h => (Bool.false_ne_true h).elim⟩
  all_goals
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).mpr ⟨h₁.mono (by decide), fun h => (Bool.false_ne_true h).elim⟩

private theorem var_of_node {nodes : List store.Node} {term : Nat} {pat : Pat} {node : store.Node}
    (h : Repr nm nodes term pat) (hn : nodes[term]? = some node) (hv : IsVarNode node) :
    ∃ n, pat = .var n := by
  cases h with
  | var _ => exact ⟨_, rfl⟩
  | sym h' | nil h' | app h' _ _ =>
    rw [h'] at hn
    cases hn
    exact hv.elim

private theorem covered_spec (arena : store.Store) (function guard : span.Span) (source permit : Span)
    (hi : Inv arena) (hf : SpanAt nm arena.nodes.val function source)
    (hg : SpanAt nm arena.nodes.val guard permit) (hr : Room arena 5) :
    covered arena function guard ⦃ bit out => Reads arena out 5 ∧
      (bit = true → permit = guardSpan permit.l ∧ source.c = [] ∧ coversInput source.l permit.l) ⦄ := by
  unfold covered
  step with same_spec arena guard.l guard.r hi (hr.mono (by decide)) as ⟨equal, first, heq, k₁⟩
  have h₁ := Reads.kept k₁
  split
  · rename_i hy
    have hids : guard.l = guard.r := UScalar.eq_of_val_eq (decide_eq_true_eq.mp (heq.symm.trans hy))
    have he : permit.l = permit.r := hg.l.unique (hids.symm ▸ hg.r)
    step with read_spec first guard.c h₁.inv (h₁.nodes.symm ▸ hg.c.lt)
      (h₁.room (hr.mono (by decide))) as ⟨guardC, second, hguard, k₂⟩
    have h₂ := h₁.trans (Reads.kept k₂)
    cases guardC
    case Nil =>
      simp only [bind_ok, ↓reduceIte]
      have hnil := nil_constraint hg.c (h₁.nodes ▸ hguard)
      have hpermit : permit = guardSpan permit.l := by cases permit; simp_all only [guardSpan]
      step with read_spec second function.c h₂.inv (h₂.nodes.symm ▸ hf.c.lt)
        (h₂.room (hr.mono (by decide))) as ⟨functionC, third, hfunction, k₃⟩
      have h₃ := h₂.trans (Reads.kept k₃)
      cases functionC
      case Nil =>
        simp only [bind_ok, ↓reduceIte]
        have hconstraints := nil_constraint hf.c (h₂.nodes ▸ hfunction)
        step with read_spec third function.l h₃.inv (h₃.nodes.symm ▸ hf.l.lt)
          (h₃.room (hr.mono (by decide))) as ⟨input, fourth, hinput, k₄⟩
        have h₄ := h₃.trans (Reads.kept k₄)
        have hroom : Room fourth 1 := h₄.room hr
        have compareInput :
            store.Store.same fourth function.l guard.l ⦃ bit out => Reads arena out 5 ∧
              (bit = true → permit = guardSpan permit.l ∧ source.c = [] ∧ coversInput source.l permit.l) ⦄ := by
          step with same_spec fourth function.l guard.l h₄.inv hroom as ⟨bit, out, hb, hk⟩
          refine ⟨h₄.trans (Reads.kept hk), fun hy => ⟨hpermit, hconstraints, Or.inr ?_⟩⟩
          have hh : function.l = guard.l := UScalar.eq_of_val_eq (decide_eq_true_eq.mp (hb.symm.trans hy))
          exact hf.l.unique (hh.symm ▸ hg.l)
        cases input
        case V0 | VL | VR =>
          have hn := hinput
          rw [h₃.nodes] at hn
          have hvar := var_of_node hf.l hn (by trivial)
          exact (WP.spec_ok _).mpr ⟨h₄.mono (by decide), fun _ => ⟨hpermit, hconstraints, Or.inl hvar⟩⟩
        all_goals exact compareInput
      all_goals
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        exact (WP.spec_ok _).mpr ⟨h₃.mono (by decide), fun h => (Bool.false_ne_true h).elim⟩
    all_goals
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).mpr ⟨h₂.mono (by decide), fun h => (Bool.false_ne_true h).elim⟩
  · exact (WP.spec_ok _).mpr ⟨h₁.mono (by decide), fun h => (Bool.false_ne_true h).elim⟩

private theorem diagonal_image_spec (arena : store.Store) (key : Usize)
    (hi : Inv arena) (hr : Room arena 2) :
    diagonal_image arena key ⦃ out after =>
      Inv after ∧ Extends arena after ∧ after.ticks.val ≤ arena.ticks.val + 2 ∧
        ExprAt nm names after out (diagonalImage (names key.val)) ⦄ := by
  unfold diagonal_image
  have rootSpec : store.Store.root arena ⦃ root => root.val = 0 ⦄ :=
    (WP.spec_ok _).mpr (by scalar_tac)
  step with rootSpec as ⟨root, hroot⟩
  have hz : arena.nodes.val[root.val]? = some .V0 := hroot.symm ▸ hi.root
  step with alloc_spec arena (.VR root) hi ⟨.V0, hz, trivial⟩ (hr.mono (by decide))
    as ⟨one, first, hI, ht, _, more, hnodes, hOne⟩
  have hr₂ : Room first 1 := by unfold Room at hr ⊢; omega
  step with alloc_spec first .Nil hI trivial hr₂ as ⟨nil, after, hInv, ht', _, extra, hn, hnzero⟩
  have he₁ : Extends arena first := ⟨more, hnodes⟩
  have he₂ : Extends first after := ⟨extra, hn⟩
  have he := he₁.trans he₂
  have zero : Repr nm after.nodes.val root.val (.var 0) := he.repr (.var (.zero hz))
  have one : Repr nm after.nodes.val one.val (.var 1) := he₂.repr
    (.var (.right hOne (.zero (by rw [hnodes]; exact getElem?_append_of_some hz _))))
  have nilRepr : Repr nm after.nodes.val nil.val (encList (nm none) []) := .nil hnzero
  exact ⟨hInv, he, by omega,
    .and (.seq (.conv (.call _)) (.span ⟨zero, one, nilRepr⟩)) (.span ⟨zero, zero, nilRepr⟩)⟩


/-- Certificates for the residuals keep functionality and coverage separate.
Every emitted residual represents the same source relation under the program. -/
def Certified (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (source : Rel) (arena : store.Store) : Rewrite → Prop
  | .Fused residual =>
    ∃ key span, source = sharedInput key ∧ P.body key = .span span ∧ checkSpan span = true ∧
      ExprAt nm names arena residual (diagonalImage key) ∧ P.pairs source = P.pairs (diagonalImage key)
  | .Erased residual =>
    ∃ key guard, source = guardedTest key guard ∧ Covers (P.pairs (.call key)) guard ∧
      ExprAt nm names arena residual (.span (guardSpan guard)) ∧
      P.pairs source = P.pairs (.span (guardSpan guard))
  | .WorkLimit | .Unchanged => True

def RewriteAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (source : Rel) (before after : store.Store) (allowance : Nat) (result : Rewrite) : Prop :=
  Inv after ∧ Extends before after ∧ after.ticks.val ≤ before.ticks.val + allowance ∧
    Certified nm names P source after result

private theorem RewriteAt.unchanged (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (source : Rel) (arena : store.Store) (allowance : Nat) (hi : Inv arena) :
    RewriteAt nm names P source arena arena allowance .Unchanged :=
  ⟨hi, Extends.refl _, Nat.le_add_right _ _, trivial⟩

private theorem checked_dependency (source : Span) (input output : Usage)
    (hi : UsageAt source.l input) (ho : UsageAt source.r output)
    (hother : output.other = false) (hroot : output.root = true → input.root = true) :
    checkSpan source = true := by
  have h : ∀ v ∈ source.r.vars, v ∈ source.l.vars := by
    intro v hv
    obtain ⟨rfl, houtput⟩ := ho.2 hother v hv
    exact hi.1 (hroot houtput)
  simpa only [checkSpan, List.all_eq_true, List.contains_iff_mem] using h

/-- The executable functionality route reads only a bounded source span,
and returns a genuine expression with a single remaining call. -/
theorem fuse_spec (arena : store.Store) (definitions : Slice eval.Expr) (inverse direct : eval.Expr)
    (P : Program) (left right : Rel) (scanLimit : Usize) (hi : Inv arena)
    (hdefs : ProgramAt nm names arena definitions P)
    (hinverse : ExprAt nm names arena inverse left) (hdirect : ExprAt nm names arena direct right)
    (hr : Room arena (scanLimit.val + 2)) :
    functional_source.fuse arena definitions inverse direct scanLimit ⦃ result out =>
      RewriteAt nm names P (.seq left right) arena out (scanLimit.val + 2) result ⦄ := by
  unfold functional_source.fuse
  cases hinverse <;> try exact (WP.spec_ok _).mpr (RewriteAt.unchanged _ _ _ _ _ _ hi)
  case conv hl =>
    cases hl <;> try exact (WP.spec_ok _).mpr (RewriteAt.unchanged _ _ _ _ _ _ hi)
    case call left =>
      cases hdirect <;> try exact (WP.spec_ok _).mpr (RewriteAt.unchanged _ _ _ _ _ _ hi)
      case call right =>
        step with FinitePlan.usize_ne_spec left right as ⟨different, hdifferent⟩
        split
        · exact (WP.spec_ok _).mpr (RewriteAt.unchanged _ _ _ _ _ _ hi)
        rename_i same
        have he : left = right := by
          by_contra hn
          exact same (hdifferent.trans (by simp [hn]))
        subst right
        step with definition_spec arena definitions P left hdefs as ⟨found, hfound⟩
        cases found with
        | none => exact (WP.spec_ok _).mpr (RewriteAt.unchanged _ _ _ _ _ _ hi)
        | some span =>
          obtain ⟨pattern, hbody, hspan⟩ := hfound
          step with variables_spec arena span.l pattern.l scanLimit hi hspan.l
            (hr.mono (Nat.le_add_right _ _)) as ⟨first, middle, hleft⟩
          cases first with
          | none =>
            have ht : middle.ticks.val ≤ arena.ticks.val + scanLimit.val := hleft.charge
            exact (WP.spec_ok _).mpr ⟨hleft.inv, Extends.of_eq hleft.nodes,
              ht.trans (by omega), trivial⟩
          | some entry =>
            obtain ⟨input, remaining⟩ := entry
            have hcost : middle.ticks.val + remaining.val ≤ arena.ticks.val + scanLimit.val := hleft.charge
            have hroom : Room middle remaining.val := by unfold Room at hr ⊢; omega
            step with variables_spec middle span.r pattern.r remaining hleft.inv
              (hleft.nodes.symm ▸ hspan.r) hroom as ⟨second, scanned, hright⟩
            have hn := hright.nodes.trans hleft.nodes
            have hspent : scanned.ticks.val ≤ arena.ticks.val + scanLimit.val := by
              have ht := hright.charge
              omega
            cases second with
            | none =>
              exact (WP.spec_ok _).mpr ⟨hright.inv, Extends.of_eq hn, hspent.trans (by omega), trivial⟩
            | some entry =>
              obtain ⟨output, rest⟩ := entry
              have refused : RewriteAt nm names P (sharedInput (names left.val))
                  arena scanned (scanLimit.val + 2) .Unchanged :=
                ⟨hright.inv, Extends.of_eq hn, hspent.trans (by omega), trivial⟩
              let emit : Result (Rewrite × store.Store) := do
                let (residual, after) ← diagonal_image scanned left
                ok (Rewrite.Fused residual, after)
              have accepted (hcheck : checkSpan pattern = true) :
                  emit ⦃ result after =>
                    RewriteAt nm names P (sharedInput (names left.val)) arena
                      after (scanLimit.val + 2) result ⦄ := by
                unfold emit
                have hroom : Room scanned 2 := by unfold Room at hr ⊢; omega
                step with diagonal_image_spec (nm := nm) (names := names) scanned left hright.inv hroom
                  as ⟨residual, after, hInv, hExt, ht, hExpr⟩
                have hf : IsFunctional (P.pairs (.call (names left.val))) := by
                  rw [call_span P (names left.val) pattern hbody]
                  exact checkSpan_sound _ hcheck
                exact ⟨hInv, (Extends.of_eq hn).trans hExt, by omega, names left.val, pattern,
                  rfl, hbody, hcheck, hExpr, fuse_exact P (names left.val) hf⟩
              change (if output.other then ok (Rewrite.Unchanged, scanned)
                else if output.root then
                  if input.root then emit else ok (Rewrite.Unchanged, scanned)
                else emit) ⦃ result after =>
                  RewriteAt nm names P (sharedInput (names left.val)) arena
                    after (scanLimit.val + 2) result ⦄
              split
              · exact (WP.spec_ok _).mpr refused
              rename_i ho
              have ho' : output.other = false := Bool.eq_false_of_not_eq_true ho
              split
              · split
                · rename_i hi'
                  exact accepted (checked_dependency pattern input output hleft.facts hright.facts ho'
                    (fun _ => hi'))
                · exact (WP.spec_ok _).mpr refused
              · rename_i hn
                exact accepted (checked_dependency pattern input output hleft.facts hright.facts ho'
                  (fun h => (hn h).elim))

/-- The existential rewrite requires a covering input, even when the
definition would pass the functionality check. -/
theorem erase_spec (arena : store.Store) (definitions : Slice eval.Expr) (guard test : eval.Expr)
    (P : Program) (left right : Rel) (hi : Inv arena)
    (hdefs : ProgramAt nm names arena definitions P)
    (hguard : ExprAt nm names arena guard left) (htest : ExprAt nm names arena test right)
    (hr : Room arena 9) :
    functional_source.erase arena definitions guard test ⦃ result out =>
      RewriteAt nm names P (.and left right) arena out 9 result ⦄ := by
  unfold functional_source.erase
  cases hguard <;> try exact (WP.spec_ok _).mpr (RewriteAt.unchanged _ _ _ _ _ _ hi)
  case span hg =>
    rename_i rawGuard permit
    cases htest <;> try exact (WP.spec_ok _).mpr (RewriteAt.unchanged _ _ _ _ _ _ hi)
    case seq head tail =>
      cases head <;> try exact (WP.spec_ok _).mpr (RewriteAt.unchanged _ _ _ _ _ _ hi)
      case call key =>
        cases tail <;> try exact (WP.spec_ok _).mpr (RewriteAt.unchanged _ _ _ _ _ _ hi)
        case span ht =>
          rename_i rawTop top
          step with definition_spec arena definitions P key hdefs as ⟨found, hfound⟩
          cases found with
          | none => exact (WP.spec_ok _).mpr (RewriteAt.unchanged _ _ _ _ _ _ hi)
          | some raw =>
            obtain ⟨source, hbody, hs⟩ := hfound
            step with top_shape_spec arena rawTop top hi ht (hr.mono (by decide)) as ⟨topOK, checked, hc, hb⟩
            split
            · rename_i htop
              have ht' := hb htop
              step with covered_spec checked raw rawGuard source permit hc.inv
                (hc.nodes.symm ▸ hs) (hc.nodes.symm ▸ hg) (hc.room hr) as ⟨covered, out, hcover, hcovers⟩
              have hread := hc.trans hcover
              split
              · rename_i hy
                obtain ⟨hpermit, hconstraint, hinput⟩ := hcovers hy
                have htotal : Covers (P.pairs (.call (names key.val))) permit.l := by
                  rw [call_span P (names key.val) source hbody]
                  exact span_covers _ _ _ hconstraint hinput
                have hExpr : ExprAt nm names out (.Span rawGuard) (.span (guardSpan permit.l)) :=
                  .span (hpermit ▸ hread.nodes.symm ▸ hg)
                have hquery : RelOf.and (.span permit) (.seq (.call (names key.val)) (.span top)) =
                    guardedTest (names key.val) permit.l := by
                  unfold guardedTest
                  exact congrArg₂ RelOf.and (congrArg RelOf.span hpermit)
                    (congrArg (RelOf.seq (.call (names key.val))) (congrArg RelOf.span ht'))
                have hsem : P.pairs (.and (.span permit) (.seq (.call (names key.val)) (.span top))) =
                    P.pairs (.span (guardSpan permit.l)) := by
                  rw [hquery]
                  exact erase_exact P (names key.val) permit.l htotal
                exact (WP.spec_ok _).mpr ⟨hread.inv, Extends.of_eq hread.nodes, hread.ticks,
                  names key.val, permit.l, hquery, htotal, hExpr, hsem⟩
              · exact (WP.spec_ok _).mpr ⟨hread.inv, Extends.of_eq hread.nodes, hread.ticks, trivial⟩
            · exact (WP.spec_ok _).mpr ⟨hc.inv, Extends.of_eq hc.nodes, (hc.mono (by decide)).ticks, trivial⟩

def rewriteBudget (scanLimit : Usize) : Nat := scanLimit.val + 9

theorem rewrite_spec (arena : store.Store) (definitions : Slice eval.Expr) (query : eval.Expr)
    (P : Program) (source : Rel) (scanLimit : Usize) (hi : Inv arena)
    (hdefs : ProgramAt nm names arena definitions P) (hq : ExprAt nm names arena query source)
    (hr : Room arena (rewriteBudget scanLimit)) :
    functional_source.rewrite arena definitions query scanLimit ⦃ result out =>
      RewriteAt nm names P source arena out (rewriteBudget scanLimit) result ⦄ := by
  unfold functional_source.rewrite
  cases hq
  case seq hl hr' =>
    apply WP.spec_mono (fuse_spec arena definitions _ _ P _ _ scanLimit hi hdefs hl hr' (hr.mono (by
      unfold rewriteBudget
      omega)))
    rintro ⟨result, out⟩ ⟨hi, he, ht, hcert⟩
    exact ⟨hi, he, ht.trans (by unfold rewriteBudget; omega), hcert⟩
  case and hl hr' =>
    apply WP.spec_mono (erase_spec arena definitions _ _ P _ _ hi hdefs hl hr' (hr.mono (by
      unfold rewriteBudget
      omega)))
    rintro ⟨result, out⟩ ⟨hi, he, ht, hcert⟩
    exact ⟨hi, he, ht.trans (by unfold rewriteBudget; omega), hcert⟩
  all_goals exact (WP.spec_ok _).mpr (RewriteAt.unchanged _ _ _ _ _ _ hi)

end RwLogVerified.FunctionalSource
