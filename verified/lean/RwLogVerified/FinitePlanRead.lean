import RwLogVerified.FinitePlanHelpers
import RwLog.Optimized.FiniteJoinPlan

/-!
# Reading finite seed and edge relations

The reader scans zero, union, and unconstrained ground spans. Its two
vectors are append-only, including when a later subexpression is unsupported.
-/

open Aeneas Aeneas.Std Result
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.FinitePlan

open Optimized.Closure (groundPattern groundPattern_bind)
open Optimized.FiniteJoinPlan (readRows)

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- The numeric fact list and its ground decoding have the same order and length. -/
abbrev FactsAt (terms : List GTerm) (facts : List (Usize × Usize))
    (pairs : List (GTerm × GTerm)) : Prop := List.Forall₂ (FactAt terms) facts pairs

theorem FactsAt.nil {terms : List GTerm} : FactsAt terms [] [] := List.Forall₂.nil

theorem FactsAt.at_index {terms : List GTerm} {facts : List (Usize × Usize)}
    {pairs : List (GTerm × GTerm)} (h : FactsAt terms facts pairs) (i : Nat)
    (f : Usize × Usize) (p : GTerm × GTerm) (hf : facts[i]? = some f) (hp : pairs[i]? = some p) :
    FactAt terms f p := by
  obtain ⟨hi, ef⟩ := List.getElem?_eq_some_iff.1 hf
  obtain ⟨hj, ep⟩ := List.getElem?_eq_some_iff.1 hp
  simpa only [List.get_eq_getElem, ef, ep] using h.get hi hj

theorem FactsAt.grow {terms : List GTerm} {facts : List (Usize × Usize)}
    {pairs : List (GTerm × GTerm)} (h : FactsAt terms facts pairs) (more : List GTerm) :
    FactsAt (terms ++ more) facts pairs :=
  h.imp fun _ _ hf => hf.append more

theorem FactsAt.append {terms : List GTerm} {facts facts' : List (Usize × Usize)}
    {pairs pairs' : List (GTerm × GTerm)} (h : FactsAt terms facts pairs) (h' : FactsAt terms facts' pairs') :
    FactsAt terms (facts ++ facts') (pairs ++ pairs') := List.rel_append h h'

/-- One fact slot for each span that can be visited by the reader. -/
def readFactsSlots : Rel → Nat
  | .span _ => 1
  | .or l r => readFactsSlots l + readFactsSlots r
  | _ => 0

/-- Read constraints once, test both terms with the ground memo, and scan the
vertex table up to twice for each supported span. -/
def readFactsBudget (nodes : Nat) (r : Rel) : Nat := readFactsSlots r * (3 + 10 * nodes)

theorem readFactsSlots_le_budget (nodes : Nat) (r : Rel) : readFactsSlots r ≤ readFactsBudget nodes r := by
  unfold readFactsBudget
  exact le_trans (by simp : readFactsSlots r ≤ readFactsSlots r * 1)
    (Nat.mul_le_mul_left _ (by omega))

@[simp] theorem readFactsBudget_or (nodes : Nat) (l r : Rel) :
    readFactsBudget nodes (.or l r) = readFactsBudget nodes l + readFactsBudget nodes r := by
  simp [readFactsBudget, readFactsSlots, Nat.add_mul]

private theorem pairs_span (P : Program) (pair : GTerm × GTerm) :
    P.pairs (.span (answerSpan pair)) = {p | p ∈ [pair]} := by
  ext p
  change (∃ σ : Nat → GTerm, p.1 = (groundPattern pair.1).bind σ ∧
    p.2 = (groundPattern pair.2).bind σ ∧ ∀ c ∈ ([] : List Pat), c.bind σ ∈ P.sorts.interp) ↔
    p ∈ [pair]
  simp only [groundPattern_bind, List.not_mem_nil, false_implies, implies_true, and_true, List.mem_singleton]
  constructor
  · rintro ⟨_, hl, hr⟩
    exact Prod.ext hl hr
  · rintro rfl
    exact ⟨fun _ => .sym "", rfl, rfl⟩

/-- A scan preserves prior entries. On success its new facts give the whole
source relation under any program interpretation. -/
structure ReadFactsPost (nm : Option Nat → Sym) (s s' : store.Store)
    (handles handles' : List store.TermId) (facts facts' : List (Usize × Usize))
    (terms terms' : List GTerm) (prior added : List (GTerm × GTerm)) (r : Rel) (b : Bool) : Prop where
  inv : Inv s'
  nodes : s'.nodes.val = s.nodes.val
  memo : GroundMemo nm s'
  tblB : tbl s' .B = tbl s .B
  vertices : VerticesAt nm s'.nodes.val handles' terms'
  factsAt : FactsAt terms' facts' (prior ++ added)
  handles_ext : ∃ more, handles' = handles ++ more
  vertex_ext : ∃ more, terms' = terms ++ more
  facts_ext : ∃ more, facts' = facts ++ more
  size : added.length ≤ readFactsSlots r
  cost : s'.ticks.val ≤ s.ticks.val + readFactsBudget s.nodes.val.length r
  supported : b = true → r.CallFree ∧ ∀ P : Program, P.pairs r = {p | p ∈ added}
  shape : b = true → readRows r = some added

private theorem unchanged {s s' : store.Store} {handles : List store.TermId}
    {facts : List (Usize × Usize)} {terms : List GTerm} {prior : List (GTerm × GTerm)}
    {r : Rel} {b : Bool} (hI : Inv s') (hn : s'.nodes.val = s.nodes.val) (hm : GroundMemo nm s')
    (hB : tbl s' .B = tbl s .B) (hv : VerticesAt nm s.nodes.val handles terms)
    (hf : FactsAt terms facts prior) (hc : s'.ticks.val ≤ s.ticks.val + readFactsBudget s.nodes.val.length r)
    (hs : b = true → r.CallFree ∧ ∀ P : Program, P.pairs r = {p | p ∈ ([] : List (GTerm × GTerm))})
    (hshape : b = true → readRows r = some []) :
    ReadFactsPost nm s s' handles handles facts facts terms terms prior [] r b :=
  ⟨hI, hn, hm, hB, by rwa [hn], by simpa using hf, ⟨[], by simp⟩, ⟨[], by simp⟩,
   ⟨[], by simp⟩, by simp, hc, hs, hshape⟩

private theorem ground_ticks_le {s s' : store.Store} {term : store.TermId} {b : Bool}
    (h : GroundPost nm s s' term b) : s'.ticks.val ≤ s.ticks.val + 1 + 4 * s.nodes.val.length := by
  have := groundPending_card_le s
  have := h.accounted
  omega

private theorem ground_room {s : store.Store} (h : Room s (1 + 4 * s.nodes.val.length)) :
    Room s (1 + 4 * (groundPending s).card) := by
  have := groundPending_card_le s
  exact h.mono (by omega)

private theorem read_facts_span (s : store.Store) (vertices : Vec store.TermId)
    (facts : Vec (Usize × Usize)) (sp : span.Span) {source : Span}
    {terms : List GTerm} {prior : List (GTerm × GTerm)} (hnm : Function.Injective nm)
    (hI : Inv s) (he : SpanAt nm s.nodes.val sp source) (hm : GroundMemo nm s)
    (hv : VerticesAt nm s.nodes.val vertices.val terms) (hf : FactsAt terms facts.val prior)
    (hr : Room s (readFactsBudget s.nodes.val.length (.span source))) (hcapacity : facts.val.length < Usize.max) :
    finite_plan.read_facts s vertices facts (.Span sp) ⦃ b s' vs' fs' =>
      ∃ terms' added, ReadFactsPost nm s s' vertices.val vs'.val facts.val fs'.val terms terms' prior added (.span source) b ⦄ := by
  unfold finite_plan.read_facts
  simp only [readFactsBudget, readFactsSlots, Nat.one_mul] at hr
  step with read_spec s sp.c hI he.c.lt (hr.mono (by omega)) as ⟨node, sC, hnC, hC⟩
  have htC := hC.ticks
  have hunchanged {arena : store.Store} (hi : Inv arena) (hn : arena.nodes.val = s.nodes.val)
      (hMemo : GroundMemo nm arena) (hB : tbl arena .B = tbl s .B)
      (hc : arena.ticks.val ≤ s.ticks.val + (3 + 10 * s.nodes.val.length)) :
      ∃ terms' added, ReadFactsPost nm s arena vertices.val vertices.val facts.val facts.val terms terms'
        prior added (.span source) false :=
    ⟨terms, [], unchanged hi hn hMemo hB hv hf (by simpa [readFactsBudget, readFactsSlots] using hc)
      (by simp) (by simp)⟩
  have unsupported := hunchanged hC.inv hC.nodes (hm.kept hC) (congrFun hC.tbl .B) (by omega)
  cases node <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  all_goals try exact unsupported
  have hnil := encList_of_not_app he.c hnC (by simp)
  have hroomL : Room sC (1 + 4 * (groundPending sC).card) := ground_room (by
    rw [hC.nodes]
    unfold Room at hr ⊢
    omega)
  step with ground_spec sC sp.l hC.inv (by rw [hC.nodes]; exact he.l.lt) (hm.kept hC) hroomL
    as ⟨bL, sL, hL⟩
  have hnL := hL.nodes.trans hC.nodes
  have hBL := hL.tblB.trans (congrFun hC.tbl .B)
  have htL := ground_ticks_le hL
  rw [hC.nodes] at htL
  cases bL
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact hunchanged hL.inv hnL hL.memo hBL (by omega)
  · simp only [↓reduceIte]
    obtain ⟨l, hl⟩ := hL.answer.mp rfl
    rw [hC.nodes] at hl
    have hroomR : Room sL (1 + 4 * (groundPending sL).card) := ground_room (by
      rw [hnL]
      unfold Room at hr ⊢
      omega)
    step with ground_spec sL sp.r hL.inv (by rw [hnL]; exact he.r.lt) hL.memo hroomR
      as ⟨bR, sR, hR⟩
    have hnR := hR.nodes.trans hnL
    have hBR := hR.tblB.trans hBL
    have htR := ground_ticks_le hR
    rw [hnL] at htR
    cases bR
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact hunchanged hR.inv hnR hR.memo hBR (by omega)
    · simp only [↓reduceIte]
      obtain ⟨r, hrg⟩ := hR.answer.mp rfl
      rw [hnL] at hrg
      have hsize := hv.length_le_nodes
      have hroomV : Room sR vertices.val.length := by unfold Room at hr ⊢; omega
      step with vertex_spec sR vertices sp.l l hR.inv (by rw [hnR]; exact hv)
        (by rw [hnR]; exact hl) hnm hroomV as ⟨i, sV, v, gs, hV⟩
      have hnV := hV.kept.nodes.trans hnR
      have htV := hV.cost
      have hsizeV := hV.represented.length_le_nodes
      rw [hnV] at hsizeV
      have hroomW : Room sV v.val.length := by unfold Room at hr ⊢; omega
      step with vertex_spec sV v sp.r r hV.kept.inv hV.represented (by rw [hnV]; exact hrg)
        hnm hroomW as ⟨j, sW, w, gs', hW⟩
      step with Vec.push_spec facts (i, j) hcapacity as ⟨more, hmore⟩
      have hnW := hW.kept.nodes.trans hnV
      have htW := hW.cost
      obtain ⟨hvfirst, hgfirst⟩ : ∃ extra : List store.TermId, v.val = vertices.val ++ extra := by
        rcases hV.extension with ⟨h, _⟩ | ⟨h, _, _⟩
        · exact ⟨[], by simpa using h⟩
        · exact ⟨[_], h⟩
      obtain ⟨hvsecond, hgsecond⟩ : ∃ extra : List store.TermId, w.val = v.val ++ extra := by
        rcases hW.extension with ⟨h, _⟩ | ⟨h, _, _⟩
        · exact ⟨[], by simpa using h⟩
        · exact ⟨[_], h⟩
      obtain ⟨extraV, hExtV⟩ : ∃ extra, gs = terms ++ extra := by
        rcases hV.extension with ⟨_, h⟩ | ⟨_, h, _⟩
        · exact ⟨[], by simpa using h⟩
        · exact ⟨[_], h⟩
      obtain ⟨extraW, hExtW⟩ : ∃ extra, gs' = gs ++ extra := by
        rcases hW.extension with ⟨_, h⟩ | ⟨_, h, _⟩
        · exact ⟨[], by simpa using h⟩
        · exact ⟨[_], h⟩
      have hext : gs' = terms ++ (extraV ++ extraW) := by rw [hExtW, hExtV, List.append_assoc]
      have hfact : FactAt gs' (i, j) (l, r) := ⟨hW.previous hV.term_at, hW.term_at⟩
      have eqSource : source = answerSpan (l, r) := by
        obtain ⟨sl, sr, sc⟩ := source
        dsimp only at hnil
        have hleft := he.l.unique hl.repr
        have hright := he.r.unique hrg.repr
        dsimp only at hleft hright
        subst sl; subst sr; subst sc
        rfl
      refine ⟨gs', [(l, r)], ⟨hW.kept.inv, hnW, (hR.memo.kept hV.kept).kept hW.kept, ?_, hW.represented,
        ?_, ⟨hvfirst ++ hvsecond, by rw [hgsecond, hgfirst, List.append_assoc]⟩,
        ⟨_, hext⟩, ⟨_, hmore⟩, by simp [readFactsSlots], ?_, ?_, ?_⟩⟩
      · rw [hW.kept.tbl, hV.kept.tbl, hBR]
      · rw [hmore]
        exact FactsAt.append (by rw [hext]; exact hf.grow _) (.cons hfact .nil)
      · simp only [readFactsBudget, readFactsSlots, Nat.one_mul]
        omega
      · intro _
        refine ⟨rfl, fun P => ?_⟩
        rw [eqSource]
        exact pairs_span P (l, r)
      · intro _
        rw [eqSource]
        simp [answerSpan, readRows]

theorem read_facts_spec (s : store.Store) (vertices : Vec store.TermId)
    (facts : Vec (Usize × Usize)) (expr : eval.Expr) {r : Rel} {terms : List GTerm}
    {prior : List (GTerm × GTerm)} (hnm : Function.Injective nm) (hI : Inv s)
    (he : ExprAt nm names s expr r) (hm : GroundMemo nm s)
    (hv : VerticesAt nm s.nodes.val vertices.val terms) (hf : FactsAt terms facts.val prior)
    (hr : Room s (readFactsBudget s.nodes.val.length r)) (hcapacity : facts.val.length + readFactsSlots r ≤ Usize.max) :
    finite_plan.read_facts s vertices facts expr ⦃ b s' vs' fs' =>
      ∃ terms' added, ReadFactsPost nm s s' vertices.val vs'.val facts.val fs'.val terms terms' prior added r b ⦄ := by
  induction expr generalizing s vertices facts r terms prior with
  | Zero =>
    cases he
    rw [finite_plan.read_facts, WP.spec_ok]
    exact ⟨terms, [], unchanged hI rfl hm rfl hv hf (by omega)
      (fun _ => ⟨rfl, fun P => by ext p; simp [ProgramOf.pairs, ProgramOf.semAt, denoteAt]⟩) (fun _ => rfl)⟩
  | Span sp =>
    cases he with
    | span hsp =>
      apply read_facts_span s vertices facts sp hnm hI hsp hm hv hf hr
      simp only [readFactsSlots] at hcapacity
      omega
  | Or l r ihL ihR =>
    cases he with
    | @or _ _ a b heL heR =>
      rw [readFactsBudget_or] at hr
      simp only [readFactsSlots] at hcapacity
      unfold finite_plan.read_facts
      step with ihL s vertices facts hI heL hm hv hf (hr.mono (by omega)) (by omega)
        as ⟨bL, sL, v, f, termsL, pairsL, hL⟩
      have hcostL := hL.cost
      have hsizeL := hL.size
      cases bL
      · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine ⟨termsL, pairsL, ⟨hL.inv, hL.nodes, hL.memo, hL.tblB, hL.vertices, hL.factsAt,
          hL.handles_ext, hL.vertex_ext, hL.facts_ext, ?_, ?_, by simp, by simp⟩⟩
        · simp only [readFactsSlots]; omega
        · rw [readFactsBudget_or]; omega
      · simp only [↓reduceIte]
        have hroomR : Room sL (readFactsBudget sL.nodes.val.length b) := by
          rw [hL.nodes]
          unfold Room at hr ⊢
          omega
        have hl₁ := hL.factsAt.length_eq
        rw [List.length_append] at hl₁
        have hl₀ := hf.length_eq
        step with ihR sL v f hL.inv (heR.extends (Extends.of_eq hL.nodes)) hL.memo hL.vertices
          hL.factsAt hroomR (by omega) as ⟨bit, out, vs, fs, terms', pairsR, hR⟩
        obtain ⟨handlesL, hhandlesL⟩ := hL.handles_ext
        obtain ⟨handlesR, hhandlesR⟩ := hR.handles_ext
        obtain ⟨extraL, hextraL⟩ := hL.vertex_ext
        obtain ⟨extraR, hextraR⟩ := hR.vertex_ext
        obtain ⟨factsL, hfactsL⟩ := hL.facts_ext
        obtain ⟨factsR, hfactsR⟩ := hR.facts_ext
        have hcostR := hR.cost
        rw [hL.nodes] at hcostR
        have hsizeR := hR.size
        refine ⟨terms', pairsL ++ pairsR, ⟨hR.inv, hR.nodes.trans hL.nodes, hR.memo, hR.tblB.trans hL.tblB,
          hR.vertices, by simpa only [List.append_assoc] using hR.factsAt,
          ⟨handlesL ++ handlesR, by rw [hhandlesR, hhandlesL, List.append_assoc]⟩,
          ⟨extraL ++ extraR, by rw [hextraR, hextraL, List.append_assoc]⟩,
          ⟨factsL ++ factsR, by rw [hfactsR, hfactsL, List.append_assoc]⟩, ?_, ?_, ?_, ?_⟩⟩
        · simp only [readFactsSlots, List.length_append]; omega
        · rw [readFactsBudget_or]; omega
        · intro hb
          obtain ⟨hcallL, hpairL⟩ := hL.supported rfl
          obtain ⟨hcallR, hpairR⟩ := hR.supported hb
          refine ⟨?_, fun P => ?_⟩
          · change a.calls ++ b.calls = []
            simp only [show a.calls = [] from hcallL, show b.calls = [] from hcallR, List.nil_append]
          · change P.pairs a ∪ P.pairs b = _
            rw [hpairL P, hpairR P]
            ext p
            simp
        · intro hb
          simp [readRows, hL.shape rfl, hR.shape hb]
  | Seq _ _ _ _ | And _ _ _ _ | Conv _ _ | Call _ =>
    cases he
    rw [finite_plan.read_facts, WP.spec_ok]
    exact ⟨terms, [], unchanged hI rfl hm rfl hv hf (by omega) (by simp) (by simp)⟩

end RwLogVerified.FinitePlan
