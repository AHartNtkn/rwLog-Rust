import RwLog.Optimized.RequiredSchedule

/-!
# Protected competing runtimes

Both runtimes observe the same immutable source program and query. Each
atomic scheduler visit advances one private continuation. Publication is
independent of continuation state, and either runtime may finish the search.
-/

namespace RwLog.Optimized.CompetingSchedule

inductive Lane where
  | required
  | alternative
  deriving DecidableEq

inductive Published (A B : Type) where
  | required (answer : A)
  | alternative (answer : B)

instance {A B : Type} [Answer A] [Answer B] : Answer (Published A B) where
  den M
    | .required a => Answer.den M a
    | .alternative b => Answer.den M b
  swap
    | .required a => .required (Answer.swap a)
    | .alternative b => .alternative (Answer.swap b)
  den_swap M x := by cases x <;> exact Answer.den_swap M _

@[simp] theorem Published.den_required {A B : Type} [Answer A] [Answer B] (M : Interp) (a : A) :
    Answer.den M (.required a : Published A B) = Answer.den M a := rfl

@[simp] theorem Published.den_alternative {A B : Type} [Answer A] [Answer B] (M : Interp) (b : B) :
    Answer.den M (.alternative b : Published A B) = Answer.den M b := rfl

inductive Event (required alternative : Runtime) where
  | required (event : Shown required.Ans)
  | alternative (event : Shown alternative.Ans)

def Event.lane {R A : Runtime} : Event R A → Lane
  | .required _ => .required
  | .alternative _ => .alternative

def Event.required? {R A : Runtime} : Event R A → Option (Shown R.Ans)
  | .required event => some event
  | .alternative _ => none

def Event.alternative? {R A : Runtime} : Event R A → Option (Shown A.Ans)
  | .required _ => none
  | .alternative event => some event

private def mapShown {A B : Type} (f : A → B) : Shown A → Shown B
  | .answers as => .answers (as.map f)
  | .final as => .final (as.map f)

def Event.publish {R A : Runtime} : Event R A → Shown (Published R.Ans A.Ans)
  | .required event => mapShown Published.required event
  | .alternative event => mapShown Published.alternative event

/-- The source snapshot travels with both continuations. Only the selected
continuation and the slot counter are updated by one step. -/
structure Cursor (required alternative : Runtime) where
  program : Program
  query : Rel
  required : required.State
  alternative : alternative.State
  slot : Nat

def Cursor.start (R A : Runtime) (P : Program) (q : Rel) : Cursor R A :=
  ⟨P, q, R.init P q, A.init P q, 0⟩

abbrev Selection := Nat → Lane

/-- Equal reservation for two protected policies. -/
def alternate (slot : Nat) : Lane :=
  if Portfolio.alternate slot = 0 then .required else .alternative

/-- The dyadic reservations of policies zero and one are fixed. The
remaining slots can be assigned by a guide that changes its choice in time. -/
def guided (guide : Selection) (slot : Nat) : Lane :=
  match (Portfolio.select slot).1 with
  | 0 => .required
  | 1 => .alternative
  | _ => guide slot

inductive Packet (required alternative : Runtime) where
  | required (answers : List required.Ans)
  | alternative (answers : List alternative.Ans)

private def Packet.publish {R A : Runtime} : Packet R A → List (Published R.Ans A.Ans)
  | .required answers => answers.map Published.required
  | .alternative answers => answers.map Published.alternative

private def Packet.show {R A : Runtime} (final : Bool) : Packet R A → Event R A
  | .required answers => .required (if final then .final answers else .answers answers)
  | .alternative answers => .alternative (if final then .final answers else .answers answers)

inductive Turn (R A : Runtime) where
  | emit (packet : Packet R A) (next : Cursor R A)
  | done (report : Packet R A)

def tick {R A : Runtime} (select : Selection) (state : Cursor R A) : Turn R A :=
  match select state.slot with
  | .required =>
    match R.step state.required with
    | .emit answers next =>
      .emit (.required answers) { state with required := next, slot := state.slot + 1 }
    | .done report => .done (.required report)
  | .alternative =>
    match A.step state.alternative with
    | .emit answers next =>
      .emit (.alternative answers) { state with alternative := next, slot := state.slot + 1 }
    | .done report => .done (.alternative report)

theorem continuation_frame {R A : Runtime} (select : Selection) {state next : Cursor R A}
    {packet : Packet R A} (h : tick select state = .emit packet next) :
    next.program = state.program ∧ next.query = state.query ∧
      next.slot = state.slot + 1 ∧
      (select state.slot = .required → next.alternative = state.alternative) ∧
      (select state.slot = .alternative → next.required = state.required) := by
  cases ho : select state.slot <;> simp only [tick, ho] at h
  · cases hs : R.step state.required <;> simp [hs] at h
    obtain ⟨_, rfl⟩ := h
    simp
  · cases hs : A.step state.alternative <;> simp [hs] at h
    obtain ⟨_, rfl⟩ := h
    simp

def audit {R A : Runtime} (select : Selection) : Cursor R A → Nat → List (Event R A)
  | _, 0 => []
  | state, n + 1 =>
    match tick select state with
    | .done report => [report.show true]
    | .emit packet next => packet.show false :: audit select next n

def step {R A : Runtime} (select : Selection) (state : Cursor R A) :
    StepOf (Published R.Ans A.Ans) (Cursor R A) :=
  match tick select state with
  | .emit packet next => .emit packet.publish next
  | .done report => .done report.publish

abbrev runtime (R A : Runtime) (select : Selection) : Runtime where
  Ans := Published R.Ans A.Ans
  State := Cursor R A
  init := Cursor.start R A
  step := step select

theorem trace_eq_audit {R A : Runtime} (select : Selection) (state : Cursor R A) (fuel : Nat) :
    (runtime R A select).trace state fuel = (audit select state fuel).map Event.publish := by
  induction fuel generalizing state with
  | zero => rfl
  | succ n ih =>
    rw [Runtime.trace, audit]
    cases ht : tick select state with
    | emit packet next =>
      cases packet <;> simp [step, ht, Packet.show, Packet.publish, Event.publish, mapShown, ih]
    | done report =>
      cases report <;> simp [step, ht, Packet.show, Packet.publish, Event.publish, mapShown]

/-- Removing the other lane's events preserves the selected lane's exact
standalone observations for every actually serviced step. -/
theorem requiredTrace_eq {R A : Runtime} (select : Selection) (state : Cursor R A) (fuel : Nat) :
    let events := (audit select state fuel).filterMap Event.required?
    events = R.trace state.required events.length := by
  induction fuel generalizing state with
  | zero => rfl
  | succ n ih =>
    rw [audit]
    cases ho : select state.slot
    · cases hs : R.step state.required with
      | emit answers next =>
        simp only [tick, ho, hs, Packet.show, Bool.false_eq_true, ite_false,
          List.filterMap_cons, Event.required?, List.length_cons, Runtime.trace]
        exact congrArg (List.cons (.answers answers))
          (ih {state with required := next, slot := state.slot + 1})
      | done report => simp [tick, ho, hs, Packet.show, Event.required?, Runtime.trace]
    · cases hs : A.step state.alternative with
      | emit answers next =>
        simpa [tick, ho, hs, Packet.show, List.filterMap_cons, Event.required?] using
          ih {state with alternative := next, slot := state.slot + 1}
      | done report => simp [tick, ho, hs, Packet.show, List.filterMap_cons, Event.required?, Runtime.trace]

theorem alternativeTrace_eq {R A : Runtime} (select : Selection) (state : Cursor R A)
    (fuel : Nat) : let events := (audit select state fuel).filterMap Event.alternative?
    events = A.trace state.alternative events.length := by
  induction fuel generalizing state with
  | zero => rfl
  | succ n ih =>
    rw [audit]
    cases ho : select state.slot
    · cases hs : R.step state.required with
      | emit answers next =>
        simpa [tick, ho, hs, Packet.show, List.filterMap_cons, Event.alternative?] using
          ih {state with required := next, slot := state.slot + 1}
      | done report => simp [tick, ho, hs, Packet.show, List.filterMap_cons, Event.alternative?, Runtime.trace]
    · cases hs : A.step state.alternative with
      | emit answers next =>
        simp only [tick, ho, hs, Packet.show, Bool.false_eq_true, ite_false,
          List.filterMap_cons, Event.alternative?, List.length_cons, Runtime.trace]
        exact congrArg (List.cons (.answers answers))
          (ih {state with alternative := next, slot := state.slot + 1})
      | done report => simp [tick, ho, hs, Packet.show, Event.alternative?, Runtime.trace]

private theorem mem_emitted_iff (R : Runtime) (state : R.State) (fuel : Nat) (a : R.Ans) :
    a ∈ R.emitted state fuel ↔ ∃ bs, .answers bs ∈ R.trace state fuel ∧ a ∈ bs := by
  induction fuel generalizing state with
  | zero => simp [Runtime.emitted, Runtime.run, Runtime.trace]
  | succ n ih =>
    cases hs : R.step state with
    | done report => simp [Runtime.emitted, Runtime.run, Runtime.trace, hs]
    | emit answers next =>
      simp only [Runtime.emitted, Runtime.run, Runtime.trace, hs, List.mem_append, List.mem_cons,
        Shown.answers.injEq]
      change (a ∈ answers ∨ a ∈ R.emitted next n) ↔ _
      rw [ih next]
      exact ⟨fun h => h.elim
        (fun ha => ⟨answers, Or.inl rfl, ha⟩)
        (fun ⟨bs, ht, ha⟩ => ⟨bs, Or.inr ht, ha⟩),
        fun ⟨bs, he, hb⟩ => he.elim (fun e => Or.inl (e ▸ hb)) (fun ht => Or.inr ⟨bs, ht, hb⟩)⟩

private theorem final_iff (R : Runtime) (state : R.State) (fuel : Nat) (answers : List R.Ans) :
    R.final state fuel = some answers ↔ .final answers ∈ R.trace state fuel := by
  induction fuel generalizing state with
  | zero => simp [Runtime.final, Runtime.run, Runtime.trace]
  | succ n ih =>
    cases hs : R.step state with
    | emit answers next =>
      simpa [Runtime.final, Runtime.run, Runtime.trace, hs] using ih next
    | done report => simp [Runtime.final, Runtime.run, Runtime.trace, hs, eq_comm]

/-- The answer published from one lane is the very same answer in that
lane's private prefix. -/
theorem required_emitted_iff {R A : Runtime} (select : Selection) (state : Cursor R A)
    (fuel : Nat) (a : R.Ans) :
    Published.required a ∈ (runtime R A select).emitted state fuel ↔
      a ∈ R.emitted state.required ((audit select state fuel).filterMap Event.required?).length := by
  rw [mem_emitted_iff, trace_eq_audit, mem_emitted_iff, ← requiredTrace_eq select state fuel]
  constructor
  · rintro ⟨_, hpub, ha⟩
    obtain ⟨event, he, hp⟩ := List.mem_map.mp hpub
    cases event with
    | required shown =>
      cases shown with
      | answers answers =>
        cases hp
        exact ⟨answers, List.mem_filterMap.mpr ⟨_, he, rfl⟩, by simpa using ha⟩
      | final report => contradiction
    | alternative shown =>
      cases shown with
      | answers answers =>
        cases hp
        simp [List.mem_map] at ha
      | final report => contradiction
  · rintro ⟨answers, hin, ha⟩
    obtain ⟨event, he, hp⟩ := List.mem_filterMap.mp hin
    cases event with
    | required shown =>
      obtain rfl : shown = .answers answers := Option.some.inj hp
      exact ⟨answers.map Published.required, List.mem_map.mpr ⟨_, he, rfl⟩,
        List.mem_map.mpr ⟨a, ha, rfl⟩⟩
    | alternative shown => contradiction

theorem alternative_emitted_iff {R A : Runtime} (select : Selection) (state : Cursor R A)
    (fuel : Nat) (a : A.Ans) :
    Published.alternative a ∈ (runtime R A select).emitted state fuel ↔
      a ∈ A.emitted state.alternative ((audit select state fuel).filterMap Event.alternative?).length := by
  rw [mem_emitted_iff, trace_eq_audit, mem_emitted_iff, ← alternativeTrace_eq select state fuel]
  constructor
  · rintro ⟨_, hpub, ha⟩
    obtain ⟨event, he, hp⟩ := List.mem_map.mp hpub
    cases event with
    | required shown =>
      cases shown with
      | answers answers =>
        cases hp
        simp [List.mem_map] at ha
      | final report => contradiction
    | alternative shown =>
      cases shown with
      | answers answers =>
        cases hp
        exact ⟨answers, List.mem_filterMap.mpr ⟨_, he, rfl⟩, by simpa using ha⟩
      | final report => contradiction
  · rintro ⟨answers, hin, ha⟩
    obtain ⟨event, he, hp⟩ := List.mem_filterMap.mp hin
    cases event with
    | required shown => contradiction
    | alternative shown =>
      obtain rfl : shown = .answers answers := Option.some.inj hp
      exact ⟨answers.map Published.alternative, List.mem_map.mpr ⟨_, he, rfl⟩,
        List.mem_map.mpr ⟨a, ha, rfl⟩⟩

/-- Public ground pairs are exactly the union of the two actual private
prefixes. A join of observations never modifies either continuation. -/
theorem published_union {R A : Runtime} (select : Selection) (P : Program) (q : Rel) (fuel : Nat) :
    let state := Cursor.start R A P q
    let events := audit select state fuel
    (runtime R A select).emittedPairs P q fuel =
      R.emittedPairs P q (events.filterMap Event.required?).length ∪
      A.emittedPairs P q (events.filterMap Event.alternative?).length := by
  dsimp only
  ext p
  simp only [Runtime.emittedPairs, Answer.pairs, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨a, hmem, hp⟩
    cases a with
    | required a =>
      exact Or.inl ⟨a, (required_emitted_iff select _ fuel a).mp hmem, hp⟩
    | alternative a =>
      exact Or.inr ⟨a, (alternative_emitted_iff select _ fuel a).mp hmem, hp⟩
  · rintro (⟨a, ha, hp⟩ | ⟨a, ha, hp⟩)
    · exact ⟨.required a, (required_emitted_iff select _ fuel a).mpr ha, hp⟩
    · exact ⟨.alternative a, (alternative_emitted_iff select _ fuel a).mpr ha, hp⟩

theorem final_origin {R A : Runtime} (select : Selection) (state : Cursor R A) {fuel : Nat}
    {report : List (Published R.Ans A.Ans)}
    (h : (runtime R A select).final state fuel = some report) :
    (∃ answers, R.final state.required ((audit select state fuel).filterMap Event.required?).length =
      some answers ∧ report = answers.map Published.required) ∨
    (∃ answers, A.final state.alternative ((audit select state fuel).filterMap Event.alternative?).length =
      some answers ∧ report = answers.map Published.alternative) := by
  rw [final_iff, trace_eq_audit] at h
  obtain ⟨event, he, hp⟩ := List.mem_map.mp h
  cases event with
  | required shown =>
    cases shown with
    | answers _ => contradiction
    | final answers =>
      refine Or.inl ⟨answers, ?_, (Shown.final.inj hp).symm⟩
      rw [final_iff, ← requiredTrace_eq select state fuel]
      exact List.mem_filterMap.mpr ⟨_, he, rfl⟩
  | alternative shown =>
    cases shown with
    | answers _ => contradiction
    | final answers =>
      refine Or.inr ⟨answers, ?_, (Shown.final.inj hp).symm⟩
      rw [final_iff, ← alternativeTrace_eq select state fuel]
      exact List.mem_filterMap.mpr ⟨_, he, rfl⟩

/-- Per-lane correctness includes the actual final report, independently
of the correctness of the cumulative answer stream. -/
structure Correct (R : Runtime) : Prop where
  sound : R.Sound
  honest : R.HonestExhaustion
  exactReport : ∀ {P q}, P.WellFormed q → ∀ {n report},
    R.final (R.init P q) n = some report → Answer.pairs P.sorts.interp report = P.pairs q

theorem sound {R A : Runtime} (hr : R.Sound) (ha : A.Sound) (select : Selection) :
    (runtime R A select).Sound := by
  intro P q hw fuel published h
  cases published with
  | required a =>
    exact hr P q hw _ a ((required_emitted_iff select _ fuel a).mp h)
  | alternative a =>
    exact ha P q hw _ a ((alternative_emitted_iff select _ fuel a).mp h)

theorem final_report {R A : Runtime} (hr : Correct R) (ha : Correct A) (select : Selection)
    {P : Program} {q : Rel} (hw : P.WellFormed q) {fuel : Nat}
    {report : List (Published R.Ans A.Ans)}
    (h : (runtime R A select).final (Cursor.start R A P q) fuel = some report) :
    Answer.pairs P.sorts.interp report = P.pairs q := by
  rcases final_origin select _ h with ⟨answers, hf, rfl⟩ | ⟨answers, hf, rfl⟩
  · rw [← hr.exactReport hw hf]
    ext p
    simp [Answer.pairs, List.mem_map]
  · rw [← ha.exactReport hw hf]
    ext p
    simp [Answer.pairs, List.mem_map]

theorem honest_exhaustion {R A : Runtime} (hr : Correct R) (ha : Correct A) (select : Selection) :
    (runtime R A select).HonestExhaustion := by
  intro P q hw fuel hh
  have hs := (runtime R A select).emittedPairs_subset (sound hr.sound ha.sound select) hw fuel
  refine le_antisymm ?_ hs
  unfold Runtime.Halts at hh
  obtain ⟨report, hreport⟩ := Option.isSome_iff_exists.mp hh
  rcases final_origin select _ hreport with ⟨answers, hf, _⟩ | ⟨answers, hf, _⟩
  · have hdone : R.Halts (R.init P q)
        ((audit select (Cursor.start R A P q) fuel).filterMap Event.required?).length := by
      unfold Runtime.Halts
      rw [show R.init P q = (Cursor.start R A P q).required from rfl, hf]
      rfl
    rw [hr.honest P q hw _ hdone]
    intro p hp
    change p ∈ Answer.pairs _ _ at hp ⊢
    simp only [Answer.pairs, Set.mem_iUnion] at hp ⊢
    obtain ⟨a, hmem, hpa⟩ := hp
    exact ⟨.required a, (required_emitted_iff select _ fuel a).mpr hmem, hpa⟩
  · have hdone : A.Halts (A.init P q)
        ((audit select (Cursor.start R A P q) fuel).filterMap Event.alternative?).length := by
      unfold Runtime.Halts
      rw [show A.init P q = (Cursor.start R A P q).alternative from rfl, hf]
      rfl
    rw [ha.honest P q hw _ hdone]
    intro p hp
    change p ∈ Answer.pairs _ _ at hp ⊢
    simp only [Answer.pairs, Set.mem_iUnion] at hp ⊢
    obtain ⟨a, hmem, hpa⟩ := hp
    exact ⟨.alternative a, (alternative_emitted_iff select _ fuel a).mpr hmem, hpa⟩

/-- Planned lane visits, before stopping at a reported completion. -/
def owners (select : Selection) (slot : Nat) : Nat → List Lane
  | 0 => []
  | n + 1 => select slot :: owners select (slot + 1) n

def visits (select : Selection) (lane : Lane) (slot fuel : Nat) : Nat :=
  (owners select slot fuel).count lane

theorem owners_append (select : Selection) (slot n m : Nat) :
    owners select slot (n + m) = owners select slot n ++ owners select (slot + n) m := by
  induction n generalizing slot with
  | zero => simp [owners]
  | succ n ih =>
    rw [show n + 1 + m = n + m + 1 by omega, owners, owners, ih (slot + 1)]
    simp [show slot + 1 + n = slot + (n + 1) by omega]

theorem visits_append (select : Selection) (lane : Lane) (slot n m : Nat) :
    visits select lane slot (n + m) =
      visits select lane slot n + visits select lane (slot + n) m := by
  simp [visits, owners_append, List.count_append]

theorem audit_length_le {R A : Runtime} (select : Selection) (state : Cursor R A) (fuel : Nat) :
    (audit select state fuel).length ≤ fuel := by
  induction fuel generalizing state with
  | zero => simp [audit]
  | succ n ih =>
    rw [audit]
    cases tick select state with
    | done _ => simp
    | emit packet next => simpa using ih next

theorem audit_lanes {R A : Runtime} (select : Selection) (state : Cursor R A) (fuel : Nat) :
    (audit select state fuel).map Event.lane =
      owners select state.slot (audit select state fuel).length := by
  induction fuel generalizing state with
  | zero => rfl
  | succ n ih =>
    rw [audit]
    cases ho : select state.slot
    · cases hs : R.step state.required <;> simp [tick, ho, hs, Packet.show, Event.lane, owners, ih]
    · cases hs : A.step state.alternative <;> simp [tick, ho, hs, Packet.show, Event.lane, owners, ih]

theorem audit_open_length {R A : Runtime} (select : Selection) (state : Cursor R A) (fuel : Nat)
    (h : (runtime R A select).final state fuel = none) : (audit select state fuel).length = fuel := by
  induction fuel generalizing state with
  | zero => rfl
  | succ n ih =>
    rw [audit]
    cases ht : tick select state with
    | done report => simp [Runtime.final, Runtime.run, step, ht] at h
    | emit packet next =>
      have hn : (runtime R A select).final next n = none := by
        simpa [Runtime.final, Runtime.run, step, ht] using h
      simp [ih next hn]

private theorem required_count {R A : Runtime} (events : List (Event R A)) :
    (events.filterMap Event.required?).length = (events.map Event.lane).count .required := by
  induction events with
  | nil => rfl
  | cons event events ih =>
    cases event <;> simp [List.filterMap_cons, Event.required?, Event.lane, ih]

private theorem alternative_count {R A : Runtime} (events : List (Event R A)) :
    (events.filterMap Event.alternative?).length = (events.map Event.lane).count .alternative := by
  induction events with
  | nil => rfl
  | cons event events ih =>
    cases event <;> simp [List.filterMap_cons, Event.alternative?, Event.lane, ih]

theorem audited_required_visits {R A : Runtime} (select : Selection) (state : Cursor R A)
    (fuel : Nat) :
    ((audit select state fuel).filterMap Event.required?).length =
      visits select .required state.slot (audit select state fuel).length := by
  rw [required_count, audit_lanes]
  rfl

theorem audited_alternative_visits {R A : Runtime} (select : Selection) (state : Cursor R A)
    (fuel : Nat) :
    ((audit select state fuel).filterMap Event.alternative?).length =
      visits select .alternative state.slot (audit select state fuel).length := by
  rw [alternative_count, audit_lanes]
  rfl

private theorem final_extend {R : Runtime} {state : R.State} {n : Nat} {report : List R.Ans}
    (h : R.final state n = some report) {m : Nat} (bound : n ≤ m) :
    R.final state m = some report := by
  induction n generalizing state m with
  | zero => simp [Runtime.final, Runtime.run] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases hs : R.step state with
      | done _ => simpa [Runtime.final, Runtime.run, hs] using h
      | emit packet next =>
        have hn : R.final next n = some report := by simpa [Runtime.final, Runtime.run, hs] using h
        have hm := ih hn (show n ≤ m by omega)
        simpa [Runtime.final, Runtime.run, hs] using hm

private theorem emitted_mono {R : Runtime} {state : R.State} {n m : Nat} (bound : n ≤ m)
    {answer : R.Ans} (h : answer ∈ R.emitted state n) : answer ∈ R.emitted state m := by
  induction n generalizing state m with
  | zero => simp [Runtime.emitted, Runtime.run] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases hs : R.step state with
      | done _ => simp [Runtime.emitted, Runtime.run, hs] at h
      | emit answers next =>
        simp only [Runtime.emitted, Runtime.run, hs, List.mem_append] at h ⊢
        exact h.elim Or.inl (fun hn => Or.inr (ih (by omega) hn))

/-- A finite private cover survives protected service. If the other lane
completes first, exact exhaustion already covers that span. -/
theorem coversDerivable {R A : Runtime} (hr : Correct R) (ha : Correct A)
    (hc : R.CoversDerivable) (select : Selection)
    (reserve : ∀ n, ∃ fuel, n ≤ visits select .required 0 fuel) :
    (runtime R A select).CoversDerivable := by
  intro P q hw derivation hd
  obtain ⟨n, hcover⟩ := hc P q hw derivation hd
  obtain ⟨fuel, hslots⟩ := reserve n
  let state := Cursor.start R A P q
  refine ⟨fuel, ?_⟩
  cases hf : (runtime R A select).final state fuel with
  | some report =>
    have h := (runtime R A select).emittedPairs_eq_of_halts
      (honest_exhaustion hr ha select) hw
      (show (runtime R A select).Halts state fuel by simp [Runtime.Halts, hf])
    rw [h]
    exact fun p hp => mem_pairs_iff_derives.mpr ⟨derivation, hd, hp⟩
  | none =>
    have hlen := audit_open_length select state fuel hf
    have hcount : n ≤ ((audit select state fuel).filterMap Event.required?).length := by
      rw [audited_required_visits, hlen]
      exact hslots
    rw [published_union]
    intro p hp
    apply Or.inl
    have hfrom := hcover hp
    simp only [Runtime.emittedPairs, Answer.pairs, Set.mem_iUnion] at hfrom ⊢
    obtain ⟨answer, hem, hpa⟩ := hfrom
    exact ⟨answer, emitted_mono hcount hem, hpa⟩

/-- Pinned completion survives even if another runtime publishes every spare
slot or finishes the immutable query first. -/
theorem reserved_completion {R A : Runtime} (select : Selection) (state : Cursor R A)
    {n fuel : Nat} {report : List R.Ans}
    (h : R.final state.required n = some report)
    (hreserve : n ≤ visits select .required state.slot fuel) :
    (runtime R A select).Halts state fuel := by
  cases hf : (runtime R A select).final state fuel with
  | some result => simp [Runtime.Halts, hf]
  | none =>
    have hlen := audit_open_length select state fuel hf
    have hvisits : ((audit select state fuel).filterMap Event.required?).length =
        visits select .required state.slot fuel := by
      rw [audited_required_visits, hlen]
    have hlast := final_extend h (show n ≤ ((audit select state fuel).filterMap Event.required?).length
      by rwa [hvisits])
    rw [final_iff, ← requiredTrace_eq select state fuel] at hlast
    obtain ⟨event, hem, hep⟩ := List.mem_filterMap.mp hlast
    have hfinal : event = .required (.final report) := by cases event <;> simp_all [Event.required?]
    obtain rfl := hfinal
    have hcombined : (runtime R A select).final state fuel =
        some (report.map Published.required) := by
      rw [final_iff, trace_eq_audit]
      exact List.mem_map.mpr ⟨_, hem, rfl⟩
    rw [hf] at hcombined
    contradiction

/-- The alternative can also finish the query through its reserved
visits even when the required policy never reports completion. -/
theorem reserved_alternative_completion {R A : Runtime} (select : Selection) (state : Cursor R A)
    {n fuel : Nat} {report : List A.Ans}
    (h : A.final state.alternative n = some report)
    (hreserve : n ≤ visits select .alternative state.slot fuel) :
    (runtime R A select).Halts state fuel := by
  cases hf : (runtime R A select).final state fuel with
  | some result => simp [Runtime.Halts, hf]
  | none =>
    have hlen := audit_open_length select state fuel hf
    have hvisits : ((audit select state fuel).filterMap Event.alternative?).length =
        visits select .alternative state.slot fuel := by
      rw [audited_alternative_visits, hlen]
    have hlast := final_extend h (show n ≤ ((audit select state fuel).filterMap Event.alternative?).length
      by rwa [hvisits])
    rw [final_iff, ← alternativeTrace_eq select state fuel] at hlast
    obtain ⟨event, hem, hep⟩ := List.mem_filterMap.mp hlast
    have hfinal : event = .alternative (.final report) := by cases event <;> simp_all [Event.alternative?]
    obtain rfl := hfinal
    have hcombined : (runtime R A select).final state fuel =
        some (report.map Published.alternative) := by
      rw [final_iff, trace_eq_audit]
      exact List.mem_map.mpr ⟨_, hem, rfl⟩
    rw [hf] at hcombined
    contradiction

theorem alternate_even (n : Nat) : alternate (2 * n) = .required := by
  simp [alternate, Portfolio.alternate_left]

theorem alternate_odd (n : Nat) : alternate (2 * n + 1) = .alternative := by
  simp [alternate, Portfolio.alternate_right]

theorem guided_even (guide : Selection) (n : Nat) : guided guide (2 * n) = .required := by
  simp [guided, Portfolio.select_even]

theorem guided_alternative (guide : Selection) (n : Nat) :
    guided guide (4 * n + 1) = .alternative := by
  have he : Portfolio.reserved 1 n = 4 * n + 1 := by simp [Portfolio.reserved]; omega
  rw [guided, ← he, Portfolio.select_reserved]
  rfl

private theorem required_reservation (select : Selection) (he : ∀ n, select (2 * n) = .required)
    (n : Nat) : n ≤ visits select .required 0 (2 * n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.mul_succ, visits_append, Nat.zero_add]
    have hb : 1 ≤ visits select .required (2 * n) 2 := by
      simp [visits, owners, he, List.count_cons]
    omega

theorem guided_required_bound (guide : Selection) (n : Nat) :
    n ≤ visits (guided guide) .required 0 (2 * n) :=
  required_reservation _ (guided_even guide) n

theorem guided_alternative_bound (guide : Selection) (n : Nat) :
    n ≤ visits (guided guide) .alternative 0 (4 * n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.mul_succ, visits_append, Nat.zero_add]
    have hb : 1 ≤ visits (guided guide) .alternative (4 * n) 4 := by
      change 1 ≤ visits (guided guide) .alternative (4 * n) (1 + (1 + 2))
      rw [visits_append, visits_append]
      have hv : visits (guided guide) .alternative (4 * n + 1) 1 = 1 := by
        simp [visits, owners, guided_alternative]
      omega
    omega

theorem alternate_visits (n : Nat) :
    visits alternate .required 0 (2 * n) = n ∧
      visits alternate .alternative 0 (2 * n) = n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ, visits_append, visits_append, Nat.zero_add, ih.1, ih.2]
    simp [visits, owners, alternate_even, alternate_odd]

/-- The policy setup charges cover both initializations. A transition cost
includes work inside a policy round. The selection cost includes the guide
when it is consulted. -/
structure Charges (R A : Runtime) where
  requiredSetup : Nat
  alternativeSetup : Nat
  dispatch : Nat
  selection : Nat → Nat
  required : R.State → Nat
  alternative : A.State → Nat

def charge {R A : Runtime} (cost : Charges R A) (select : Selection) (state : Cursor R A) : Nat :=
  cost.selection state.slot + cost.dispatch +
    match select state.slot with
    | .required => cost.required state.required
    | .alternative => cost.alternative state.alternative

def workFrom {R A : Runtime} (cost : Charges R A) (select : Selection) : Cursor R A → Nat → Nat
  | _, 0 => 0
  | state, n + 1 =>
    charge cost select state +
      match tick select state with
      | .done _ => 0
      | .emit _ next => workFrom cost select next n

def selectionWorkFrom (selection : Nat → Nat) (slot : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => selection slot + selectionWorkFrom selection (slot + 1) n

private theorem selectionWork_append (selection : Nat → Nat) (slot n m : Nat) :
    selectionWorkFrom selection slot (n + m) = selectionWorkFrom selection slot n +
      selectionWorkFrom selection (slot + n) m := by
  induction n generalizing slot with
  | zero => simp [selectionWorkFrom]
  | succ n ih =>
    rw [show n + 1 + m = n + m + 1 by omega, selectionWorkFrom, selectionWorkFrom, ih (slot + 1)]
    rw [show slot + 1 + n = slot + (n + 1) by omega, Nat.add_assoc]

private theorem selectionWork_mono (selection : Nat → Nat) (slot : Nat) {n m : Nat} (h : n ≤ m) :
    selectionWorkFrom selection slot n ≤ selectionWorkFrom selection slot m := by
  obtain ⟨delta, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [selectionWork_append]
  exact Nat.le_add_right _ _

private theorem visits_mono (select : Selection) (lane : Lane) (slot : Nat) {n m : Nat} (h : n ≤ m) :
    visits select lane slot n ≤ visits select lane slot m := by
  obtain ⟨delta, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [visits_append]
  exact Nat.le_add_right _ _

theorem work_actual {R A : Runtime} (cost : Charges R A) (select : Selection)
    (requiredCap alternativeCap : Nat) (hr : ∀ s, cost.required s ≤ requiredCap)
    (ha : ∀ s, cost.alternative s ≤ alternativeCap) (state : Cursor R A) (fuel : Nat) :
    let events := audit select state fuel
    workFrom cost select state fuel ≤ selectionWorkFrom cost.selection state.slot events.length +
      cost.dispatch * events.length + requiredCap * (events.filterMap Event.required?).length +
      alternativeCap * (events.filterMap Event.alternative?).length := by
  induction fuel generalizing state with
  | zero => simp [audit, workFrom, selectionWorkFrom]
  | succ n ih =>
    rw [audit, workFrom]
    cases ho : select state.slot
    · cases hs : R.step state.required with
      | emit answers next =>
        have hp := ih {state with required := next, slot := state.slot + 1}
        dsimp only at hp
        have hc := hr state.required
        simp only [charge, ho, tick, hs, Packet.show, Bool.false_eq_true, ite_false, List.length_cons,
          selectionWorkFrom, List.filterMap_cons, Event.required?, Event.alternative?,
          Nat.mul_succ]
        omega
      | done report =>
        simpa [charge, ho, tick, hs, Packet.show, List.filterMap_cons, Event.required?,
          Event.alternative?, selectionWorkFrom, Nat.add_assoc] using
          Nat.add_le_add_left (hr state.required) (cost.selection state.slot + cost.dispatch)
    · cases hs : A.step state.alternative with
      | emit answers next =>
        have hp := ih {state with alternative := next, slot := state.slot + 1}
        dsimp only at hp
        have hc := ha state.alternative
        simp only [charge, ho, tick, hs, Packet.show, Bool.false_eq_true, ite_false, List.length_cons,
          selectionWorkFrom, List.filterMap_cons, Event.required?, Event.alternative?,
          Nat.mul_succ]
        omega
      | done report =>
        simpa [charge, ho, tick, hs, Packet.show, List.filterMap_cons, Event.required?,
          Event.alternative?, selectionWorkFrom, Nat.add_assoc] using
          Nat.add_le_add_left (ha state.alternative) (cost.selection state.slot + cost.dispatch)

theorem work_bound {R A : Runtime} (cost : Charges R A) (select : Selection)
    (requiredCap alternativeCap : Nat) (hr : ∀ s, cost.required s ≤ requiredCap)
    (ha : ∀ s, cost.alternative s ≤ alternativeCap) (P : Program) (q : Rel) (fuel : Nat) :
    cost.requiredSetup + cost.alternativeSetup + workFrom cost select (Cursor.start R A P q) fuel ≤
      cost.requiredSetup + cost.alternativeSetup + selectionWorkFrom cost.selection 0 fuel +
        cost.dispatch * fuel + requiredCap * visits select .required 0 fuel +
        alternativeCap * visits select .alternative 0 fuel := by
  let start := Cursor.start R A P q
  have hwork := work_actual cost select requiredCap alternativeCap hr ha start fuel
  dsimp only at hwork
  rw [audited_required_visits, audited_alternative_visits] at hwork
  have hlen := audit_length_le select start fuel
  have hs := selectionWork_mono cost.selection 0 hlen
  have hd := Nat.mul_le_mul_left cost.dispatch hlen
  have hrl := Nat.mul_le_mul_left requiredCap (visits_mono select .required 0 hlen)
  have hal := Nat.mul_le_mul_left alternativeCap (visits_mono select .alternative 0 hlen)
  have hstart : start.slot = 0 := rfl
  rw [hstart] at hwork
  change _ + _ + workFrom cost select start fuel ≤ _
  omega

theorem alternate_work_bound {R A : Runtime} (cost : Charges R A)
    (requiredCap alternativeCap selectionCap : Nat) (hr : ∀ s, cost.required s ≤ requiredCap)
    (ha : ∀ s, cost.alternative s ≤ alternativeCap)
    (hs : ∀ slot, cost.selection slot ≤ selectionCap) (P : Program) (q : Rel) (n : Nat) :
    cost.requiredSetup + cost.alternativeSetup +
      workFrom cost alternate (Cursor.start R A P q) (2 * n) ≤
      cost.requiredSetup + cost.alternativeSetup +
        (selectionCap + cost.dispatch) * (2 * n) + (requiredCap + alternativeCap) * n := by
  have hselect (slot fuel : Nat) : selectionWorkFrom cost.selection slot fuel ≤ selectionCap * fuel := by
    induction fuel generalizing slot with
    | zero => simp [selectionWorkFrom]
    | succ m ih =>
      rw [selectionWorkFrom, Nat.mul_succ]
      have hslot := hs slot
      have htail := ih (slot + 1)
      omega
  have hw := work_bound cost alternate requiredCap alternativeCap hr ha P q (2 * n)
  rw [(alternate_visits n).1, (alternate_visits n).2] at hw
  rw [Nat.add_mul, Nat.add_mul]
  have h := hselect 0 (2 * n)
  omega

/-- The selector check count for a dyadic prefix, apart from calls to the
adaptive guide. -/
theorem dyadic_selector_bound (n : Nat) :
    selectionWorkFrom (fun slot => (Portfolio.select slot).2) 0 n ≤ 2 * n := by
  have he : ∀ slot fuel, selectionWorkFrom (fun i => (Portfolio.select i).2) slot fuel +
      Portfolio.selectionWork slot = Portfolio.selectionWork (slot + fuel) := by
    intro slot fuel
    induction fuel generalizing slot with
    | zero => simp [selectionWorkFrom]
    | succ fuel ih =>
      rw [selectionWorkFrom]
      have hs := ih (slot + 1)
      rw [Portfolio.selectionWork] at hs
      rw [show slot + 1 + fuel = slot + (fuel + 1) by omega] at hs
      omega
  have h := he 0 n
  simp only [Portfolio.selectionWork, Nat.add_zero, Nat.zero_add] at h
  rw [h]
  exact Portfolio.selectionWork_le n

theorem guided_work_bound {R A : Runtime} (cost : Charges R A) (guide : Selection)
    (requiredCap alternativeCap guideCap : Nat) (hr : ∀ s, cost.required s ≤ requiredCap)
    (ha : ∀ s, cost.alternative s ≤ alternativeCap)
    (hs : ∀ slot, cost.selection slot ≤ (Portfolio.select slot).2 + guideCap)
    (P : Program) (q : Rel) (fuel : Nat) :
    cost.requiredSetup + cost.alternativeSetup +
      workFrom cost (guided guide) (Cursor.start R A P q) fuel ≤
      cost.requiredSetup + cost.alternativeSetup + 2 * fuel + (guideCap + cost.dispatch) * fuel +
        requiredCap * visits (guided guide) .required 0 fuel +
        alternativeCap * visits (guided guide) .alternative 0 fuel := by
  have hselect (slot n : Nat) : selectionWorkFrom cost.selection slot n ≤
      selectionWorkFrom (fun i => (Portfolio.select i).2) slot n + guideCap * n := by
    induction n generalizing slot with
    | zero => simp [selectionWorkFrom]
    | succ m ih =>
      rw [selectionWorkFrom, selectionWorkFrom, Nat.mul_succ]
      have hslot := hs slot
      have htail := ih (slot + 1)
      omega
  have hw := work_bound cost (guided guide) requiredCap alternativeCap hr ha P q fuel
  have hg := hselect 0 fuel
  have hdyadic := dyadic_selector_bound fuel
  rw [Nat.add_mul]
  omega

theorem epoch_correct : Correct EpochTrace.runtime where
  sound := EpochTrace.sound
  honest := EpochTrace.honestExhaustion
  exactReport := by
    intro P q hw n report h
    have hdone : EpochTrace.runtime.Halts (EpochTrace.runtime.init P q) n := by
      simp [Runtime.Halts, h]
    rw [EpochTrace.final_pairs_eq_emitted hw h]
    exact EpochTrace.runtime.emittedPairs_eq_of_halts EpochTrace.honestExhaustion hw hdone

theorem naive_correct : Correct Naive.runtime where
  sound := Naive.sound
  honest := Naive.honest_exhaustion
  exactReport := by
    intro P q hw n report h
    exact Naive.final_pairs_eq_pairs h

/-- The historical product and queue policy competes with the depth-round
evaluator. Both are independently verified. -/
abbrev pinned (select : Selection) : Runtime := runtime EpochTrace.runtime Naive.runtime select

theorem pinned_correct (select : Selection) : Correct (pinned select) where
  sound := sound epoch_correct.sound naive_correct.sound select
  honest := honest_exhaustion epoch_correct naive_correct select
  exactReport := final_report epoch_correct naive_correct select

theorem pinned_guided_coversDerivable (guide : Selection) :
    (pinned (guided guide)).CoversDerivable :=
  coversDerivable epoch_correct naive_correct EpochTrace.coversDerivable (guided guide)
    (fun n => ⟨2 * n, guided_required_bound guide n⟩)

theorem pinned_alternate_coversDerivable : (pinned alternate).CoversDerivable :=
  coversDerivable epoch_correct naive_correct EpochTrace.coversDerivable alternate
    (fun n => ⟨2 * n, le_of_eq (alternate_visits n).1.symm⟩)

theorem pinned_completion (guide : Selection) {P : Program} {q : Rel}
    (h : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q)) :
    ∃ n, EpochTrace.runtime.Halts (EpochTrace.runtime.init P q) n ∧
      (pinned (guided guide)).Halts ((pinned (guided guide)).init P q) (2 * n) := by
  obtain ⟨n, hn⟩ := (EpochTrace.terminates_iff_reference P q).mp h
  obtain ⟨report, hreport⟩ := Option.isSome_iff_exists.mp hn
  exact ⟨n, hn, reserved_completion (guided guide) _ hreport (guided_required_bound guide n)⟩

theorem pinned_exact_completion (guide : Selection) {P : Program} {q : Rel}
    (hw : P.WellFormed q)
    (h : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q)) :
    ∃ n report, EpochTrace.runtime.Halts (EpochTrace.runtime.init P q) n ∧
      (pinned (guided guide)).final ((pinned (guided guide)).init P q) (2 * n) = some report ∧
      Answer.pairs P.sorts.interp report = P.pairs q := by
  obtain ⟨n, hp, hc⟩ := pinned_completion guide h
  obtain ⟨report, hreport⟩ := Option.isSome_iff_exists.mp hc
  exact ⟨n, report, hp, hreport, (pinned_correct (guided guide)).exactReport hw hreport⟩

namespace Regression

private def bridge (n : Nat) : Name := "bridge" ++ toString n

private def productiveBatch : Nat → Rel
  | 0 => .zero
  | n + 1 => .or (.rw (.sym "in") (.sym ("out" ++ toString n))) (productiveBatch n)

def program (links width : Nat) : Program :=
  { defs := ("expand", .or (.call "expand") (.call "expand")) ::
      (bridge 0, productiveBatch width) ::
      (List.range links).map (fun i => (bridge (i + 1), .call (bridge i))),
    sorts := [] }

def query (links : Nat) : Rel :=
  .or (.call (bridge links)) (.seq .zero (.call "expand"))

/-- The unproductive arm unfolds into two recursive calls. Its presence
prevents naive completion at every finite depth. -/
theorem naive_round_open (links width depth : Nat) :
    (Naive.round (program links width) depth (query links)).2 = false := by
  have hopen : ∀ k, (Naive.round (program links width) k (.call "expand")).2 = false := by
    intro k
    induction k with
    | zero => simp [Naive.round]
    | succ k ih =>
      have hbody : (program links width).body "expand" =
          .or (.call "expand") (.call "expand") := by rfl
      simp [Naive.round, hbody, ih]
  simp [query, Naive.round, hopen]

theorem naive_never_completes (links width fuel : Nat) :
    Naive.runtime.final (Naive.runtime.init (program links width) (query links)) fuel = none := by
  have go (depth : Nat) :
      Naive.runtime.final (.search (program links width) (query links) depth) fuel = none := by
    induction fuel generalizing depth with
    | zero => rfl
    | succ m ih =>
      simpa [Runtime.final, Runtime.run, Naive.step, naive_round_open] using ih (depth + 1)
  exact go 0

private def nonemptyPublications (links width fuel : Nat) : List (Lane × Nat) :=
  (audit alternate (Cursor.start EpochTrace.runtime Naive.runtime (program links width) (query links))
    fuel).filterMap fun event =>
      match event with
      | .required (.answers (_ :: rest)) => some (.required, rest.length + 1)
      | .alternative (.answers (_ :: rest)) => some (.alternative, rest.length + 1)
      | _ => none

private def finished (select : Selection) (links width fuel : Nat) : Option Nat :=
  ((pinned select).final ((pinned select).init (program links width) (query links)) fuel).map List.length

-- The alternative emits five results in its first nonempty round, while the
-- pinned policy has only published its first result. Four calls hide the seed.
#guard nonemptyPublications 3 5 10 = [(.required, 1), (.alternative, 5)]
#guard finished alternate 3 5 18 = none
#guard finished alternate 3 5 19 = some 5
#guard finished (guided alternate) 3 5 19 = some 5

private def changingGuide (slot : Nat) : Lane :=
  if slot % 8 = 3 then .required else .alternative

#guard finished (guided changingGuide) 3 5 14 = none
#guard finished (guided changingGuide) 3 5 15 = some 5

private def alternativeWins : Bool :=
  let state := Cursor.start EpochTrace.runtime Naive.runtime (program 0 5) (.call (bridge 0))
  match (audit alternate state 6).getLast? with
  | some (.alternative (.final report)) =>
    report.length == 5 && (EpochTrace.runtime.final state.required 3).isNone
  | _ => false

#guard alternativeWins

end Regression

end RwLog.Optimized.CompetingSchedule
