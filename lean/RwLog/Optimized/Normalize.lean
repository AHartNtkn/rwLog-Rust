import Init.Data.Ord.String
import RwLog.SpanLayer.Algebra
import RwLog.SpanLayer.Sorts
import RwLog.Trusted.Semantics

/-!
# Source normalization

This pass works on relation expressions. Constructor terms remain unchanged
except when a span's endpoints are exchanged for converse.
-/

namespace RwLog.Optimized

private def universalSpan : Span := ⟨.var 0, .var 1, []⟩

private theorem den_universalSpan (M : Interp) :
    universalSpan.denAt M = Set.univ := by
  ext p
  constructor
  · exact fun _ => Set.mem_univ p
  · intro _
    exact ⟨fun i => if i = 0 then p.1 else p.2, rfl, rfl, by simp [universalSpan]⟩

private def diagonal : PRel := {p | p.1 = p.2}

private theorem den_identitySpan (M : Interp) :
    Span.idSpan.denAt M = diagonal := by
  ext p
  constructor
  · rintro ⟨σ, hl, hr, _⟩
    exact hl.trans hr.symm
  · intro h
    exact ⟨fun _ => p.1, rfl, h.symm, by simp [Span.idSpan]⟩

private theorem comp_diagonal (R : PRel) : R.comp diagonal = R := by
  ext p
  constructor
  · rintro ⟨m, hm, he : m = p.2⟩
    simpa only [he] using hm
  · intro h
    exact ⟨p.2, h, rfl⟩

private theorem diagonal_comp (R : PRel) : diagonal.comp R = R := by
  ext p
  constructor
  · rintro ⟨m, he : p.1 = m, hm⟩
    simpa only [← he] using hm
  · intro h
    exact ⟨p.1, rfl, h⟩

private theorem empty_pcomp (R : PRel) : (∅ : PRel).comp R = ∅ := by
  ext p
  exact ⟨fun ⟨_, h, _⟩ => h, False.elim⟩

private theorem pcomp_empty (R : PRel) : R.comp ∅ = ∅ := by
  ext p
  exact ⟨fun ⟨_, _, h⟩ => h, False.elim⟩

private theorem pcomp_assoc (R S T : PRel) : (R.comp S).comp T = R.comp (S.comp T) := by
  ext p
  constructor
  · rintro ⟨y, ⟨x, hr, hs⟩, ht⟩
    exact ⟨x, hr, y, hs, ht⟩
  · rintro ⟨x, hr, y, hs, ht⟩
    exact ⟨y, ⟨x, hr, hs⟩, ht⟩

private theorem pinv_comp (R S : PRel) : (R.comp S).inv = S.inv.comp R.inv := by
  ext p
  exact ⟨fun ⟨m, hr, hs⟩ => ⟨m, hs, hr⟩, fun ⟨m, hs, hr⟩ => ⟨m, hr, hs⟩⟩

private theorem den_swap (M : Interp) (s : Span) : s.swap.denAt M = (s.denAt M).inv := by
  ext p
  exact ⟨fun ⟨σ, hl, hr, hc⟩ => ⟨σ, hr, hl, hc⟩, fun ⟨σ, hl, hr, hc⟩ => ⟨σ, hr, hl, hc⟩⟩

private def orParts : Rel → List Rel
  | .or a b => orParts a ++ orParts b
  | e => [e]

private def andParts : Rel → List Rel
  | .and a b => andParts a ++ andParts b
  | e => [e]

private def seqParts : Rel → List Rel
  | .seq a b => seqParts a ++ seqParts b
  | e => [e]

/-- Tokens distinguish syntax constructors, variable indices and names
without allocating a large integer or relying on a hash. -/
private abbrev Key := List (Nat × Nat × String)

local instance : Ord (Nat × String) := lexOrd
local instance : Ord (Nat × Nat × String) := lexOrd

private def termKey : Pat → Key → Key
  | .var v, rest => (0, v, "") :: rest
  | .sym n, rest => (1, 0, n) :: rest
  | .app a b, rest => (2, 0, "") :: termKey a (termKey b rest)

private def relKey : Rel → Key → Key
  | .zero, rest => (0, 0, "") :: rest
  | .span s, rest =>
    (1, s.c.length, "") :: termKey s.l (termKey s.r (s.c.foldr termKey rest))
  | .or a b, rest => (2, 0, "") :: relKey a (relKey b rest)
  | .and a b, rest => (3, 0, "") :: relKey a (relKey b rest)
  | .seq a b, rest => (4, 0, "") :: relKey a (relKey b rest)
  | .conv a, rest => (5, 0, "") :: relKey a rest
  | .call n, rest => (6, 0, n) :: rest

private theorem termKey_cancel (a b : Pat) (tailA tailB : Key)
    (h : termKey a tailA = termKey b tailB) : a = b ∧ tailA = tailB := by
  induction a generalizing b tailA tailB with
  | var x => cases b <;> simp_all [termKey]
  | sym n => cases b <;> simp_all [termKey]
  | app a₁ a₂ ih₁ ih₂ =>
    cases b with
    | var x => simp [termKey] at h
    | sym n => simp [termKey] at h
    | app b₁ b₂ =>
      simp only [termKey, List.cons.injEq, true_and] at h
      obtain ⟨ha, hRest⟩ := ih₁ b₁ _ _ h
      obtain ⟨hb, hTail⟩ := ih₂ b₂ _ _ hRest
      exact ⟨congrArg₂ Term.app ha hb, hTail⟩

private theorem termListKey_cancel (as' bs' : List Pat) (tailA tailB : Key)
    (hlen : as'.length = bs'.length) (h : as'.foldr termKey tailA = bs'.foldr termKey tailB) :
    as' = bs' ∧ tailA = tailB := by
  induction as' generalizing bs' tailA tailB with
  | nil =>
    cases bs' with
    | nil => exact ⟨rfl, h⟩
    | cons b bs => simp at hlen
  | cons a rest ih =>
    cases bs' with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.foldr_cons] at h
      obtain ⟨ha, hRest⟩ := termKey_cancel a b _ _ h
      obtain ⟨hbs, hTail⟩ := ih bs tailA tailB (by simpa using hlen) hRest
      exact ⟨congrArg₂ List.cons ha hbs, hTail⟩

private theorem relKey_cancel (a b : Rel) (tailA tailB : Key)
    (h : relKey a tailA = relKey b tailB) : a = b ∧ tailA = tailB := by
  induction a generalizing b tailA tailB with
  | zero => cases b <;> simp_all [relKey]
  | call name => cases b <;> simp_all [relKey]
  | span s =>
    cases b <;> simp_all [relKey]
    next t =>
      obtain ⟨hlen, ht⟩ := h
      obtain ⟨hl, hRight⟩ := termKey_cancel s.l t.l _ _ ht
      obtain ⟨hr, hStore⟩ := termKey_cancel s.r t.r _ _ hRight
      obtain ⟨hc, hTail⟩ := termListKey_cancel s.c t.c _ _ hlen hStore
      refine ⟨?_, hTail⟩
      cases s
      cases t
      simp_all
  | conv a ih =>
    cases b <;> simp_all [relKey]
    next b =>
      exact ih b _ _ h
  | or a₁ a₂ ih₁ ih₂ | and a₁ a₂ ih₁ ih₂ | seq a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp [relKey] at h
    all_goals
      rename_i b₁ b₂
      obtain ⟨ha, hRest⟩ := ih₁ b₁ _ _ h
      obtain ⟨hb, hTail⟩ := ih₂ b₂ _ _ hRest
      subst b₁
      subst b₂
      exact ⟨rfl, hTail⟩

/-- A structural key that retains syntax, including the order of span constraints. -/
def structuralKey (e : Rel) : List (Nat × Nat × String) := relKey e []

theorem structuralKey_injective : Function.Injective structuralKey :=
  fun a b h => (relKey_cancel a b [] [] h).1

private def sortedUnique (parts : List Rel) : List Rel :=
  (parts.eraseDups.map fun e => (structuralKey e, e)).mergeSort
    (fun a b => compare a.1 b.1 != .gt) |>.map Prod.snd

private theorem mem_sortedUnique {e : Rel} {parts : List Rel} :
    e ∈ sortedUnique parts ↔ e ∈ parts := by
  simp [sortedUnique]

private def unionOf : List Rel → Rel
  | [] => .zero
  | [a] => a
  | a :: b :: rest => .or a (unionOf (b :: rest))

private def meetOf : List Rel → Rel
  | [] => .span universalSpan
  | [a] => a
  | a :: b :: rest => .and a (meetOf (b :: rest))

private def chainOf : List Rel → Rel
  | [] => .span Span.idSpan
  | [a] => a
  | a :: b :: rest => .seq a (chainOf (b :: rest))

private def makeOr (a b : Rel) : Rel :=
  unionOf (sortedUnique ((orParts a ++ orParts b).filter (· != .zero)))

private def makeAnd (a b : Rel) : Rel :=
  let parts := andParts a ++ andParts b
  if .zero ∈ parts then .zero
  else meetOf (sortedUnique (parts.filter (· != .span universalSpan)))

private def makeSeq (a b : Rel) : Rel :=
  let parts := seqParts a ++ seqParts b
  if .zero ∈ parts then .zero
  else chainOf (parts.filter (· != .span Span.idSpan))

private theorem den_unionOf (M : Interp) (ρ : Name → PRel) (parts : List Rel) (p : GTerm × GTerm) :
    p ∈ denoteAt M ρ (unionOf parts) ↔ ∃ e ∈ parts, p ∈ denoteAt M ρ e := by
  induction parts with
  | nil => simp [unionOf, denoteAt]
  | cons a rest ih =>
    cases rest with
    | nil => simp [unionOf]
    | cons b bs =>
      simp only [unionOf, denoteAt, Set.mem_union, ih, List.mem_cons]
      aesop

private theorem den_meetOf (M : Interp) (ρ : Name → PRel) (parts : List Rel) (p : GTerm × GTerm) :
    p ∈ denoteAt M ρ (meetOf parts) ↔ ∀ e ∈ parts, p ∈ denoteAt M ρ e := by
  induction parts with
  | nil => simp [meetOf, denoteAt, den_universalSpan]
  | cons a rest ih =>
    cases rest with
    | nil => simp [meetOf]
    | cons b bs =>
      simp only [meetOf, denoteAt, Set.mem_inter_iff, ih, List.mem_cons]
      aesop

private theorem den_orParts (M : Interp) (ρ : Name → PRel) (p : GTerm × GTerm) (e : Rel) :
    (∃ a ∈ orParts e, p ∈ denoteAt M ρ a) ↔ p ∈ denoteAt M ρ e := by
  induction e with
  | or a b iha ihb =>
    simp only [orParts, denoteAt, Set.mem_union, List.mem_append]
    constructor
    · rintro ⟨c, hc | hc, hp⟩
      · exact .inl (iha.1 ⟨c, hc, hp⟩)
      · exact .inr (ihb.1 ⟨c, hc, hp⟩)
    · rintro (ha | hb)
      · obtain ⟨c, hc, hp⟩ := iha.2 ha
        exact ⟨c, .inl hc, hp⟩
      · obtain ⟨c, hc, hp⟩ := ihb.2 hb
        exact ⟨c, .inr hc, hp⟩
  | _ => simp [orParts]

private theorem den_andParts (M : Interp) (ρ : Name → PRel) (p : GTerm × GTerm) (e : Rel) :
    (∀ a ∈ andParts e, p ∈ denoteAt M ρ a) ↔ p ∈ denoteAt M ρ e := by
  induction e with
  | and a b iha ihb =>
    simp only [andParts, denoteAt, Set.mem_inter_iff, List.mem_append, ← iha, ← ihb]
    aesop
  | _ => simp [andParts]

private theorem den_chainOf_cons (M : Interp) (ρ : Name → PRel) (a : Rel) (xs : List Rel) :
    denoteAt M ρ (chainOf (a :: xs)) =
      (denoteAt M ρ a).comp (denoteAt M ρ (chainOf xs)) := by
  cases xs with
  | nil => simp [chainOf, denoteAt, den_identitySpan, comp_diagonal]
  | cons b bs => rfl

private theorem den_chainOf_append (M : Interp) (ρ : Name → PRel) (xs ys : List Rel) :
    denoteAt M ρ (chainOf (xs ++ ys)) =
      (denoteAt M ρ (chainOf xs)).comp (denoteAt M ρ (chainOf ys)) := by
  induction xs with
  | nil => simp [chainOf, denoteAt, den_identitySpan, diagonal_comp]
  | cons a xs ih =>
    simp only [List.cons_append, den_chainOf_cons, ih, pcomp_assoc]

private theorem den_seqParts (M : Interp) (ρ : Name → PRel) (e : Rel) :
    denoteAt M ρ (chainOf (seqParts e)) = denoteAt M ρ e := by
  induction e with
  | seq a b iha ihb => simp only [seqParts, denoteAt, den_chainOf_append, iha, ihb]
  | _ => rfl

private theorem den_chainOf_remove_identity (M : Interp) (ρ : Name → PRel) (parts : List Rel) :
    denoteAt M ρ (chainOf (parts.filter (· != .span Span.idSpan))) =
      denoteAt M ρ (chainOf parts) := by
  induction parts with
  | nil => rfl
  | cons a rest ih =>
    by_cases ha : a = .span Span.idSpan
    · subst a
      simpa [List.filter_cons, den_chainOf_cons, denoteAt, den_identitySpan, diagonal_comp] using ih
    · simp [ha, den_chainOf_cons, ih]

private theorem den_chainOf_zero (M : Interp) (ρ : Name → PRel) (parts : List Rel)
    (hz : RelOf.zero ∈ parts) : denoteAt M ρ (chainOf parts) = ∅ := by
  induction parts with
  | nil => simp at hz
  | cons a rest ih =>
    rw [List.mem_cons] at hz
    rcases hz with rfl | hz
    · simp [den_chainOf_cons, denoteAt, empty_pcomp]
    · simp [den_chainOf_cons, ih hz, pcomp_empty]

private theorem den_makeOr (M : Interp) (ρ : Name → PRel) (a b : Rel) :
    denoteAt M ρ (makeOr a b) = (denoteAt M ρ a ∪ denoteAt M ρ b) := by
  ext p
  simp only [makeOr, den_unionOf, mem_sortedUnique, List.mem_filter, List.mem_append, Set.mem_union]
  rw [← den_orParts M ρ p a, ← den_orParts M ρ p b]
  constructor
  · rintro ⟨e, ⟨he | he, -⟩, hp⟩
    · exact Or.inl ⟨e, he, hp⟩
    · exact Or.inr ⟨e, he, hp⟩
  · rintro (⟨e, he, hp⟩ | ⟨e, he, hp⟩)
    all_goals
      have hn : e ≠ .zero := fun h => by simp [h, denoteAt] at hp
      exact ⟨e, ⟨by tauto, by simpa using hn⟩, hp⟩

private theorem den_makeAnd (M : Interp) (ρ : Name → PRel) (a b : Rel) :
    denoteAt M ρ (makeAnd a b) = (denoteAt M ρ a ∩ denoteAt M ρ b) := by
  dsimp only [makeAnd]
  split
  · rename_i hz
    ext p
    simp only [denoteAt, Set.mem_empty_iff_false, false_iff, Set.mem_inter_iff]
    intro h
    have ha := (den_andParts M ρ p a).2 h.1
    have hb := (den_andParts M ρ p b).2 h.2
    rcases List.mem_append.mp hz with hza | hzb
    · simpa [denoteAt] using ha .zero hza
    · simpa [denoteAt] using hb .zero hzb
  · ext p
    simp only [den_meetOf, mem_sortedUnique, List.mem_filter, List.mem_append, Set.mem_inter_iff]
    rw [← den_andParts M ρ p a, ← den_andParts M ρ p b]
    constructor
    · intro h
      have take : ∀ e, e ∈ andParts a ∨ e ∈ andParts b → p ∈ denoteAt M ρ e := by
        intro e he
        by_cases hue : e = .span universalSpan
        · simp [hue, denoteAt, den_universalSpan]
        · exact h e ⟨he, by simpa using hue⟩
      exact ⟨fun e he => take e (.inl he), fun e he => take e (.inr he)⟩
    · rintro ⟨ha, hb⟩ e ⟨he | he, -⟩
      · exact ha e he
      · exact hb e he

private theorem den_makeSeq (M : Interp) (ρ : Name → PRel) (a b : Rel) :
    denoteAt M ρ (makeSeq a b) = (denoteAt M ρ a).comp (denoteAt M ρ b) := by
  dsimp only [makeSeq]
  split
  · rename_i hz
    rw [← den_seqParts M ρ a, ← den_seqParts M ρ b, ← den_chainOf_append]
    exact (den_chainOf_zero M ρ _ hz).symm
  · rw [den_chainOf_remove_identity, den_chainOf_append, den_seqParts, den_seqParts]

private def normalizeFacing (backward : Bool) : Rel → Rel
  | .zero => .zero
  | .span s => .span (if backward then s.swap else s)
  | .or a b => makeOr (normalizeFacing backward a) (normalizeFacing backward b)
  | .and a b => makeAnd (normalizeFacing backward a) (normalizeFacing backward b)
  | .seq a b => if backward then makeSeq (normalizeFacing true b) (normalizeFacing true a)
    else makeSeq (normalizeFacing false a) (normalizeFacing false b)
  | .conv a => normalizeFacing (!backward) a
  | .call n => if backward then .conv (.call n) else .call n

private def orient (backward : Bool) (R : PRel) : PRel :=
  if backward then R.inv else R

private theorem den_normalizeFacing (M : Interp) (ρ : Name → PRel) (e : Rel) (b : Bool) :
    denoteAt M ρ (normalizeFacing b e) = orient b (denoteAt M ρ e) := by
  induction e generalizing b with
  | zero => cases b <;> rfl
  | span s => cases b <;> simp [normalizeFacing, orient, denoteAt, den_swap]
  | or a c iha ihc =>
    rw [normalizeFacing, den_makeOr, iha, ihc]
    cases b <;> rfl
  | and a c iha ihc =>
    rw [normalizeFacing, den_makeAnd, iha, ihc]
    cases b <;> rfl
  | seq a c iha ihc =>
    cases b
    · simp [normalizeFacing, denoteAt, den_makeSeq, iha, ihc, orient]
    · simp [normalizeFacing, denoteAt, den_makeSeq, iha, ihc, orient, pinv_comp]
  | conv a ih =>
    rw [normalizeFacing, ih]
    cases b <;> rfl
  | call n => cases b <;> rfl

/-- Normalize choices, meets and chains, and push converse to calls or spans. -/
def normalize (e : Rel) : Rel := normalizeFacing false e

@[simp] theorem normalize_double_converse (e : Rel) : normalize (.conv (.conv e)) = normalize e := by
  simp only [normalize, normalizeFacing, Bool.not_false, Bool.not_true]

theorem normalize_denoteAt (M : Interp) (ρ : Name → PRel) (e : Rel) :
    denoteAt M ρ (normalize e) = denoteAt M ρ e :=
  den_normalizeFacing M ρ e false

/-- Normalize definition bodies without changing their names or interpretation. -/
def normalizeProgram (P : Program) : Program :=
  { P with defs := P.defs.map fun d => (d.1, normalize d.2) }

theorem normalizeProgram_body (P : Program) (n : Name) :
    (normalizeProgram P).body n = normalize (P.body n) := by
  have mapLookup : ∀ ds : List (Name × Rel),
      (ds.map fun d => (d.1, normalize d.2)).lookup n = (ds.lookup n).map normalize := by
    intro ds
    induction ds with
    | nil => rfl
    | cons hd tl ih =>
      obtain ⟨name, body⟩ := hd
      cases hn : n == name <;> simp [List.lookup, ih, hn]
  simp only [normalizeProgram, ProgramOf.body, mapLookup]
  cases h : P.defs.lookup n <;> rfl

theorem normalizeProgram_stepAt (P : Program) (M : Interp) :
    (normalizeProgram P).stepAt M = P.stepAt M := by
  ext ρ n p
  change p ∈ denoteAt M ρ ((normalizeProgram P).body n) ↔ p ∈ denoteAt M ρ (P.body n)
  rw [normalizeProgram_body, normalize_denoteAt]

theorem normalize_pairs (P : Program) (e : Rel) :
    (normalizeProgram P).pairs (normalize e) = P.pairs e := by
  simp only [ProgramOf.pairs, ProgramOf.semAt, ProgramOf.meaningAt, normalize_denoteAt]
  rw [show (normalizeProgram P).sorts = P.sorts from rfl, normalizeProgram_stepAt]

private def Checked (nameOk : Name → Prop) (spanOk : Span → Prop) : Rel → Prop
  | .zero => True
  | .span s => spanOk s
  | .call name => nameOk name
  | .or a b | .and a b | .seq a b => Checked nameOk spanOk a ∧ Checked nameOk spanOk b
  | .conv a => Checked nameOk spanOk a

private theorem checked_iff (nameOk : Name → Prop) (spanOk : Span → Prop) (e : Rel) :
    Checked nameOk spanOk e ↔
      (∀ n ∈ e.calls, nameOk n) ∧ (∀ s ∈ e.spans, spanOk s) := by
  induction e <;>
    simp_all [Checked, RelOf.calls, RelOf.spans, or_imp, forall_and, and_assoc, and_comm, and_left_comm]

private theorem checked_parts {nameOk : Name → Prop} {spanOk : Span → Prop} {e : Rel}
    (h : Checked nameOk spanOk e) :
    (∀ x ∈ orParts e, Checked nameOk spanOk x) ∧
    (∀ x ∈ andParts e, Checked nameOk spanOk x) ∧
    (∀ x ∈ seqParts e, Checked nameOk spanOk x) := by
  induction e <;>
    simp_all [orParts, andParts, seqParts, List.mem_append, or_imp, forall_and, Checked]

private theorem checked_unionOf {nameOk : Name → Prop} {spanOk : Span → Prop} (parts : List Rel)
    (h : ∀ x ∈ parts, Checked nameOk spanOk x) : Checked nameOk spanOk (unionOf parts) := by
  induction parts with
  | nil => exact trivial
  | cons a xs ih =>
    cases xs with
    | nil => exact h _ (List.mem_cons_self ..)
    | cons b xs =>
      exact ⟨h _ (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

private theorem checked_meetOf {nameOk : Name → Prop} {spanOk : Span → Prop} (parts : List Rel)
    (htop : spanOk universalSpan) (h : ∀ x ∈ parts, Checked nameOk spanOk x) :
    Checked nameOk spanOk (meetOf parts) := by
  induction parts with
  | nil => exact htop
  | cons a xs ih =>
    cases xs with
    | nil => exact h _ (List.mem_cons_self ..)
    | cons b xs =>
      exact ⟨h _ (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

private theorem checked_chainOf {nameOk : Name → Prop} {spanOk : Span → Prop} (parts : List Rel)
    (hid : spanOk Span.idSpan) (h : ∀ x ∈ parts, Checked nameOk spanOk x) :
    Checked nameOk spanOk (chainOf parts) := by
  induction parts with
  | nil => exact hid
  | cons a xs ih =>
    cases xs with
    | nil => exact h _ (List.mem_cons_self ..)
    | cons b xs =>
      exact ⟨h _ (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

private theorem checked_makeOr {nameOk : Name → Prop} {spanOk : Span → Prop} {a b : Rel}
    (ha : Checked nameOk spanOk a) (hb : Checked nameOk spanOk b) :
    Checked nameOk spanOk (makeOr a b) := by
  apply checked_unionOf
  intro x hx
  have hx' := (List.mem_filter.1 (mem_sortedUnique.1 hx)).1
  exact (List.mem_append.1 hx').elim ((checked_parts ha).1 x) ((checked_parts hb).1 x)

private theorem checked_makeAnd {nameOk : Name → Prop} {spanOk : Span → Prop} {a b : Rel}
    (htop : spanOk universalSpan) (ha : Checked nameOk spanOk a) (hb : Checked nameOk spanOk b) :
    Checked nameOk spanOk (makeAnd a b) := by
  dsimp only [makeAnd]
  split
  · exact trivial
  · apply checked_meetOf _ htop
    intro x hx
    have hx' := (List.mem_filter.1 (mem_sortedUnique.1 hx)).1
    exact (List.mem_append.1 hx').elim ((checked_parts ha).2.1 x) ((checked_parts hb).2.1 x)

private theorem checked_makeSeq {nameOk : Name → Prop} {spanOk : Span → Prop} {a b : Rel}
    (hid : spanOk Span.idSpan) (ha : Checked nameOk spanOk a) (hb : Checked nameOk spanOk b) :
    Checked nameOk spanOk (makeSeq a b) := by
  dsimp only [makeSeq]
  split
  · exact trivial
  · apply checked_chainOf _ hid
    intro x hx
    exact (List.mem_append.1 (List.mem_filter.1 hx).1).elim ((checked_parts ha).2.2 x) ((checked_parts hb).2.2 x)

private theorem checked_normalizeFacing {nameOk : Name → Prop} {spanOk : Span → Prop}
    (hid : spanOk Span.idSpan) (htop : spanOk universalSpan) (hswap : ∀ s, spanOk s → spanOk s.swap)
    (q : Rel) (b : Bool) (h : Checked nameOk spanOk q) : Checked nameOk spanOk (normalizeFacing b q) := by
  induction q generalizing b with
  | zero => exact trivial
  | span s =>
    cases b
    · exact h
    · exact hswap s h
  | call name => cases b <;> exact h
  | or a c iha ihc =>
    exact checked_makeOr (iha b h.1) (ihc b h.2)
  | and a c iha ihc =>
    exact checked_makeAnd htop (iha b h.1) (ihc b h.2)
  | seq a c iha ihc =>
    cases b
    · exact checked_makeSeq hid (iha false h.1) (ihc false h.2)
    · exact checked_makeSeq hid (ihc true h.2) (iha true h.1)
  | conv a ih => exact ih (!b) h

/-- Normalization never introduces a call to a new definition name. -/
theorem normalize_calls (q : Rel) : (normalize q).calls ⊆ q.calls := by
  let nameOk := fun n => n ∈ q.calls
  let spanOk := fun _ : Span => True
  have h := (checked_iff nameOk spanOk q).2 ⟨fun _ hn => hn, fun _ _ => trivial⟩
  intro n hn
  exact ((checked_iff nameOk spanOk (normalize q)).1
    (checked_normalizeFacing (by trivial) (by trivial) (fun _ _ => trivial) q false h)).1 n hn

/-- Normalization preserves first-order syntax, including the identity spans
used by the normal forms. -/
theorem normalize_firstOrder (q : Rel) (hq : ∀ s ∈ q.spans, s.firstOrder = true) :
    ∀ s ∈ (normalize q).spans, s.firstOrder = true := by
  let nameOk := fun _ : Name => True
  let spanOk := fun s : Span => s.firstOrder = true
  have h := (checked_iff nameOk spanOk q).2 ⟨fun _ _ => trivial, hq⟩
  have hid : spanOk Span.idSpan := rfl
  have htop : spanOk universalSpan := rfl
  have hswap (s : Span) (hs : spanOk s) : spanOk s.swap := by
    dsimp [spanOk] at hs ⊢
    rwa [Span.firstOrder_swap]
  exact ((checked_iff nameOk spanOk (normalize q)).1
    (checked_normalizeFacing hid htop hswap q false h)).2

theorem normalizeProgram_wellFormed {P : Program} {q : Rel} (h : P.WellFormed q) :
    (normalizeProgram P).WellFormed (normalize q) := by
  obtain ⟨hnd, hnames, hsorts, hspans⟩ := h
  have hdefs : (normalizeProgram P).defs.map Prod.fst = P.defs.map Prod.fst := by
    simp [normalizeProgram, List.map_map, Function.comp_def]
  refine ⟨hdefs ▸ hnd, ?_, hsorts, ?_⟩
  · intro n hn
    rw [hdefs]
    apply hnames n
    rcases List.mem_append.1 hn with hn | hn
    · exact List.mem_append_left _ (normalize_calls q hn)
    · obtain ⟨d, hd, hn⟩ := List.mem_flatMap.1 hn
      obtain ⟨original, horiginal, rfl⟩ := List.mem_map.1 hd
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨original, horiginal, normalize_calls _ hn⟩)
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · exact normalize_firstOrder q (fun s h => hspans s (List.mem_append_left _ h)) s hs
    · obtain ⟨d, hd, hs⟩ := List.mem_flatMap.1 hs
      obtain ⟨original, horiginal, rfl⟩ := List.mem_map.1 hd
      exact normalize_firstOrder original.2
        (fun s h => hspans s (List.mem_append_right _ (List.mem_flatMap.2 ⟨original, horiginal, h⟩))) s hs

private def factorOr (a b : Rel) : Rel :=
  match a, b with
  | .seq a₁ a₂, .seq b₁ b₂ =>
    if a₁ = b₁ then .seq a₁ (.or a₂ b₂)
    else if a₂ = b₂ then .seq (.or a₁ b₁) a₂
    else .or a b
  | _, _ => .or a b

private theorem pcomp_union (R S T : PRel) : R.comp (S ∪ T) = R.comp S ∪ R.comp T := by
  ext p
  constructor
  · rintro ⟨m, hr, hs | ht⟩
    · exact Or.inl ⟨m, hr, hs⟩
    · exact Or.inr ⟨m, hr, ht⟩
  · rintro (⟨m, hr, hs⟩ | ⟨m, hr, ht⟩)
    · exact ⟨m, hr, Or.inl hs⟩
    · exact ⟨m, hr, Or.inr ht⟩

private theorem union_pcomp (R S T : PRel) : (R ∪ S).comp T = R.comp T ∪ S.comp T := by
  ext p
  constructor
  · rintro ⟨m, hr | hs, ht⟩
    · exact Or.inl ⟨m, hr, ht⟩
    · exact Or.inr ⟨m, hs, ht⟩
  · rintro (⟨m, hr, ht⟩ | ⟨m, hs, ht⟩)
    · exact ⟨m, Or.inl hr, ht⟩
    · exact ⟨m, Or.inr hs, ht⟩

private theorem den_factorOr (M : Interp) (ρ : Name → PRel) (a b : Rel) :
    denoteAt M ρ (factorOr a b) = denoteAt M ρ a ∪ denoteAt M ρ b := by
  cases a <;> cases b <;> try rfl
  next a₁ a₂ b₁ b₂ =>
    by_cases h₁ : a₁ = b₁
    · subst b₁
      simp [factorOr, denoteAt, pcomp_union]
    · by_cases h₂ : a₂ = b₂
      · subst b₂
        simp [factorOr, h₁, denoteAt, union_pcomp]
      · simp [factorOr, h₁, h₂, denoteAt]

/-- Factor a shared first or last factor of two composition alternatives. -/
def factor : Rel → Rel
  | .or a b => factorOr (factor a) (factor b)
  | .and a b => .and (factor a) (factor b)
  | .seq a b => .seq (factor a) (factor b)
  | .conv a => .conv (factor a)
  | e => e

theorem factor_denoteAt (M : Interp) (ρ : Name → PRel) (e : Rel) :
    denoteAt M ρ (factor e) = denoteAt M ρ e := by
  induction e <;> simp [factor, denoteAt, den_factorOr, *]

theorem factor_pairs (P : Program) (e : Rel) : P.pairs (factor e) = P.pairs e :=
  factor_denoteAt P.sorts.interp (P.meaningAt P.sorts.interp) e

end RwLog.Optimized
