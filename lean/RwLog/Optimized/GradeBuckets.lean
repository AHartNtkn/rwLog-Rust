import RwLog.Optimized.Graded
import RwLog.Optimized.Dependency

/-!
# Incremental evaluation at one exact source weight

A call at weight `w` reads the stored bucket for `w - 1`. A join reads the
two stored positive weights that sum to `w`. Union and converse traverse
only current-weight syntax. Extending the table evaluates the new bucket
and leaves all smaller buckets intact.
-/

namespace RwLog.Optimized.GradeBuckets

theorem derive_positive {P : Program} {w : Nat} {q : Rel} {s : Span}
    (h : GradedDerives P w q s) : 0 < w := by
  induction h <;> omega

def inputs : Rel → List Rel
  | .zero | .span _ | .call _ => []
  | .or a b | .seq a b | .and a b => [a, b]
  | .conv a => [a]

def parts (q : Rel) : List Rel :=
  q :: match q with
  | .zero | .span _ | .call _ => []
  | .or a b | .seq a b | .and a b => parts a ++ parts b
  | .conv a => parts a

theorem self_parts (q : Rel) : q ∈ parts q := by
  rw [parts.eq_def]
  exact List.mem_cons_self

theorem parts_inputs (root : Rel) {q child : Rel} (hq : q ∈ parts root) (hc : child ∈ inputs q) :
    child ∈ parts root := by
  induction root with
  | zero | span | call => simp_all [parts, inputs]
  | conv a ih =>
    simp only [parts, List.mem_cons] at hq ⊢
    rcases hq with he | hq
    · subst q
      have he : child = a := by simpa [inputs] using hc
      subst child
      exact Or.inr (self_parts a)
    · exact Or.inr (ih hq)
  | or a b iha ihb | seq a b iha ihb | and a b iha ihb =>
    simp only [parts, List.mem_cons, List.mem_append] at hq ⊢
    rcases hq with he | hq | hq
    · subst q
      have h : child = a ∨ child = b := by simpa [inputs] using hc
      rcases h with he | he
      · subst child
        exact Or.inr (Or.inl (self_parts a))
      · subst child
        exact Or.inr (Or.inr (self_parts b))
    · exact Or.inr (Or.inl (iha hq))
    · exact Or.inr (Or.inr (ihb hq))

def expressions (P : Program) (q : Rel) : List Rel :=
  (.zero :: (parts q ++ P.defs.flatMap (fun d => parts d.2))).eraseDups

structure Closed (P : Program) (exprs : List Rel) : Prop where
  children : ∀ q ∈ exprs, ∀ child ∈ inputs q, child ∈ exprs
  bodies : ∀ name, P.body name ∈ exprs

theorem target_mem (P : Program) (q : Rel) : q ∈ expressions P q := by
  simp [expressions, self_parts]

theorem expressions_closed (P : Program) (q : Rel) : Closed P (expressions P q) := by
  constructor
  · intro expr he child hc
    simp only [expressions, List.mem_eraseDups, List.mem_cons, List.mem_append, List.mem_flatMap] at he ⊢
    rcases he with rfl | he | ⟨entry, hm, he⟩
    · simp [inputs] at hc
    · exact Or.inr (Or.inl (parts_inputs _ he hc))
    · exact Or.inr (Or.inr ⟨entry, hm, parts_inputs _ he hc⟩)
  · intro name
    simp only [expressions, List.mem_eraseDups, List.mem_cons, List.mem_append, List.mem_flatMap]
    rcases Dependency.body_eq_zero_or_mem P name with he | hm
    · exact Or.inl he
    · exact Or.inr (Or.inr ⟨(name, P.body name), hm, self_parts _⟩)

abbrev Read := Nat → Rel → List Span

def splits (w : Nat) : List Nat := (List.range w).filter (fun u => decide (0 < u))

theorem mem_splits {w u : Nat} : u ∈ splits w ↔ 0 < u ∧ u < w := by
  simp [splits, and_comm]

def combineAt (read : Read) (w : Nat) (op : Span → Span → Option Span) (a b : Rel) : List Span :=
  (splits w).flatMap fun u =>
    (read u a).flatMap fun x => (read (w - u) b).filterMap (op x)

def step (P : Program) (read : Read) (w : Nat) : Rel → List Span
  | .zero => []
  | .span s => if w = 1 then [s] else []
  | .or a b => step P read w a ++ step P read w b
  | .seq a b => combineAt read w Span.compose a b
  | .and a b => combineAt read w Span.meet a b
  | .conv a => (step P read w a).map Span.swap
  | .call name => if w = 0 then [] else read (w - 1) (P.body name)

private theorem mem_combineAt {P : Program} {read : Read} {w : Nat} {a b : Rel}
    {op : Span → Span → Option Span} {s : Span}
    (left : ∀ u < w, ∀ span, span ∈ read u a ↔ GradedDerives P u a span)
    (right : ∀ v < w, ∀ span, span ∈ read v b ↔ GradedDerives P v b span) :
    s ∈ combineAt read w op a b ↔
      ∃ u v x y, GradedDerives P u a x ∧ GradedDerives P v b y ∧ u + v = w ∧ op x y = some s := by
  simp only [combineAt, List.mem_flatMap, List.mem_filterMap, mem_splits]
  constructor
  · rintro ⟨u, ⟨hpos, hu⟩, x, hx, y, hy, hop⟩
    exact ⟨u, w - u, x, y, (left u hu x).mp hx, (right (w - u) (by omega) y).mp hy, by omega, hop⟩
  · rintro ⟨u, v, x, y, hx, hy, hsum, hop⟩
    have hpos := derive_positive hx
    have hpos' := derive_positive hy
    have hu : u < w := by omega
    have hv : v < w := by omega
    exact ⟨u, ⟨hpos, hu⟩, x, (left u hu x).mpr hx, y,
      by rw [show w - u = v by omega]; exact (right v hv y).mpr hy, hop⟩

private theorem call_weight {P : Program} {w : Nat} {q : Rel} {s : Span} {name : Name}
    (h : GradedDerives P w q s) (he : q = .call name) :
    ∃ k, k + 1 = w ∧ GradedDerives P k (P.body name) s := by
  cases h <;> cases he
  exact ⟨_, rfl, by assumption⟩

theorem mem_step {P : Program} {exprs : List Rel} (hc : Closed P exprs)
    (read : Read) (w : Nat)
    (hr : ∀ u < w, ∀ q ∈ exprs, ∀ s, s ∈ read u q ↔ GradedDerives P u q s)
    (q : Rel) (hq : q ∈ exprs) (s : Span) : s ∈ step P read w q ↔ GradedDerives P w q s := by
  induction q generalizing s with
  | zero => exact ⟨by simp [step], fun h => by cases h⟩
  | span t =>
    constructor
    · by_cases hw : w = 1
      · subst w
        intro hm
        have he : s = t := by simpa [step] using hm
        subst s
        exact .span _
      · simp [step, hw]
    · intro h
      cases h
      simp [step]
  | or a b iha ihb =>
    rw [step, List.mem_append, iha (hc.children _ hq _ (by simp [inputs])),
      ihb (hc.children _ hq _ (by simp [inputs]))]
    exact ⟨fun h => h.elim GradedDerives.orl GradedDerives.orr, fun h => by cases h <;> tauto⟩
  | seq a b =>
    rw [step, mem_combineAt
      (fun u hu t => hr u hu a (hc.children _ hq _ (by simp [inputs])) t)
      (fun v hv t => hr v hv b (hc.children _ hq _ (by simp [inputs])) t)]
    constructor
    · rintro ⟨u, v, x, y, hx, hy, rfl, hs⟩
      exact .seq hx hy hs
    · intro h
      cases h with
      | seq hx hy hmatch => exact ⟨_, _, _, _, hx, hy, rfl, hmatch⟩
  | and a b =>
    rw [step, mem_combineAt
      (fun u hu t => hr u hu a (hc.children _ hq _ (by simp [inputs])) t)
      (fun v hv t => hr v hv b (hc.children _ hq _ (by simp [inputs])) t)]
    constructor
    · rintro ⟨u, v, x, y, hx, hy, rfl, hs⟩
      exact .and hx hy hs
    · intro h
      cases h with
      | and hx hy hmatch => exact ⟨_, _, _, _, hx, hy, rfl, hmatch⟩
  | conv a ih =>
    rw [step, List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact .conv ((ih (hc.children _ hq _ (by simp [inputs])) _).mp ht)
    · intro h
      cases h with
      | conv h => exact ⟨_, (ih (hc.children _ hq _ (by simp [inputs])) _).mpr h, rfl⟩
  | call name =>
    cases w with
    | zero =>
      rw [step, ite_eq_left rfl]
      exact ⟨by simp, fun h => (Nat.lt_irrefl 0 (derive_positive h)).elim⟩
    | succ w =>
      rw [step, ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one, hr w (Nat.lt_succ_self _) _ (hc.bodies _) s]
      refine ⟨GradedDerives.call, fun h => ?_⟩
      obtain ⟨k, he, hk⟩ := call_weight h rfl
      have he' : k = w := by omega
      exact he' ▸ hk

abbrev Bucket := List (Rel × List Span)
abbrev Table := Array Bucket

def read (table : Table) (w : Nat) (q : Rel) : List Span :=
  ((table[w]?.getD []).lookup q).getD []

def extend (P : Program) (exprs : List Rel) (table : Table) : Table :=
  table.push (exprs.map fun q => (q, step P (read table) table.size q))

def Exact (P : Program) (exprs : List Rel) (table : Table) : Prop :=
  ∀ w < table.size, ∀ q ∈ exprs, ∀ s, s ∈ read table w q ↔ GradedDerives P w q s

private theorem lookup_mapped (exprs : List Rel) (f : Rel → List Span) {q : Rel}
    (hq : q ∈ exprs) : (exprs.map fun x => (x, f x)).lookup q = some (f q) := by
  induction exprs with
  | nil => simp at hq
  | cons a rest ih =>
    by_cases he : q = a
    · subst a
      simp
    · have hs : q ∈ rest := (List.mem_cons.mp hq).resolve_left he
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr he, ih hs]

theorem read_extend_before (P : Program) (exprs : List Rel) (table : Table) {w : Nat}
    (hw : w < table.size) (q : Rel) : read (extend P exprs table) w q = read table w q := by
  simp [read, extend, Array.getElem?_push, hw, Nat.ne_of_lt hw]

theorem read_extend_new (P : Program) (exprs : List Rel) (table : Table) {q : Rel}
    (hq : q ∈ exprs) : read (extend P exprs table) table.size q = step P (read table) table.size q := by
  simp [read, extend, lookup_mapped _ _ hq]

theorem Exact.extend {P : Program} {exprs : List Rel} {table : Table}
    (h : Exact P exprs table) (hc : Closed P exprs) : Exact P exprs (extend P exprs table) := by
  intro w hw q hq s
  have hw' : w < table.size + 1 := by simpa [GradeBuckets.extend] using hw
  by_cases hlt : w < table.size
  · rw [read_extend_before P exprs table hlt q]
    exact h w hlt q hq s
  · obtain rfl : w = table.size := by omega
    rw [read_extend_new P exprs table hq]
    exact mem_step hc _ _ h _ hq _

/-- Resume exact source levels, running just the additional requested
buckets. The caller can keep the resulting table for later requests. -/
def run (P : Program) (exprs : List Rel) (table : Table) : Nat → Table
  | 0 => table
  | extra + 1 => run P exprs (extend P exprs table) extra

theorem Exact.run {P : Program} {exprs : List Rel} {table : Table}
    (h : Exact P exprs table) (hc : Closed P exprs) (extra : Nat) : Exact P exprs (run P exprs table extra) := by
  induction extra generalizing table with
  | zero => exact h
  | succ extra ih => exact ih (h.extend hc)

theorem run_size (P : Program) (exprs : List Rel) (table : Table) (extra : Nat) :
    (run P exprs table extra).size = table.size + extra := by
  induction extra generalizing table with
  | zero => rfl
  | succ extra ih =>
    rw [run, ih]
    simp [extend]
    omega

theorem run_preserves (P : Program) (exprs : List Rel) (table : Table) (extra : Nat) {w : Nat}
    (hw : w < table.size) (q : Rel) : read (run P exprs table extra) w q = read table w q := by
  induction extra generalizing table with
  | zero => rfl
  | succ extra ih =>
    rw [run, ih (extend P exprs table) (by simp [extend]; omega), read_extend_before P exprs table hw q]

/-- A smaller request reads only the buckets it admits. -/
def readThrough (table : Table) (budget : Nat) (q : Rel) : List GradedSpan :=
  (List.range (budget + 1)).flatMap fun w => (read table w q).map fun span => (w, span)

theorem readThrough_spec {P : Program} {exprs : List Rel} {table : Table}
    (h : Exact P exprs table) {q : Rel} (hq : q ∈ exprs) {budget : Nat} (hb : budget < table.size)
    (w : Nat) (span : Span) :
    (w, span) ∈ readThrough table budget q ↔ (w, span) ∈ gradedAnswers P budget q := by
  simp only [readThrough, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, mem_gradedAnswers]
  constructor
  · rintro ⟨k, hk, s, hs, hw, hspan⟩
    subst k
    subst s
    exact ⟨(h w (by omega) q hq span).mp hs, by omega⟩
  · rintro ⟨hs, hw⟩
    exact ⟨w, by omega, span, (h w (by omega) q hq span).mpr hs, rfl, rfl⟩

/-- Start at weight zero. The table can be reused by further `run` calls. -/
def start (P : Program) (q : Rel) (budget : Nat) : Table :=
  run P (expressions P q) #[] (budget + 1)

theorem start_exact (P : Program) (q : Rel) (budget : Nat) :
    Exact P (expressions P q) (start P q budget) := by
  have h : Exact P (expressions P q) #[] := by simp [Exact]
  exact h.run (expressions_closed P q) _

theorem start_read_spec (P : Program) (q : Rel) (budget w : Nat) (span : Span) :
    (w, span) ∈ readThrough (start P q budget) budget q ↔
      (w, span) ∈ gradedAnswers P budget q := by
  apply readThrough_spec (start_exact P q budget) (target_mem P q)
  simp [start, run_size]

private def testSpan : Span := ⟨.sym "z", .sym "z", []⟩
private def testName : Rel := .call "r"
private def testProgram : Program := ⟨[("r", .or (.span testSpan) testName)], []⟩
private def testQuery : Rel := .seq testName testName

#guard (readThrough (start testProgram testQuery 3) 3 testQuery).isEmpty
#guard (readThrough (start testProgram testQuery 4) 4 testQuery).map Prod.fst == [4]
#guard (readThrough (start testProgram testQuery 7) 5 testQuery).map Prod.fst == [4, 5, 5]

end RwLog.Optimized.GradeBuckets
