import RwLog.Optimized.IndexedJoins
import RwLog.Optimized.Observation

/-!
# Checked source entry for finite indexed joins

Use the same ground-input fragment read by the native finite closure planner:
zero, unions, and unconstrained ground spans. The recognizer selects a
three-factor triangle or a nonempty composition chain, constructs one common
finite carrier, and passes every factor through the checked ground decoder.
Unsupported syntax and insufficient pair capacity leave the query pending.

The counters returned here come from decoding, index compilation, and the
selected join. Source shape recognition, carrier construction and host
allocation have independent costs.
-/

namespace RwLog.Optimized.FiniteJoinPlan

open IndexedJoins

variable {n : Nat}

abbrev GroundPair := Closure.GroundPair
abbrev GroundRows := List GroundPair

def ground (t : Pat) : Option GTerm :=
  match t with
  | .var _ => none
  | .sym name => some (.sym name)
  | .app l r => do
    let a ← ground l
    let b ← ground r
    pure (.app a b)

theorem ground_sound {t : Pat} {u : GTerm} (h : ground t = some u) (σ : Nat → GTerm) :
    t.bind σ = u := by
  induction t generalizing u with
  | var _ => contradiction
  | sym name =>
    have he : Term.sym name = u := Option.some.inj h
    exact he
  | app l r ihL ihR =>
    unfold ground at h
    cases hl : ground l with
    | none => simp [hl] at h
    | some a =>
      cases hr : ground r with
      | none => simp [hl, hr] at h
      | some b =>
        simp [hl, hr] at h
        change (l.bind σ).app (r.bind σ) = _
        rw [ihL hl, ihR hr, h]

@[simp] theorem ground_pattern (t : GTerm) : ground (Closure.groundPattern t) = some t := by
  induction t with
  | var v => exact v.elim
  | sym _ => rfl
  | app l r ihL ihR =>
    change (do
      let a ← ground (Closure.groundPattern l)
      let b ← ground (Closure.groundPattern r)
      pure (Term.app a b)) = some (Term.app l r)
    rw [ihL, ihR]
    rfl

def readRows : Rel → Option GroundRows
  | .zero => some []
  | .span sp =>
    match sp.c with
    | [] => do
      let l ← ground sp.l
      let r ← ground sp.r
      pure [(l, r)]
    | _ :: _ => none
  | .or a b => do
      let l ← readRows a
      let r ← readRows b
      pure (l ++ r)
  | _ => none

def rowPairs (rows : GroundRows) : PRel := {p | p ∈ rows}

theorem readRows_denote {q : Rel} {rows : GroundRows} (h : readRows q = some rows)
    (M : Interp) (ρ : Name → PRel) : denoteAt M ρ q = rowPairs rows := by
  induction q generalizing rows with
  | zero =>
    obtain rfl : ([] : GroundRows) = rows := Option.some.inj h
    ext p
    simp [denoteAt, rowPairs]
  | span sp =>
    obtain ⟨l, r, constraints⟩ := sp
    cases constraints with
    | cons c cs => contradiction
    | nil =>
      cases hl : ground l with
      | none => simp [readRows, hl] at h
      | some a =>
        cases hr : ground r with
        | none => simp [readRows, hl, hr] at h
        | some b =>
          simp [readRows, hl, hr] at h
          rw [← h]
          ext ⟨x, y⟩
          change (∃ σ : Nat → GTerm, x = l.bind σ ∧ y = r.bind σ ∧
            ∀ c ∈ ([] : Store), c.bind σ ∈ M) ↔ (x, y) ∈ [(a, b)]
          simp only [ground_sound hl, ground_sound hr, List.not_mem_nil,
            false_implies, implies_true, and_true, List.mem_singleton, Prod.mk.injEq]
          exact ⟨fun ⟨_, he⟩ => he, fun he => ⟨fun _ => .sym "", he⟩⟩
  | or a b ihA ihB =>
    cases ha : readRows a with
    | none => simp [readRows, ha] at h
    | some left =>
      cases hb : readRows b with
      | none => simp [readRows, ha, hb] at h
      | some right =>
        simp [readRows, ha, hb] at h
        rw [← h, denoteAt, ihA ha, ihB hb]
        ext p
        exact List.mem_append.symm
  | and _ _ _ _ | seq _ _ _ _ | conv _ _ | call _ => contradiction

theorem readRows_pairs {q : Rel} {rows : GroundRows} (h : readRows q = some rows) (P : Program) :
    P.pairs q = rowPairs rows :=
  readRows_denote h _ _

private def identity : PRel := {p | p.1 = p.2}

private theorem comp_identity (r : PRel) : r.comp identity = r := by
  ext ⟨x, z⟩
  change (∃ y, (x, y) ∈ r ∧ y = z) ↔ (x, z) ∈ r
  exact ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨z, h, rfl⟩⟩

private theorem identity_comp (r : PRel) : identity.comp r = r := by
  ext ⟨x, z⟩
  change (∃ y, x = y ∧ (y, z) ∈ r) ↔ (x, z) ∈ r
  exact ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨x, rfl, h⟩⟩

private theorem comp_assoc (r s t : PRel) : (r.comp s).comp t = r.comp (s.comp t) := by
  ext ⟨x, z⟩
  change (∃ y, (∃ w, (x, w) ∈ r ∧ (w, y) ∈ s) ∧ (y, z) ∈ t) ↔
    ∃ w, (x, w) ∈ r ∧ ∃ y, (w, y) ∈ s ∧ (y, z) ∈ t
  exact ⟨fun ⟨y, ⟨w, hr, hs⟩, ht⟩ => ⟨w, hr, y, hs, ht⟩,
    fun ⟨w, hr, y, hs, ht⟩ => ⟨y, ⟨w, hr, hs⟩, ht⟩⟩

def chain : List PRel → PRel
  | [] => identity
  | r :: rest => r.comp (chain rest)

private theorem chain_append (a b : List PRel) : chain (a ++ b) = (chain a).comp (chain b) := by
  induction a with
  | nil => exact (identity_comp _).symm
  | cons r a ih => rw [List.cons_append, chain, ih, chain, comp_assoc]

/-- Flatten any association of composition while preserving leaf order. -/
def readChain (q : Rel) : Option (List GroundRows) :=
  match q with
  | .seq a b => do
    let left ← readChain a
    let right ← readChain b
    pure (left ++ right)
  | q => (readRows q).map fun part => [part]

private theorem readChain_leaf (q : Rel) {parts : List GroundRows}
    (h : (readRows q).map (fun part => [part]) = some parts) (M : Interp) (ρ : Name → PRel) :
    parts ≠ [] ∧ denoteAt M ρ q = chain (parts.map rowPairs) := by
  obtain ⟨part, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨List.cons_ne_nil part [], (readRows_denote hr M ρ).trans (comp_identity _).symm⟩

theorem readChain_exact {q : Rel} {parts : List GroundRows} (h : readChain q = some parts)
    (M : Interp) (ρ : Name → PRel) :
    parts ≠ [] ∧ denoteAt M ρ q = chain (parts.map rowPairs) := by
  induction q generalizing parts with
  | zero => exact readChain_leaf .zero h M ρ
  | span s => exact readChain_leaf (.span s) h M ρ
  | or a b ihA ihB => exact readChain_leaf (.or a b) h M ρ
  | and a b ihA ihB => exact readChain_leaf (.and a b) h M ρ
  | conv a ih => exact readChain_leaf (.conv a) h M ρ
  | call name => exact readChain_leaf (.call name) h M ρ
  | seq a b ihA ihB =>
    cases ha : readChain a with
    | none => simp [readChain, ha] at h
    | some left =>
      cases hb : readChain b with
      | none => simp [readChain, ha, hb] at h
      | some right =>
        simp [readChain, ha, hb] at h
        subst parts
        obtain ⟨hla, hda⟩ := ihA ha
        obtain ⟨hlb, hdb⟩ := ihB hb
        refine ⟨fun hm => hla (List.append_eq_nil_iff.1 hm).1, ?_⟩
        rw [denoteAt, hda, hdb, List.map_append, chain_append]

def carrier (parts : List GroundRows) : List GTerm :=
  (parts.flatMap fun rows => rows.flatMap fun (a, b) => [a, b]).dedup

def encoding (parts : List GroundRows) : Vertex (carrier parts).length ↪ GTerm where
  toFun index := (carrier parts).get index
  inj' := by
    intro x y h
    apply Fin.ext
    exact (List.Nodup.getElem_inj (List.nodup_dedup _)).1 h

private def decodeIndex (terms : Vertex n ↪ GTerm) (index : Index n) : PRel :=
  decode terms fun x z => index.has x z = true

private theorem compiled_exact (terms : Vertex n ↪ GTerm) (rows : GroundRows)
    (index : Index n) (h : (compileGround terms rows).value = some index) :
    decodeIndex terms index = rowPairs rows := by
  rw [decodeIndex, compileGround_source ⟨[], []⟩ terms rows index h, Closure.pairs_groundRelation]
  ext p
  simp [rowPairs]

private def compileFactors (terms : Vertex n ↪ GTerm) : List GroundRows → Result (Option (List (Index n)))
  | [] => ⟨some [], {}⟩
  | head :: tail =>
    let first := compileGround terms head
    match first.value with
    | none => ⟨none, first.work⟩
    | some idx =>
      let rest := compileFactors terms tail
      ⟨rest.value.map (idx :: ·), first.work + rest.work⟩

private theorem compileFactors_exact (terms : Vertex n ↪ GTerm) (parts : List GroundRows)
    (indices : List (Index n)) (h : (compileFactors terms parts).value = some indices) :
    indices.map (decodeIndex terms) = parts.map rowPairs ∧ indices.length = parts.length := by
  induction parts generalizing indices with
  | nil =>
    obtain rfl : ([] : List (Index n)) = indices := Option.some.inj h
    exact ⟨rfl, rfl⟩
  | cons rows parts ih =>
    rw [compileFactors] at h
    cases hm : (compileGround terms rows).value with
    | none => simp [hm] at h
    | some idx =>
      simp only [hm] at h
      obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨he, hl⟩ := ih rest hr
      simp only [List.map_cons, compiled_exact terms rows idx hm, he, List.length_cons, hl, and_self]

private def stepIndex (index : Index n) : Step n := ⟨index, fun _ => true⟩

private theorem decode_stepPath (terms : Vertex n ↪ GTerm) (indices : List (Index n))
    (nonempty : indices ≠ []) :
    decodedPath terms (fun _ => true) (indices.map stepIndex) = chain (indices.map (decodeIndex terms)) := by
  induction indices with
  | nil => contradiction
  | cons index rest ih =>
    cases rest with
    | nil =>
      change (decode terms (fun x y => true = true ∧ index.has x y = true)).comp
        (decode terms (fun x z => x = z ∧ true = true)) = (decodeIndex terms index).comp identity
      rw [comp_identity, decode_comp]
      ext p
      constructor
      · rintro ⟨x, z, he, y, ⟨_, hxy⟩, hyz, _⟩
        exact ⟨x, z, he, hyz ▸ hxy⟩
      · rintro ⟨x, z, he, hx⟩
        exact ⟨x, z, he, z, ⟨rfl, hx⟩, rfl, rfl⟩
    | cons next tail =>
      change (decode terms (fun x y => true = true ∧ index.has x y = true)).comp
        (decodedPath terms (fun _ => true) ((next :: tail).map stepIndex)) =
        (decodeIndex terms index).comp (chain ((next :: tail).map (decodeIndex terms)))
      rw [ih (List.cons_ne_nil next tail)]
      have he : decode terms (fun x y => true = true ∧ index.has x y = true) = decodeIndex terms index := by
        ext p
        simp [decode, decodeIndex]
      rw [he]

private def computePath (terms : Vertex n ↪ GTerm) (indices : List (Index n)) (cut : Nat) :
    Result GroundRows :=
  let steps := indices.map stepIndex
  let early := steps.take cut
  let late := steps.drop cut
  let cache := (PathCache.empty (fun _ => true) early, PathCache.empty (fun _ => true) late)
  let result := projectSplit (fun _ => true) early late cache (List.finRange n)
  ⟨encodeEdges terms result.value.1, result.work⟩

private theorem computePath_exact (terms : Vertex n ↪ GTerm) (indices : List (Index n)) (cut : Nat)
    (h : indices ≠ []) :
    rowPairs (computePath terms indices cut).value = chain (indices.map (decodeIndex terms)) := by
  have groundRows (pairs : List (Edge n)) :
      rowPairs (encodeEdges terms pairs) = decode terms (fun x z => (x, z) ∈ pairs) := by
    ext p
    simp only [rowPairs, decode, encodeEdges, Set.mem_ofPred_eq, List.mem_map]
    exact ⟨fun ⟨⟨x, z⟩, h, he⟩ => ⟨x, z, he.symm, h⟩, fun ⟨x, z, he, h⟩ => ⟨(x, z), h, he.symm⟩⟩
  unfold computePath
  dsimp only
  rw [groundRows, projectSplit_source, List.take_append_drop, decode_stepPath terms indices h]

private def computeTriangle (terms : Vertex n ↪ GTerm) (ab bc ac : Index n) : Result GroundRows :=
  let output := triangle (TriangleDemand.all n) ab bc ac
  let projected := output.value.map (fun (x, _, z) => (terms x, terms z))
  ⟨projected, output.work + { outputCells := output.value.length }⟩

private theorem computeTriangle_exact (terms : Vertex n ↪ GTerm) (ab bc ac : Index n) :
    rowPairs (computeTriangle terms ab bc ac).value =
      (decodeIndex terms ab).comp (decodeIndex terms bc) ∩ decodeIndex terms ac := by
  have he : rowPairs (computeTriangle terms ab bc ac).value =
      trianglePairs (TriangleDemand.all n) ab bc ac terms := by
    rw [trianglePairs_exact]
    ext p
    simp only [rowPairs, computeTriangle, List.mem_map, decode, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, y, z⟩, h, he⟩
      exact ⟨x, z, he.symm, y, (triangle_correct _ _ _ _ _).1 h⟩
    · rintro ⟨x, z, he, y, h⟩
      exact ⟨(x, y, z), (triangle_correct _ _ _ _ _).2 h, he.symm⟩
  rw [he]
  simp only [trianglePairs, TriangleDemand.all, eq_self, true_and, decodeIndex]

inductive Shape where
  | triangle (ab bc ac : GroundRows)
  | path (parts : List GroundRows)

def Shape.pairs : Shape → PRel
  | .triangle ab bc ac => (rowPairs ab).comp (rowPairs bc) ∩ rowPairs ac
  | .path parts => chain (parts.map rowPairs)

private def readTriangle (ab bc ac : Rel) : Option Shape := do
  let a ← readRows ab
  let b ← readRows bc
  let c ← readRows ac
  pure (.triangle a b c)

def recognize (query : Rel) : Option Shape :=
  match query with
  | .and (.seq ab bc) ac => readTriangle ab bc ac
  | .seq _ _ => (readChain query).map Shape.path
  | _ => none

private theorem readTriangle_sound (P : Program) (ab bc ac : Rel) (plan : Shape)
    (h : readTriangle ab bc ac = some plan) :
    P.pairs (.and (.seq ab bc) ac) = plan.pairs := by
  cases ha : readRows ab with
  | none => simp [readTriangle, ha] at h
  | some left =>
    cases hb : readRows bc with
    | none => simp [readTriangle, ha, hb] at h
    | some middle =>
      cases hc : readRows ac with
      | none => simp [readTriangle, ha, hb, hc] at h
      | some right =>
        simp [readTriangle, ha, hb, hc] at h
        subst plan
        change (P.pairs ab).comp (P.pairs bc) ∩ P.pairs ac =
          (rowPairs left).comp (rowPairs middle) ∩ rowPairs right
        rw [readRows_pairs ha P, readRows_pairs hb P, readRows_pairs hc P]

theorem recognize_sound (P : Program) (query : Rel) (plan : Shape)
    (h : recognize query = some plan) :
    P.pairs query = plan.pairs ∧ (∀ parts, plan = .path parts → parts ≠ []) := by
  cases query with
  | and left right =>
    cases left <;> try contradiction
    rename_i first second
    refine ⟨readTriangle_sound P first second right plan h, ?_⟩
    rintro parts rfl
    unfold recognize readTriangle at h
    cases ha : readRows first with
    | none => simp [ha] at h
    | some a =>
      cases hb : readRows second with
      | none => simp [ha, hb] at h
      | some b =>
        cases hc : readRows right <;> simp [ha, hb, hc] at h
  | seq left right =>
    change (readChain (.seq left right)).map Shape.path = some plan at h
    obtain ⟨rows, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hne, hsem⟩ := readChain_exact hr P.sorts.interp (P.meaningAt P.sorts.interp)
    exact ⟨hsem, fun parts he => Shape.path.inj he ▸ hne⟩
  | zero | span _ | or _ _ | conv _ | call _ => contradiction

inductive Decision where
  | unsupported
  | capacityLimit
  | complete (rows : GroundRows) (work : Work)

private def runTriangle (ab bc ac : GroundRows) (capacity : Nat) : Decision :=
  let parts := [ab, bc, ac]
  if (carrier parts).length * (carrier parts).length ≤ capacity then
    let terms := encoding parts
    let compiled := compileFactors terms parts
    match compiled.value with
    | some [a, b, c] =>
      let result := computeTriangle terms a b c
      .complete result.value (compiled.work + result.work)
    | _ => .unsupported
  else .capacityLimit

private theorem runTriangle_exact {ab bc ac rows : GroundRows} {capacity : Nat} {work : Work}
    (h : runTriangle ab bc ac capacity = .complete rows work) :
    rowPairs rows = (Shape.triangle ab bc ac).pairs := by
  unfold runTriangle at h
  dsimp only at h
  split at h
  · let terms := encoding [ab, bc, ac]
    cases he : (compileFactors terms [ab, bc, ac]).value with
    | none => simp [terms, he] at h
    | some indices =>
      obtain ⟨hsem, hlen⟩ := compileFactors_exact terms [ab, bc, ac] indices he
      obtain ⟨a, b, c, rfl⟩ : ∃ a b c, indices = [a, b, c] := by
        cases indices with
        | nil => simp at hlen
        | cons a rest =>
          cases rest with
          | nil => simp at hlen
          | cons b rest =>
            cases rest with
            | nil => simp at hlen
            | cons c rest =>
              cases rest with
              | nil => exact ⟨a, b, c, rfl⟩
              | cons d rest => simp at hlen
      have hcompiled : (compileFactors (encoding [ab, bc, ac]) [ab, bc, ac]).value =
          some [a, b, c] := he
      rw [hcompiled] at h
      have hout := (Decision.complete.inj h).1
      rw [← hout, computeTriangle_exact]
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsem
      rw [hsem.1, hsem.2.1, hsem.2.2]
      rfl
  · contradiction

private def runPath (parts : List GroundRows) (capacity cut : Nat) : Decision :=
  if (carrier parts).length * (carrier parts).length ≤ capacity then
    let terms := encoding parts
    let compiled := compileFactors terms parts
    match compiled.value with
    | none => .unsupported
    | some indices =>
      let result := computePath terms indices cut
      .complete result.value (compiled.work + result.work)
  else .capacityLimit

private theorem runPath_exact {parts : List GroundRows} {capacity cut : Nat} {rows : GroundRows} {work : Work}
    (hne : parts ≠ []) (h : runPath parts capacity cut = .complete rows work) :
    rowPairs rows = (Shape.path parts).pairs := by
  unfold runPath at h
  split at h
  · let terms := encoding parts
    dsimp only at h
    cases he : (compileFactors terms parts).value with
    | none => simp [terms, he] at h
    | some indices =>
      have h' : Decision.complete (computePath terms indices cut).value
          ((compileFactors terms parts).work + (computePath terms indices cut).work) =
          .complete rows work := by simpa [terms, he] using h
      obtain ⟨hsem, hlen⟩ := compileFactors_exact terms parts indices he
      have hidx : indices ≠ [] := fun heq => hne (List.length_eq_zero_iff.1 (by simpa [heq] using hlen.symm))
      rw [← (Decision.complete.inj h').1, computePath_exact terms indices cut hidx, hsem]
      rfl
  · contradiction

/-- Run a source query using the selected indexed finite plan. The cut is
used only for a path. The capacity bounds the dense pair slots of each
factor; the number of factors and cached suffix rows are separately charged. -/
def tryJoin (query : Rel) (capacity cut : Nat) : Decision :=
  match recognize query with
  | none => .unsupported
  | some (.triangle ab bc ac) => runTriangle ab bc ac capacity
  | some (.path parts) => runPath parts capacity cut

theorem tryJoin_exact (P : Program) (query : Rel) (capacity cut : Nat) (rows : GroundRows) (work : Work)
    (h : tryJoin query capacity cut = .complete rows work) :
    rowPairs rows = P.pairs query := by
  unfold tryJoin at h
  cases he : recognize query with
  | none => simp [he] at h
  | some plan =>
    obtain ⟨hsem, hpath⟩ := recognize_sound P query plan he
    rw [hsem]
    cases plan with
    | triangle a b c =>
      simp only [he] at h
      exact runTriangle_exact h
    | path parts =>
      simp only [he] at h
      exact runPath_exact (hpath parts rfl) h

def report (rows : GroundRows) : List Span :=
  rows.map fun (x, y) => ⟨Closure.groundPattern x, Closure.groundPattern y, []⟩

theorem report_exact (M : Interp) (rows : GroundRows) : Answer.pairs M (report rows) = rowPairs rows := by
  ext p
  simp only [Answer.pairs, report, rowPairs, Set.mem_iUnion, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨span, ⟨q, hq, rfl⟩, σ, hl, hr, _⟩
    have hp : p = q := Prod.ext (hl.trans (Closure.groundPattern_bind _ _)) (hr.trans (Closure.groundPattern_bind _ _))
    rwa [hp]
  · intro hp
    exact ⟨⟨Closure.groundPattern p.1, Closure.groundPattern p.2, []⟩, ⟨p, hp, rfl⟩, fun _ => .sym "",
      (Closure.groundPattern_bind _ _).symm, (Closure.groundPattern_bind _ _).symm, by simp⟩

theorem tryJoin_report (P : Program) (query : Rel) (capacity cut : Nat) (rows : GroundRows) (work : Work)
    (h : tryJoin query capacity cut = .complete rows work) :
    Answer.pairs P.sorts.interp (report rows) = P.pairs query := by
  rw [report_exact, tryJoin_exact P query capacity cut rows work h]

section Examples

private def a : GTerm := .sym "a"
private def b : GTerm := .sym "b"
private def c : GTerm := .sym "c"
private def d : GTerm := .sym "d"

private def testTriangle : Rel :=
  .and (.seq (Closure.groundRelation [(a, b), (a, d)])
    (Closure.groundRelation [(b, c), (d, d)])) (Closure.groundRelation [(a, c)])

private def testPath : Rel :=
  .seq (Closure.groundRelation [(a, b), (a, d)])
    (.seq (Closure.groundRelation [(b, c), (d, c)]) (Closure.groundRelation [(c, d)]))

private def rowsFrom : Decision → Option GroundRows
  | .complete rows _ => some rows
  | _ => none

example : rowsFrom (tryJoin testTriangle 16 1) = some [(a, c)] := by decide
example : rowsFrom (tryJoin testPath 16 1) = some [(a, d)] := by decide
example : rowsFrom (tryJoin testPath 16 2) = some [(a, d)] := by decide
example : (match tryJoin testTriangle 15 1 with
    | .capacityLimit => true | _ => false) = true := by decide
example : (match tryJoin (.seq (.span ⟨.var 0, .var 0, []⟩) .zero) 4 1 with
    | .unsupported => true | _ => false) = true := by decide

end Examples

end RwLog.Optimized.FiniteJoinPlan
