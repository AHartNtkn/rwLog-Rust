import RwlogNativeGraph.Funs
import RwLogVerified.NativeValidationEntry
import RwLog.Trusted.Syntax

/-! The live plan compiler interns ordered sort rows in its shared symbol arena. -/

open Aeneas Aeneas.Std Result ControlFlow alloc.vec rwlog_native_graph RwLog

namespace RwLogVerified.GraphSortLowering

open NativeValidationEntry (nameBytes)

abbrev InternedSort := rwlog_native_graph.rwlog_sorts.sort_input.SortDef
abbrev RawCase := Name × Vec (Option Name)
abbrev PlanCase := Usize × Vec (Option Usize)
abbrev RawKey := Name × Usize
abbrev PlanKey := Usize × Usize
abbrev RawDefault := Vec RawKey × Option Name
abbrev PlanDefault := Vec PlanKey × Option Usize
abbrev RawDeclaration := Name × source.SourceSortDef
abbrev PlanDeclaration := Usize × InternedSort

def symbol (nm : Option Nat → Sym) (id : Usize) : Sym := nm (some id.val)

def rawCase (row : RawCase) : Sym × List (Option Name) := (row.1, row.2.val)

def internedCase (nm : Option Nat → Sym) (row : PlanCase) : Sym × List (Option Name) :=
  (symbol nm row.1, row.2.val.map (Option.map (symbol nm)))

def rawKey (row : RawKey) : Sym × Nat := (row.1, row.2.val)

def internedKey (nm : Option Nat → Sym) (row : PlanKey) : Sym × Nat :=
  (symbol nm row.1, row.2.val)

def rawDefault (row : RawDefault) : List (Sym × Nat) × Option Name :=
  (row.1.val.map rawKey, row.2)

def internedDefault (nm : Option Nat → Sym) (row : PlanDefault) : List (Sym × Nat) × Option Name :=
  (row.1.val.map (internedKey nm), row.2.map (symbol nm))

def rawBody (body : source.SourceSortDef) : SortDef :=
  ⟨body.cases.val.map rawCase, body.rest.map rawDefault⟩

def internedBody (nm : Option Nat → Sym) (body : InternedSort) : SortDef :=
  ⟨body.cases.val.map (internedCase nm), body.rest.map (internedDefault nm)⟩

def rawDeclaration (row : RawDeclaration) : Name × SortDef := (row.1, rawBody row.2)

def internedDeclaration (nm : Option Nat → Sym) (row : PlanDeclaration) : Name × SortDef :=
  (symbol nm row.1, internedBody nm row.2)

/-- Every interpretation of the later state also interprets the earlier state. -/
def Preserves {S : Type} (realizes : S → (Option Nat → Sym) → Prop) (before after : S) : Prop :=
  ∀ nm, realizes after nm → realizes before nm

protected theorem Preserves.refl {S : Type} (realizes : S → (Option Nat → Sym) → Prop) (state : S) :
    Preserves realizes state state := fun _ known => known

protected theorem Preserves.trans {S : Type} {realizes : S → (Option Nat → Sym) → Prop} {a b c : S}
    (first : Preserves realizes a b) (second : Preserves realizes b c) : Preserves realizes a c :=
  fun nm known => first nm (second nm known)

/-- The shared symbol interner may issue a new ID. Every interpretation of its
returned arena correctly decodes the new ID and every previous ID. -/
structure CorrectSymbolSink {S : Type} (sink : sort_lowering.SymbolSink S)
    (valid : S → Prop) (realizes : S → (Option Nat → Sym) → Prop) (footprint : S → Nat) : Prop where
  intern : ∀ state label, valid state → (nameBytes label).length ≤ Usize.max →
    footprint state < Usize.max → sink.intern state label ⦃ out =>
    valid out.2 ∧ footprint out.2 ≤ footprint state + 1 ∧ Preserves realizes state out.2 ∧
      ∀ nm, realizes out.2 nm → symbol nm out.1 = label ⦄

/-- Realize the graph's map by decoding every issued ID. Fresh extensions can
constrain a final interpretation without prescribing the order of all future inserts. -/
def RealizesReadback {S : Type} (readback : S → Nat → Option Name)
    (state : S) (nm : Option Nat → Sym) : Prop :=
  ∀ id spelling, readback state id = some spelling → nm (some id) = spelling

/-- An append-only arena interner supplies `CorrectSymbolSink` from exact
readback of the returned handle and preservation of every old spelling. -/
theorem CorrectSymbolSink.of_readback {S : Type} (sink : sort_lowering.SymbolSink S)
    (valid : S → Prop) (readback : S → Nat → Option Name) (footprint : S → Nat)
    (interns : ∀ state label, valid state → (nameBytes label).length ≤ Usize.max →
    footprint state < Usize.max → sink.intern state label ⦃ out =>
      valid out.2 ∧ footprint out.2 ≤ footprint state + 1 ∧ readback out.2 out.1.val = some label ∧
        ∀ id spelling, readback state id = some spelling → readback out.2 id = some spelling ⦄) :
    CorrectSymbolSink sink valid (RealizesReadback readback) footprint := by
  constructor
  intro state label live bytesRoom room
  refine WP.spec_mono (interns state label live bytesRoom room) ?_
  rintro ⟨id, next⟩ ⟨ready, growth, current, prior⟩
  exact ⟨ready, growth, fun nm observed i spelling old => observed i spelling (prior i spelling old),
    fun nm observed => observed id.val label current⟩

/-- Sum the work charged for each visit to an input list. -/
def listWork {A : Type} (cost : A → Nat) (items : List A) : Nat := (items.map cost).sum

private def nameWork (label : Name) : Nat := 1 + (nameBytes label).length

private def optionalWork (label : Option Name) : Nat := label.elim 0 nameWork

private def caseWork (row : RawCase) : Nat := nameWork row.1 + listWork optionalWork row.2.val

private def keyWork (row : RawKey) : Nat := nameWork row.1

private def defaultWork (rest : Option RawDefault) : Nat :=
  rest.elim 0 (fun row => listWork keyWork row.1.val + optionalWork row.2)

private def bodyWork (body : source.SourceSortDef) : Nat :=
  listWork caseWork body.cases.val + defaultWork body.rest

private def declarationWork (row : RawDeclaration) : Nat := nameWork row.1 + bodyWork row.2

/-- Budget for symbol insertions and their borrowed UTF-8 views during sort lowering. -/
def sourceWork (source : List RawDeclaration) : Nat := listWork declarationWork source

private theorem drop_work {A : Type} (cost : A → Nat) {xs : List A} {i : Nat} (inside : i < xs.length) :
    listWork cost (xs.drop i) = listWork cost (xs.drop (i + 1)) + cost xs[i] := by
  rw [List.drop_eq_getElem_cons inside]
  simp only [listWork, List.map_cons, List.sum_cons, Nat.add_comm]

private theorem vec_deref {T : Type} (v : Vec T) : v.deref.val = v.val := by
  simp [Vec.deref]

private theorem extends_prefix {A B C : Type} (a : A → C) (b : B → C) {xs : List A} {ys : List B}
    {i : Nat} (inside : i < xs.length) (prefixEq : ys.map b = (xs.take i).map a)
    (value : B) (same : b value = a xs[i]) :
    (ys ++ [value]).map b = (xs.take (i + 1)).map a := by
  rw [List.take_succ_eq_append_getElem inside, List.map_append, List.map_append, prefixEq]
  simp only [List.map_singleton, same]

private theorem optional_spec {S : Type} {sink : sort_lowering.SymbolSink S}
    {valid : S → Prop} {realizes : S → (Option Nat → Sym) → Prop}
    {footprint : S → Nat} (correct : CorrectSymbolSink sink valid realizes footprint)
    (state : S) (live : valid state) (label : Option Name)
    (room : footprint state + optionalWork label ≤ Usize.max) :
    sort_lowering.optional sink state label ⦃ out =>
      valid out.2 ∧ footprint out.2 ≤ footprint state + optionalWork label ∧
        Preserves realizes state out.2 ∧
        ∀ nm, realizes out.2 nm → out.1.map (symbol nm) = label ⦄ := by
  unfold sort_lowering.optional
  cases label with
  | none => exact (WP.spec_ok _).mpr ⟨live, by simp [optionalWork], Preserves.refl realizes state, fun _ _ => rfl⟩
  | some label =>
    have charge : optionalWork (some label) = 1 + (nameBytes label).length := rfl
    have space : footprint state < Usize.max := by omega
    have bytesRoom : (nameBytes label).length ≤ Usize.max := by omega
    step with correct.intern state label live bytesRoom space as ⟨id, st, ready, grew, preserved, related⟩
    exact ⟨ready, by omega, preserved, fun nm known => congrArg some (related nm known)⟩

private theorem children_spec {S : Type} {sink : sort_lowering.SymbolSink S}
    {valid : S → Prop} {realizes : S → (Option Nat → Sym) → Prop}
    {footprint : S → Nat} (correct : CorrectSymbolSink sink valid realizes footprint)
    (state : S) (live : valid state) (source : Slice (Option Name))
    (room : footprint state + listWork optionalWork source.val ≤ Usize.max) :
    sort_lowering.children sink state source ⦃ out =>
      valid out.2 ∧ footprint out.2 ≤ footprint state + listWork optionalWork source.val ∧
        Preserves realizes state out.2 ∧
        ∀ nm, realizes out.2 nm → out.1.val.map (Option.map (symbol nm)) = source.val ⦄ := by
  unfold sort_lowering.children sort_lowering.children_loop
  apply loop.spec_decr_nat (fun p : S × Vec (Option Usize) × Usize => source.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ source.val.length ∧ p.2.1.val.length = p.2.2.val ∧ valid p.1 ∧
      footprint p.1 + listWork optionalWork (source.val.drop p.2.2.val) ≤ footprint state + listWork optionalWork source.val ∧
      Preserves realizes state p.1 ∧ ∀ nm, realizes p.1 nm → p.2.1.val.map (Option.map (symbol nm)) = (source.val.take p.2.2.val).map id)
  · rintro ⟨current, ids, cursor⟩ ⟨range, count, ready, remaining, preserved, copied⟩
    dsimp only at range count ready remaining preserved copied
    unfold sort_lowering.children_loop.body
    dsimp only
    split
    · have inside : cursor.val < source.val.length := by scalar_tac
      have sliceRoom : source.val.length ≤ Usize.max := by scalar_tac
      step with Slice.index_usize_spec source cursor inside as ⟨label, read⟩
      have suffix := drop_work optionalWork inside
      rw [← read] at suffix
      have available : footprint current + optionalWork label ≤ Usize.max := by omega
      step with optional_spec correct current ready label available as ⟨id, next, readyNext, grew, greater, copiedName⟩
      step with Vec.push_spec ids id (by omega) as ⟨out, write⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨advance, advanced⟩
      have increment : advance.val = cursor.val + 1 := advanced
      refine ⟨by omega, by rw [increment, write]; simp [count], readyNext, ?_, preserved.trans greater, ?_, by omega⟩
      · rw [increment]
        omega
      · intro nm observed
        rw [increment, write]
        exact extends_prefix _ _ inside (copied nm (greater nm observed)) id ((copiedName nm observed).trans read)
    · have full : cursor.val = source.val.length := by scalar_tac
      refine (WP.spec_ok _).mpr ⟨ready, by dsimp only; omega, preserved, ?_⟩
      intro nm observed
      simpa [full] using copied nm observed
  · simp [live, Preserves.refl]

private theorem cases_spec {S : Type} {sink : sort_lowering.SymbolSink S}
    {valid : S → Prop} {realizes : S → (Option Nat → Sym) → Prop}
    {footprint : S → Nat} (correct : CorrectSymbolSink sink valid realizes footprint)
    (state : S) (live : valid state) (source : Slice RawCase)
    (room : footprint state + listWork caseWork source.val ≤ Usize.max) :
    sort_lowering.cases sink state source ⦃ out =>
      valid out.2 ∧ footprint out.2 ≤ footprint state + listWork caseWork source.val ∧
        Preserves realizes state out.2 ∧
        ∀ nm, realizes out.2 nm → out.1.val.map (internedCase nm) = source.val.map rawCase ⦄ := by
  unfold sort_lowering.cases sort_lowering.cases_loop
  apply loop.spec_decr_nat (fun p : S × Vec PlanCase × Usize => source.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ source.val.length ∧ p.2.1.val.length = p.2.2.val ∧ valid p.1 ∧
      footprint p.1 + listWork caseWork (source.val.drop p.2.2.val) ≤ footprint state + listWork caseWork source.val ∧
      Preserves realizes state p.1 ∧ ∀ nm, realizes p.1 nm → p.2.1.val.map (internedCase nm) = (source.val.take p.2.2.val).map rawCase)
  · rintro ⟨current, rows, cursor⟩ ⟨range, count, ready, remaining, preserved, copied⟩
    dsimp only at range count ready remaining preserved copied
    unfold sort_lowering.cases_loop.body
    dsimp only
    split
    · have inside : cursor.val < source.val.length := by scalar_tac
      have sliceRoom : source.val.length ≤ Usize.max := by scalar_tac
      step with Slice.index_usize_spec source cursor inside as ⟨label, arguments, read⟩
      have suffix := drop_work caseWork inside
      rw [← read] at suffix
      have charge : caseWork (label, arguments) = 1 + (nameBytes label).length + listWork optionalWork arguments.val := rfl
      have available : footprint current < Usize.max := by omega
      have bytesRoom : (nameBytes label).length ≤ Usize.max := by omega
      step with correct.intern current label ready bytesRoom available as ⟨newHead, afterHead, readyHead, headGrowth, greaterHead, copiedHead⟩
      have roomArgs : footprint afterHead + listWork optionalWork arguments.deref.val ≤ Usize.max := by
        rw [vec_deref]
        omega
      step with children_spec correct afterHead readyHead arguments.deref roomArgs
        as ⟨ids, next, readyNext, argGrowth, greaterChildren, copiedChildren⟩
      rw [vec_deref] at argGrowth
      have grew : footprint next ≤ footprint current + caseWork (label, arguments) := by omega
      step with Vec.push_spec rows (newHead, ids) (by omega) as ⟨out, write⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨advance, advanced⟩
      have increment : advance.val = cursor.val + 1 := advanced
      have greater := greaterHead.trans greaterChildren
      refine ⟨by omega, by rw [increment, write]; simp [count], readyNext, ?_, preserved.trans greater, ?_, by omega⟩
      · rw [increment]
        omega
      · intro nm observed
        rw [increment, write]
        apply extends_prefix _ _ inside (copied nm (greater nm observed))
        rw [← read]
        simpa [internedCase, rawCase, copiedHead nm (greaterChildren nm observed), vec_deref] using
          copiedChildren nm observed
    · have full : cursor.val = source.val.length := by scalar_tac
      refine (WP.spec_ok _).mpr ⟨ready, by dsimp only; omega, preserved, ?_⟩
      intro nm observed
      simpa [full] using copied nm observed
  · simp [live, Preserves.refl]

private theorem exclusions_spec {S : Type} {sink : sort_lowering.SymbolSink S}
    {valid : S → Prop} {realizes : S → (Option Nat → Sym) → Prop}
    {footprint : S → Nat} (correct : CorrectSymbolSink sink valid realizes footprint)
    (state : S) (live : valid state) (source : Slice RawKey)
    (room : footprint state + listWork keyWork source.val ≤ Usize.max) :
    sort_lowering.exclusions sink state source ⦃ out =>
      valid out.2 ∧ footprint out.2 ≤ footprint state + listWork keyWork source.val ∧
        Preserves realizes state out.2 ∧
        ∀ nm, realizes out.2 nm → out.1.val.map (internedKey nm) = source.val.map rawKey ⦄ := by
  unfold sort_lowering.exclusions sort_lowering.exclusions_loop
  apply loop.spec_decr_nat (fun p : S × Vec PlanKey × Usize => source.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ source.val.length ∧ p.2.1.val.length = p.2.2.val ∧ valid p.1 ∧
      footprint p.1 + listWork keyWork (source.val.drop p.2.2.val) ≤ footprint state + listWork keyWork source.val ∧
      Preserves realizes state p.1 ∧ ∀ nm, realizes p.1 nm → p.2.1.val.map (internedKey nm) = (source.val.take p.2.2.val).map rawKey)
  · rintro ⟨current, rows, cursor⟩ ⟨range, count, ready, remaining, preserved, copied⟩
    dsimp only at range count ready remaining preserved copied
    unfold sort_lowering.exclusions_loop.body
    dsimp only
    split
    · have inside : cursor.val < source.val.length := by scalar_tac
      have sliceRoom : source.val.length ≤ Usize.max := by scalar_tac
      step with Slice.index_usize_spec source cursor inside as ⟨label, arity, read⟩
      have suffix := drop_work keyWork inside
      rw [← read] at suffix
      have charge : keyWork (label, arity) = 1 + (nameBytes label).length := rfl
      have available : footprint current < Usize.max := by omega
      have bytesRoom : (nameBytes label).length ≤ Usize.max := by omega
      step with correct.intern current label ready bytesRoom available as ⟨newHead, next, readyNext, grew, greater, copiedHead⟩
      step with Vec.push_spec rows (newHead, arity) (by omega) as ⟨out, write⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨advance, advanced⟩
      have increment : advance.val = cursor.val + 1 := advanced
      refine ⟨by omega, by rw [increment, write]; simp [count], readyNext, ?_, preserved.trans greater, ?_, by omega⟩
      · rw [increment]
        omega
      · intro nm observed
        rw [increment, write]
        apply extends_prefix _ _ inside (copied nm (greater nm observed))
        rw [← read]
        simp [internedKey, rawKey, copiedHead nm observed]
    · have full : cursor.val = source.val.length := by scalar_tac
      refine (WP.spec_ok _).mpr ⟨ready, by dsimp only; omega, preserved, ?_⟩
      intro nm observed
      simpa [full] using copied nm observed
  · simp [live, Preserves.refl]

private theorem default_spec {S : Type} {sink : sort_lowering.SymbolSink S}
    {valid : S → Prop} {realizes : S → (Option Nat → Sym) → Prop}
    {footprint : S → Nat} (correct : CorrectSymbolSink sink valid realizes footprint)
    (state : S) (live : valid state) (rest : Option RawDefault)
    (room : footprint state + defaultWork rest ≤ Usize.max) :
    sort_lowering.default sink state rest ⦃ out =>
      valid out.2 ∧ footprint out.2 ≤ footprint state + defaultWork rest ∧ Preserves realizes state out.2 ∧
        ∀ nm, realizes out.2 nm → out.1.map (internedDefault nm) = rest.map rawDefault ⦄ := by
  unfold sort_lowering.default
  cases rest with
  | none => exact (WP.spec_ok _).mpr ⟨live, by simp [defaultWork], Preserves.refl realizes state, fun _ _ => rfl⟩
  | some rest =>
    obtain ⟨keys, child⟩ := rest
    have charge : defaultWork (some (keys, child)) = listWork keyWork keys.val + optionalWork child := rfl
    have fitsKeys : footprint state + listWork keyWork keys.deref.val ≤ Usize.max := by
      rw [vec_deref]
      omega
    step with exclusions_spec correct state live keys.deref fitsKeys
      as ⟨ids, afterKeys, readyKeys, keyGrowth, extendsKeys, copiedKeys⟩
    rw [vec_deref] at keyGrowth
    have fitsChild : footprint afterKeys + optionalWork child ≤ Usize.max := by omega
    step with optional_spec correct afterKeys readyKeys child fitsChild
      as ⟨id, next, readyNext, childGrowth, extendsChild, copiedChild⟩
    refine ⟨readyNext, by omega, extendsKeys.trans extendsChild, ?_⟩
    intro nm observed
    have correctKeys := vec_deref keys ▸ copiedKeys nm (extendsChild nm observed)
    simp [internedDefault, rawDefault, correctKeys, copiedChild nm observed]

private theorem declaration_spec {S : Type} {sink : sort_lowering.SymbolSink S}
    {valid : S → Prop} {realizes : S → (Option Nat → Sym) → Prop}
    {footprint : S → Nat} (correct : CorrectSymbolSink sink valid realizes footprint)
    (state : S) (live : valid state) (body : source.SourceSortDef)
    (room : footprint state + bodyWork body ≤ Usize.max) :
    sort_lowering.declaration sink state body ⦃ out =>
      valid out.2 ∧ footprint out.2 ≤ footprint state + bodyWork body ∧ Preserves realizes state out.2 ∧
        ∀ nm, realizes out.2 nm → internedBody nm out.1 = rawBody body ⦄ := by
  unfold sort_lowering.declaration
  have charge : bodyWork body = listWork caseWork body.cases.val + defaultWork body.rest := rfl
  have fitsCases : footprint state + listWork caseWork body.cases.deref.val ≤ Usize.max := by
    rw [vec_deref]
    omega
  step with cases_spec correct state live body.cases.deref fitsCases
    as ⟨rows, afterRows, readyRows, casesGrowth, extendsRows, copiedRows⟩
  rw [vec_deref] at casesGrowth
  have fitsRest : footprint afterRows + defaultWork body.rest ≤ Usize.max := by omega
  step with default_spec correct afterRows readyRows body.rest fitsRest
    as ⟨rest, next, readyNext, restGrowth, extendsRest, copiedRest⟩
  refine ⟨readyNext, by omega, extendsRows.trans extendsRest, ?_⟩
  intro nm observed
  simp [internedBody, rawBody, copiedRows nm (extendsRest nm observed), copiedRest nm observed, vec_deref]

/-- The actual plan compiler retains source declaration, case and exclusion order,
including duplicates and references to names without a declaration. -/
theorem lower_sorts_spec {S : Type} {sink : sort_lowering.SymbolSink S}
    {valid : S → Prop} {realizes : S → (Option Nat → Sym) → Prop}
    {footprint : S → Nat} (correct : CorrectSymbolSink sink valid realizes footprint)
    (state : S) (live : valid state) (source : Slice RawDeclaration)
    (room : footprint state + sourceWork source.val ≤ Usize.max) :
    sort_lowering.lower_sorts sink state source ⦃ out =>
      valid out.2 ∧ footprint out.2 ≤ footprint state + sourceWork source.val ∧
        Preserves realizes state out.2 ∧
        ∀ nm, realizes out.2 nm → out.1.val.map (internedDeclaration nm) = source.val.map rawDeclaration ⦄ := by
  unfold sort_lowering.lower_sorts sort_lowering.lower_sorts_loop
  apply loop.spec_decr_nat (fun p : S × Vec PlanDeclaration × Usize => source.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ source.val.length ∧ p.2.1.val.length = p.2.2.val ∧ valid p.1 ∧
      footprint p.1 + sourceWork (source.val.drop p.2.2.val) ≤ footprint state + sourceWork source.val ∧
      Preserves realizes state p.1 ∧ ∀ nm, realizes p.1 nm → p.2.1.val.map (internedDeclaration nm) = (source.val.take p.2.2.val).map rawDeclaration)
  · rintro ⟨current, rows, cursor⟩ ⟨range, count, ready, remaining, preserved, copied⟩
    dsimp only at range count ready remaining preserved copied
    unfold sort_lowering.lower_sorts_loop.body
    dsimp only
    split
    · have inside : cursor.val < source.val.length := by scalar_tac
      have sliceRoom : source.val.length ≤ Usize.max := by scalar_tac
      step with Slice.index_usize_spec source cursor inside as ⟨label, body, read⟩
      have suffix := drop_work declarationWork inside
      change sourceWork _ = sourceWork _ + declarationWork _ at suffix
      rw [← read] at suffix
      have charge : declarationWork (label, body) = 1 + (nameBytes label).length + bodyWork body := rfl
      have available : footprint current < Usize.max := by omega
      have bytesRoom : (nameBytes label).length ≤ Usize.max := by omega
      step with correct.intern current label ready bytesRoom available as ⟨newName, afterName, readyName, nameGrowth, greaterName, copiedName⟩
      have roomBody : footprint afterName + bodyWork body ≤ Usize.max := by omega
      step with declaration_spec correct afterName readyName body roomBody
        as ⟨definition, next, readyNext, bodyGrowth, greaterBody, copiedBody⟩
      have grew : footprint next ≤ footprint current + declarationWork (label, body) := by omega
      step with Vec.push_spec rows (newName, definition) (by omega) as ⟨out, write⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨advance, advanced⟩
      have increment : advance.val = cursor.val + 1 := advanced
      have greater := greaterName.trans greaterBody
      refine ⟨by omega, by rw [increment, write]; simp [count], readyNext, ?_, preserved.trans greater, ?_, by omega⟩
      · rw [increment]
        omega
      · intro nm observed
        rw [increment, write]
        apply extends_prefix _ _ inside (copied nm (greater nm observed))
        rw [← read]
        simp [internedDeclaration, rawDeclaration, copiedName nm (greaterBody nm observed), copiedBody nm observed]
    · have full : cursor.val = source.val.length := by scalar_tac
      refine (WP.spec_ok _).mpr ⟨ready, by dsimp only; omega, preserved, ?_⟩
      intro nm observed
      simpa [full] using copied nm observed
  · simp [live, Preserves.refl]

end RwLogVerified.GraphSortLowering
