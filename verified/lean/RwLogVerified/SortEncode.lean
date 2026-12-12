import RwLogVerified.SortTransfer
import RwLogVerified.SortCertificate.SortWellFormedNative

namespace RwLogVerified.SortEncode

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate.rwlog_sorts
open RwLog SortTransfer
open SourceCertificate (returnedBind)
open RwLogVerified.Runtime.Sorts

abbrev InputRow := Usize × sort_input.SortDef

def spelling (nm : Option Nat → Sym) (id : Usize) : Sym := nm (some id.val)

def sourceCase (nm : Option Nat → Sym) (item : NumericCase) :
    Sym × List (Option Name) :=
  (spelling nm item.1, item.2.val.map (Option.map (spelling nm)))

def sourceExcluded (nm : Option Nat → Sym) (item : Usize × Usize) : Sym × Nat :=
  (spelling nm item.1, item.2.val)

def sourceRest (nm : Option Nat → Sym)
    (item : alloc.vec.Vec (Usize × Usize) × Option Usize) : List (Sym × Nat) × Option Name :=
  (item.1.val.map (sourceExcluded nm), item.2.map (spelling nm))

def sourceDeclaration (nm : Option Nat → Sym) (item : InputRow) : Name × SortDef :=
  (spelling nm item.1, ⟨item.2.cases.val.map (sourceCase nm), item.2.rest.map (sourceRest nm)⟩)

private theorem used_slot {A : Type} {source : Slice A} {index : Usize} {item : A}
    (inRange : index.val < source.val.length)
    (read : Slice.index_usize source index = .ok item) :
    source.val[index.val]? = some item := by
  have exactRead := Slice.index_usize_spec source index inRange
  rw [read, WP.spec_ok] at exactRead
  rw [List.getElem?_eq_getElem inRange, exactRead]

private theorem deref_contents {A : Type} (vector : alloc.vec.Vec A) :
    vector.deref.val = vector.val := Slice.from_val _ _

private theorem actual_append {A : Type} {before after : alloc.vec.Vec A} {item : A}
    (returned : before.push item = .ok after) : after.val = before.val ++ [item] := by
  unfold alloc.vec.Vec.push at returned
  dsimp only at returned
  split at returned
  · cases Result.ok_injective returned
    simp
  · simp at returned

private theorem actual_next {before after : Usize}
    (returned : before + 1#usize = Result.ok after) : after.val = before.val + 1 := by
  have exactAdd := UScalar.add_equiv before 1#usize
  rw [returned, Result.match.ok] at exactAdd
  exact exactAdd.2.1

private theorem word_sound {id count : Usize} {word : U32}
    (returned : sort_input.code id count = .ok (.Ok word)) :
    word.val = id.val ∧ id.val < count.val := by
  unfold sort_input.code at returned
  simp only [lift, Std.bind_ok] at returned
  split at returned
  · simp at returned
  · rename_i fits
    split at returned
    · simp at returned
    · rename_i issued
      have maxWord := U32.cast_Usize_val_eq core.num.U32.MAX
      have bound := Nat.le_of_not_gt (show ¬ (UScalar.cast .Usize core.num.U32.MAX).val < id.val from fits)
      rw [maxWord, show core.num.U32.MAX.val = 4294967295 from rfl] at bound
      have bounds : id.val < 2 ^ UScalarTy.U32.numBits := by
        change id.val < 4294967296
        omega
      have exactWord : (UScalar.cast .U32 id).val = id.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq .U32 id bounds
      have same := core.result.Result.Ok.inj (Result.ok_injective returned)
      exact ⟨same ▸ exactWord, by scalar_tac⟩

private theorem child_sound (nm : Option Nat → Sym) {id : Option Usize} {count : Usize}
    {word : Option U32} (returned : sort_input.child id count = .ok (.Ok word)) :
    word.map (SortDecision.symbol nm) = id.map (spelling nm) := by
  cases id with
  | none =>
    have exactWord := core.result.Result.Ok.inj (Result.ok_injective returned)
    exact exactWord ▸ rfl
  | some id =>
    unfold sort_input.child at returned
    obtain ⟨value, wordCall, finish⟩ := returnedBind returned
    cases value with
    | Err error => simp at finish
    | Ok exactWord =>
      have same := core.result.Result.Ok.inj (Result.ok_injective finish)
      subst word
      simp only [Option.map_some, SortDecision.symbol, spelling, (word_sound wordCall).1]

private def OrderedStep {A B State Output Meaning : Type}
    (raw : List A) (decodeRaw : A → Meaning) (decodeResult : B → Meaning)
    (cursor : State → Usize) (stored : State → List B) (observe : Output → Option (List B))
    (state : State) : ControlFlow State Output → Prop
  | .done output => ∀ rows, observe output = some rows → (cursor state).val = raw.length ∧ rows = stored state
  | .cont next =>
    ∃ rawItem item, raw[(cursor state).val]? = some rawItem ∧
      decodeResult item = decodeRaw rawItem ∧
      (cursor next).val = (cursor state).val + 1 ∧ stored next = stored state ++ [item]

private theorem copied_loop {A B State Output Meaning : Type}
    (raw : List A) (decodeRaw : A → Meaning) (decodeResult : B → Meaning)
    (cursor : State → Usize) (stored : State → List B) (observe : Output → Option (List B))
    (body : State → Result (ControlFlow State Output))
    (steps : ∀ state next, (cursor state).val ≤ raw.length → body state = .ok next →
      OrderedStep raw decodeRaw decodeResult cursor stored observe state next)
    {initial : State} {output : Output} {rows : List B}
    (first : (cursor initial).val = 0) (empty : stored initial = [])
    (returned : loop body initial = .ok output) (accepted : observe output = some rows) :
    rows.map decodeResult = raw.map decodeRaw := by
  suffices ∀ size state, raw.length - (cursor state).val = size →
    (cursor state).val ≤ raw.length →
    (stored state).map decodeResult = (raw.take (cursor state).val).map decodeRaw →
    loop body state = .ok output → rows.map decodeResult = raw.map decodeRaw from
    this raw.length initial (by simp [first]) (by simp [first]) (by simp [first, empty]) returned
  intro size
  induction size using Nat.strong_induction_on with
  | h size ih =>
    intro state ranked within previous run
    rw [loop.eq_1] at run
    obtain ⟨result, actual, continued⟩ := returnedBind run
    have step := steps state result within actual
    cases result with
    | done finished =>
      cases Result.ok_injective continued
      obtain ⟨last, same⟩ := step rows accepted
      simpa only [← same, last, List.take_length] using previous
    | cont next =>
      obtain ⟨rawItem, item, found, same, moved, push⟩ := step
      obtain ⟨inRange, exactItem⟩ := List.getElem?_eq_some_iff.mp found
      apply ih (raw.length - (cursor next).val) (by omega) next rfl (by omega) ?_ continued
      rw [push, moved, List.take_succ_eq_append_getElem inRange, List.map_append, List.map_append,
        previous, List.map_singleton, List.map_singleton, same, exactItem]

private theorem children_sound (nm : Option Nat → Sym) {names : Slice (Option Usize)} {count : Usize}
    {words : alloc.vec.Vec (Option U32)}
    (returned : sort_input.children names count = .ok (.Ok words)) :
    words.val.map (Option.map (SortDecision.symbol nm)) = names.val.map (Option.map (spelling nm)) := by
  unfold sort_input.children sort_input.children_loop at returned
  obtain ⟨⟨actual, _⟩, ran, returned⟩ := returnedBind returned
  simp only [ite_self] at returned
  cases Result.ok_injective returned
  refine copied_loop names.val (Option.map (spelling nm)) (Option.map (SortDecision.symbol nm))
    (fun state : alloc.vec.Vec (Option U32) × Usize => state.2) (fun state => state.1.val)
    (fun (answer, _) => match answer with | .Ok v => some v.val | .Err _ => none)
    _ ?_ rfl rfl ran rfl
  intro ⟨known, cursor⟩ next within step
  unfold sort_input.children_loop.body at step
  dsimp only at step
  split at step
  · rename_i finished
    cases Result.ok_injective step
    intro rows accepted
    exact ⟨by scalar_tac, Option.some.inj accepted.symm⟩
  · rename_i unfinished
    have inRange : cursor.val < names.val.length := by scalar_tac
    obtain ⟨source, found, rest⟩ := returnedBind step
    obtain ⟨child, childCall, rest⟩ := returnedBind rest
    cases child with
    | Err _ =>
      cases Result.ok_injective rest
      intro rows impossible
      simp at impossible
    | Ok word =>
      obtain ⟨stored, appendCall, rest⟩ := returnedBind rest
      obtain ⟨nextCursor, nextCall, finish⟩ := returnedBind rest
      cases Result.ok_injective finish
      exact ⟨source, word, used_slot inRange found, child_sound nm childCall,
        actual_next nextCall, actual_append appendCall⟩


private theorem cases_sound (nm : Option Nat → Sym) {rows : Slice NumericCase} {count work arity : Usize}
    {copied : alloc.vec.Vec sort_decision.Case} {workAfter arityAfter : Usize}
    (returned : sort_input.cases rows count work arity = .ok (.Ok copied, workAfter, arityAfter)) :
    copied.val.map (SortDecision.decodeCase nm) = rows.val.map (sourceCase nm) := by
  unfold sort_input.cases sort_input.cases_loop at returned
  obtain ⟨⟨actual, _, _, _⟩, ran, returned⟩ := returnedBind returned
  simp only [ite_self] at returned
  cases Result.ok_injective returned
  refine copied_loop rows.val (sourceCase nm) (SortDecision.decodeCase nm)
    (fun (_, _, _, cursor) => cursor)
    (fun (_, _, (saved : alloc.vec.Vec sort_decision.Case), _) => saved.val)
    (fun (answer, _, _, _) => match answer with | .Ok out => some out.val | .Err _ => none)
    _ ?_ rfl rfl ran rfl
  intro ⟨work, largest, known, cursor⟩ next within step
  unfold sort_input.cases_loop.body at step
  dsimp only at step
  split at step
  · rename_i finished
    cases Result.ok_injective step
    intro rows accepted
    exact ⟨by scalar_tac, Option.some.inj accepted.symm⟩
  · rename_i unfinished
    have inRange : cursor.val < rows.val.length := by scalar_tac
    obtain ⟨⟨head, arguments⟩, found, remaining⟩ := returnedBind step
    change Std.bind (sort_input.spend work arguments.len) _ = .ok next at remaining
    obtain ⟨⟨spent, workRest⟩, _, remaining⟩ := returnedBind remaining
    cases spent with
    | Err error =>
      cases Result.ok_injective remaining
      intro rows impossible
      simp at impossible
    | Ok _ =>
      obtain ⟨named, nameCall, remaining⟩ := returnedBind remaining
      cases named with
      | Err _ =>
        cases Result.ok_injective remaining
        intro rows impossible
        simp at impossible
      | Ok word =>
        simp only [lift, Std.bind_ok] at remaining
        obtain ⟨children, childrenCall, remaining⟩ := returnedBind remaining
        cases children with
        | Err _ =>
          cases Result.ok_injective remaining
          intro rows impossible
          simp at impossible
        | Ok children =>
          obtain ⟨stored, appendCall, remaining⟩ := returnedBind remaining
          obtain ⟨nextCursor, nextCall, finish⟩ := returnedBind remaining
          cases Result.ok_injective finish
          refine ⟨(head, arguments), { constructor := word, children }, used_slot inRange found,
            ?_, actual_next nextCall, actual_append appendCall⟩
          simp only [SortDecision.decodeCase, sourceCase, SortDecision.symbol, spelling, (word_sound nameCall).1]
          have ordered : children.val.map (Option.map (SortDecision.symbol nm)) =
              arguments.val.map (Option.map (spelling nm)) := by
            exact (children_sound nm (names := arguments.deref) childrenCall).trans
              (congrArg (List.map (Option.map (spelling nm))) (deref_contents arguments))
          exact congrArg (fun items => (nm (some head.val), items)) ordered

private theorem exclusions_sound (nm : Option Nat → Sym) {rows : Slice (Usize × Usize)} {count arity : Usize}
    {copied : alloc.vec.Vec (U32 × Usize)} {arityAfter : Usize}
    (returned : sort_input.exclusions rows count arity = .ok (.Ok copied, arityAfter)) :
    copied.val.map (SortDecision.decodeExcluded nm) = rows.val.map (sourceExcluded nm) := by
  unfold sort_input.exclusions sort_input.exclusions_loop at returned
  obtain ⟨⟨actual, _, _⟩, ran, returned⟩ := returnedBind returned
  simp only [ite_self] at returned
  cases Result.ok_injective returned
  refine copied_loop rows.val (sourceExcluded nm) (SortDecision.decodeExcluded nm)
    (fun (_, _, cursor) => cursor)
    (fun (_, (saved : alloc.vec.Vec (U32 × Usize)), _) => saved.val)
    (fun (answer, _, _) => match answer with | .Ok out => some out.val | .Err _ => none)
    _ ?_ rfl rfl ran rfl
  intro ⟨largest, known, cursor⟩ next within step
  unfold sort_input.exclusions_loop.body at step
  dsimp only at step
  split at step
  · rename_i finished
    cases Result.ok_injective step
    intro rows accepted
    exact ⟨by scalar_tac, Option.some.inj accepted.symm⟩
  · rename_i unfinished
    have inRange : cursor.val < rows.val.length := by scalar_tac
    obtain ⟨⟨head, arity⟩, found, remaining⟩ := returnedBind step
    change Std.bind (sort_input.code head count) _ = .ok next at remaining
    obtain ⟨named, nameCall, remaining⟩ := returnedBind remaining
    cases named with
    | Err _ =>
      cases Result.ok_injective remaining
      intro rows impossible
      simp at impossible
    | Ok word =>
      simp only [lift, Std.bind_ok] at remaining
      obtain ⟨stored, appendCall, remaining⟩ := returnedBind remaining
      obtain ⟨nextCursor, nextCall, finish⟩ := returnedBind remaining
      cases Result.ok_injective finish
      refine ⟨(head, arity), (word, arity), used_slot inRange found,
        ?_, actual_next nextCall, actual_append appendCall⟩
      simp only [SortDecision.decodeExcluded, sourceExcluded, SortDecision.symbol, spelling,
        (word_sound nameCall).1]


private theorem declaration_sound (nm : Option Nat → Sym) {id count work largest : Usize}
    {body : sort_input.SortDef} {row : sort_decision.Declaration} {workAfter largestAfter : Usize}
    (returned : sort_input.declaration id body count work largest = .ok (.Ok row, workAfter, largestAfter)) :
    SortDecision.decodeDeclaration nm row = sourceDeclaration nm (id, body) := by
  unfold sort_input.declaration at returned
  obtain ⟨⟨charged, work1⟩, _, remaining⟩ := returnedBind returned
  cases charged with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at remaining
  | Ok paid =>
    obtain ⟨branch, branched, remaining⟩ := returnedBind remaining
    change Result.ok (.Continue paid) = .ok branch at branched
    cases Result.ok_injective branched
    obtain ⟨⟨charged, work2⟩, _, remaining⟩ := returnedBind remaining
    cases charged with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at remaining
    | Ok paid =>
      obtain ⟨branch, branched, remaining⟩ := returnedBind remaining
      change Result.ok (.Continue paid) = .ok branch at branched
      cases Result.ok_injective branched
      obtain ⟨named, nameCall, remaining⟩ := returnedBind remaining
      cases named with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at remaining
      | Ok word =>
        obtain ⟨branch, branched, remaining⟩ := returnedBind remaining
        change Result.ok (.Continue word) = .ok branch at branched
        cases Result.ok_injective branched
        obtain ⟨⟨cases, work3, arity3⟩, casesCall, remaining⟩ := returnedBind remaining
        cases cases with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at remaining
        | Ok copied =>
          obtain ⟨branch, branched, remaining⟩ := returnedBind remaining
          change Result.ok (.Continue copied) = .ok branch at branched
          cases Result.ok_injective branched
          have exactCases : copied.val.map (SortDecision.decodeCase nm) = body.cases.val.map (sourceCase nm) := by
            exact (cases_sound nm (rows := body.cases.deref) casesCall).trans
              (congrArg (List.map (sourceCase nm)) (deref_contents body.cases))
          have exactName : SortDecision.symbol nm word = spelling nm id := by
            simp only [SortDecision.symbol, spelling, (word_sound nameCall).1]
          cases defaultAt : body.rest with
          | none =>
            have finish : Result.ok ((.Ok { «name» := word, cases := copied, default := none } :
                core.result.Result sort_decision.Declaration sort_input.InputError),
                  work3, arity3) = .ok (.Ok row, workAfter, largestAfter) := by
              simpa only [defaultAt] using remaining
            cases Result.ok_injective finish
            simp only [SortDecision.decodeDeclaration, sourceDeclaration, defaultAt, Option.map_none, exactName]
            exact congrArg (fun cases => (spelling nm id, ({ cases, rest := none } : SortDef))) exactCases
          | some defaultSpec =>
            obtain ⟨keys, child⟩ := defaultSpec
            simp only [defaultAt] at remaining
            change Std.bind (sort_input.spend work3 keys.len) _ =
              Result.ok (core.result.Result.Ok row, workAfter, largestAfter) at remaining
            obtain ⟨⟨charged, work4⟩, _, remaining⟩ := returnedBind remaining
            cases charged with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at remaining
            | Ok paid =>
              obtain ⟨branch, branched, remaining⟩ := returnedBind remaining
              change Result.ok (.Continue paid) = .ok branch at branched
              cases Result.ok_injective branched
              obtain ⟨⟨exclusions, arity4⟩, excludeCall, remaining⟩ := returnedBind remaining
              cases exclusions with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at remaining
              | Ok excluded =>
                obtain ⟨branch, branched, remaining⟩ := returnedBind remaining
                change Result.ok (.Continue excluded) = .ok branch at branched
                cases Result.ok_injective branched
                obtain ⟨argument, childCall, remaining⟩ := returnedBind remaining
                cases argument with
                | Err _ =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at remaining
                | Ok childWord =>
                  obtain ⟨branch, branched, remaining⟩ := returnedBind remaining
                  change Result.ok (.Continue childWord) = .ok branch at branched
                  cases Result.ok_injective branched
                  cases Result.ok_injective remaining
                  have exactExcluded : excluded.val.map (SortDecision.decodeExcluded nm) =
                      keys.val.map (sourceExcluded nm) := by
                    exact (exclusions_sound nm (rows := keys.deref) excludeCall).trans
                      (congrArg (List.map (sourceExcluded nm)) (deref_contents keys))
                  have exactChild := child_sound nm childCall
                  simp only [SortDecision.decodeDeclaration, SortDecision.decodeDefault, sourceDeclaration,
                    sourceRest, defaultAt, Option.map_some, exactName, exactCases, exactExcluded, exactChild]

private theorem declarations_sound (nm : Option Nat → Sym) {source : Slice InputRow}
    {count work largest : Usize} {copied : alloc.vec.Vec sort_decision.Declaration}
    {cases exclusions workAfter arityAfter : Usize}
    (returned : sort_input.declarations source count work largest =
      .ok (.Ok (copied, cases, exclusions), workAfter, arityAfter)) :
    copied.val.map (SortDecision.decodeDeclaration nm) = source.val.map (sourceDeclaration nm) := by
  unfold sort_input.declarations sort_input.declarations_loop at returned
  obtain ⟨⟨actual, _, _, _⟩, ran, returned⟩ := returnedBind returned
  simp only [ite_self] at returned
  cases Result.ok_injective returned
  refine copied_loop source.val (sourceDeclaration nm) (SortDecision.decodeDeclaration nm)
    (fun (_, _, _, _, _, cursor) => cursor)
    (fun (_, _, (saved : alloc.vec.Vec sort_decision.Declaration), _) => saved.val)
    (fun (answer, _, _, _) => match answer with | .Ok (out, _) => some out.val | .Err _ => none)
    _ ?_ rfl rfl ran rfl
  intro ⟨work, largest, known, caseCount, exclusionCount, cursor⟩ next within step
  unfold sort_input.declarations_loop.body at step
  dsimp only at step
  split at step
  · rename_i finished
    cases Result.ok_injective step
    intro rows accepted
    exact ⟨by scalar_tac, Option.some.inj accepted.symm⟩
  · rename_i unfinished
    have inRange : cursor.val < source.val.length := by scalar_tac
    obtain ⟨⟨head, body⟩, found, remaining⟩ := returnedBind step
    change Std.bind (sort_input.declaration head body count work largest) _ = .ok next at remaining
    obtain ⟨⟨declared, workRest, arityRest⟩, declarationCall, remaining⟩ := returnedBind remaining
    cases declared with
    | Err _ =>
      cases Result.ok_injective remaining
      intro rows impossible
      simp at impossible
    | Ok row =>
      obtain ⟨_, _, remaining⟩ := returnedBind remaining
      obtain ⟨_, _, remaining⟩ := returnedBind remaining
      obtain ⟨_, _, remaining⟩ := returnedBind remaining
      obtain ⟨stored, appendCall, remaining⟩ := returnedBind remaining
      obtain ⟨nextCursor, nextCall, finish⟩ := returnedBind remaining
      cases Result.ok_injective finish
      exact ⟨(head, body), row, used_slot inRange found, declaration_sound nm declarationCall,
        actual_next nextCall, actual_append appendCall⟩

private theorem encode_sound (nm : Option Nat → Sym) {source : Slice InputRow} {count work : Usize}
    {encoded : sort_input.Input} {remainingWork : Usize}
    (returned : sort_input.encode source count work = .ok (.Ok encoded, remainingWork)) :
    encoded.declarations.val.map (SortDecision.decodeDeclaration nm) = source.val.map (sourceDeclaration nm) := by
  unfold sort_input.encode at returned
  obtain ⟨⟨declared, workAfter, largest⟩, checked, remaining⟩ := returnedBind returned
  cases declared with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at remaining
  | Ok row =>
    obtain ⟨branch, branched, remaining⟩ := returnedBind remaining
    change Result.ok (.Continue row) = .ok branch at branched
    cases Result.ok_injective branched
    obtain ⟨rows, cases, excludes⟩ := row
    obtain ⟨outcome, computed, remaining⟩ := returnedBind remaining
    change Result.ok (Usize.checked_add largest 1#usize) = .ok outcome at computed
    cases Result.ok_injective computed
    cases arity : Usize.checked_add largest 1#usize with
    | none => simp [arity] at remaining
    | some limit =>
      rw [arity] at remaining
      cases Result.ok_injective remaining
      exact declarations_sound nm checked

/-- The checked encoding preserves numeric sort names in declaration order. -/
theorem encoded_names {nm : Option Nat → Sym} (injective : Function.Injective nm)
    {source : Slice InputRow} {count work : Usize} {encoded : sort_input.Input} {remainingWork : Usize}
    (returned : sort_input.encode source count work = .ok (.Ok encoded, remainingWork)) :
    encoded.declarations.val.map (fun row => row.name.val) = source.val.map (fun row => row.1.val) := by
  apply (List.map_inj_right (f := fun i : Nat => nm (some i))
    (fun _ _ same => Option.some.inj (injective same))).mp
  simpa only [List.map_map, Function.comp_def, SortDecision.decodeDeclaration, SortDecision.symbol,
    sourceDeclaration, spelling] using congrArg (List.map Prod.fst) (encode_sound nm returned)


/-- The installed interpretation uses the structural definition data in the
typed input, in declaration order. -/
def typedSorts (program : SourceCertificate.RawProgram) : Sorts :=
  program.sorts.val.map fun (sortName, sort) =>
    (sortName, ⟨sort.cases.val.map (fun (head, args) => (head, args.val)),
      sort.rest.map (fun (exclusions, child) =>
        (exclusions.val.map (fun (head, arity) => (head, arity.val)), child))⟩)

private theorem ordered_meaning {A B C : Type} {raw : List A} {owned : List B} {rel : A → B → Prop}
    {decodeRaw : A → C} {decodeOwned : B → C} (ordered : OrderedAt raw owned rel)
    (same : ∀ a b, rel a b → decodeOwned b = decodeRaw a) :
    owned.map decodeOwned = raw.map decodeRaw := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  cases read : raw[i]? with
  | none =>
    have endAt : raw.length ≤ i := List.getElem?_eq_none_iff.mp read
    rw [List.getElem?_eq_none (by simpa only [ordered.1] using endAt)]
    rfl
  | some item =>
    obtain ⟨copied, ownedAt, matched⟩ := ordered.2 i item read
    rw [ownedAt, Option.map_some, Option.map_some, same item copied matched]

private theorem argument_meaning {symbols : Slice String} {nm : Option Nat → Sym}
    (names : ∀ (i : Nat) (raw : String), symbols.val[i]? = some raw → nm (some i) = raw)
    {raw : Option String} {word : Option Usize}
    (checked : SourceCertificate.SortArgumentAt symbols raw word) :
    word.map (spelling nm) = raw := by
  cases raw <;> cases word <;> simp_all [SourceCertificate.SortArgumentAt, spelling]

private theorem owned_case_meaning {symbols : Slice String} {nm : Option Nat → Sym}
    (names : ∀ (i : Nat) (raw : String), symbols.val[i]? = some raw → nm (some i) = raw)
    {raw : SourceCertificate.RawSortCase} {spec : NumericCase} (checked : OwnedCaseAt symbols raw spec) :
    sourceCase nm spec = (raw.1, raw.2.val) := by
  refine Prod.ext (names _ _ checked.1) ?_
  change spec.2.val.map (Option.map (spelling nm)) = raw.2.val
  simpa only [List.map_id] using
    ordered_meaning checked.2 (decodeRaw := id) (fun _ _ field => argument_meaning names field)

private theorem owned_sort_meaning {symbols : Slice String} {nm : Option Nat → Sym}
    (names : ∀ (i : Nat) (raw : String), symbols.val[i]? = some raw → nm (some i) = raw)
    {raw : SourceCertificate.RawSort} {spec : NumericSort} (checked : OwnedSortAt symbols raw spec) :
    (⟨spec.cases.val.map (sourceCase nm), spec.rest.map (sourceRest nm)⟩ : SortDef) =
      ⟨raw.cases.val.map (fun (head, args) => (head, args.val)),
       raw.rest.map (fun (excluded, child) => (excluded.val.map (fun (head, arity) => (head, arity.val)), child))⟩ := by
  refine congrArg₂ SortDef.mk
    (ordered_meaning checked.1 (fun _ _ => owned_case_meaning names)) ?_
  have rest := checked.2
  cases rawRest : raw.rest <;> cases specRest : spec.rest <;>
    simp only [rawRest, specRest, Option.map_none, Option.map_some] at rest ⊢
  rename_i original encoded
  obtain ⟨excluded, child⟩ := original
  obtain ⟨copied, copiedChild⟩ := encoded
  refine congrArg some (Prod.ext ?_ (argument_meaning names rest.2))
  exact ordered_meaning rest.1 (by
    intro original encoded related
    exact Prod.ext (names _ _ related.1) (congrArg UScalar.val related.2))

theorem owned_meaning {program : SourceCertificate.RawProgram} {symbols : Slice String}
    {nm : Option Nat → Sym} {owned : NumericDeclarations}
    (names : ∀ (i : Nat) (raw : String), symbols.val[i]? = some raw → nm (some i) = raw)
    (checked : OwnedSortsAt program symbols owned) :
    owned.val.map (sourceDeclaration nm) = typedSorts program := by
  refine ordered_meaning checked ?_
  intro raw spec matchRow
  exact Prod.ext (names _ _ matchRow.1) (owned_sort_meaning names matchRow.2)

/-- Successful encoding of the transferred Rust rows preserves the original
typed sorts, including first-match priority and default arities. -/
theorem encode_source_sorts {program : SourceCertificate.RawProgram} {symbols : Slice String}
    {nm : Option Nat → Sym} {owned : NumericDeclarations}
    {count budget left : Usize} {encoded : sort_input.Input}
    (names : ∀ (i : Nat) (raw : String), symbols.val[i]? = some raw → nm (some i) = raw)
    (checked : OwnedSortsAt program symbols owned)
    (encodedCall : sort_input.encode owned.deref count budget = .ok (.Ok encoded, left)) :
    SortDecision.SortsAt nm encoded.declarations.deref (typedSorts program) := by
  unfold SortDecision.SortsAt
  rw [deref_contents]
  exact (encode_sound nm encodedCall).trans (by
    rw [deref_contents]
    exact owned_meaning names checked)


/-- A successful admissibility check on the declarations emitted by this
encoding proves validity of the fixed source sorts. If the declaration list
is nonempty, it also retains the checked membership automaton and its
inhabited-state witnesses. -/
theorem prepared_source_sound {program : SourceCertificate.RawProgram} {symbols : Slice String}
    {nm : Option Nat → Sym} {owned : NumericDeclarations}
    {count budget left : Usize} {encoded : sort_input.Input}
    {certificate : sort_wellformed.Certificate} {limits : sort_wellformed.Limits}
    (injective : Function.Injective nm)
    (names : ∀ (i : Nat) (raw : String), symbols.val[i]? = some raw → nm (some i) = raw)
    (checked : OwnedSortsAt program symbols owned)
    (encodedCall : sort_input.encode owned.deref count budget = .ok (.Ok encoded, left))
    (prepared : sort_wellformed.check_prepared encoded.declarations.deref certificate limits = .ok (.Ok true)) :
    (typedSorts program).WellFormed ∧
      (encoded.declarations.val ≠ [] →
        SortWellFormedNative.CertificateAt nm encoded.declarations.deref certificate limits ∧
          SortWellFormedNative.InhabitedRows certificate.cardinalities.val) := by
  have distinct := encode_source_sorts names checked encodedCall
  have checkedSpec := SortWellFormedNative.check_prepared_spec injective encoded.declarations.deref
    certificate limits (typedSorts program) distinct
  rw [prepared, WP.spec_ok] at checkedSpec
  have accepted := checkedSpec
  exact ⟨accepted.1.mp rfl, fun nonempty => accepted.2 rfl (fun empty =>
    nonempty ((deref_contents encoded.declarations).symm.trans empty))⟩


/-- Use the checked source spelling table to fix the same interpretation
for the owned rows, encoded declarations, and admissibility certificate. -/
theorem prepared_startup_sorts {program : SourceCertificate.RawProgram} {query : SourceCertificate.RawExpr}
    {tape : rwlog_certificate.source.SourceTape} {owned : NumericDeclarations}
    {count budget left : Usize} {encoded : sort_input.Input}
    {certificate : sort_wellformed.Certificate} {limits : sort_wellformed.Limits}
    (typed : SourceCertificate.SourceAt program query tape)
    (checked : OwnedSortsAt program tape.symbols owned)
    (encodedCall : sort_input.encode owned.deref count budget = .ok (.Ok encoded, left))
    (prepared : sort_wellformed.check_prepared encoded.declarations.deref certificate limits = .ok (.Ok true)) :
    ∃ nm : Option Nat → Sym, Function.Injective nm ∧
      (∀ (i : Nat) (raw : String), tape.symbols.val[i]? = some raw → nm (some i) = raw) ∧
      SortDecision.SortsAt nm encoded.declarations.deref (typedSorts program) ∧
      (typedSorts program).WellFormed ∧
      (encoded.declarations.val ≠ [] →
        SortWellFormedNative.CertificateAt nm encoded.declarations.deref certificate limits ∧
          SortWellFormedNative.InhabitedRows certificate.cardinalities.val) := by
  obtain ⟨nm, unique, names⟩ := typed.name_decoding
  exact ⟨nm, unique, names, encode_source_sorts names checked encodedCall,
    prepared_source_sound unique names checked encodedCall prepared⟩

end RwLogVerified.SortEncode
