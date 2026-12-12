import RwLogVerified.Runtime.Sorts.SortDecision

/-! The live checked input adapter reads canonical plan IDs and retains source declaration order. -/

open Aeneas Aeneas.Std Result ControlFlow alloc.vec rwlog_sorts RwLog

namespace RwLogVerified.Runtime.Sorts.SortInput

abbrev PlanCase := Usize × Vec (Option Usize)
abbrev PlanKey := Usize × Usize
abbrev PlanDefault := Vec PlanKey × Option Usize
abbrev PlanDeclaration := Usize × sort_input.SortDef
abbrev InputError := sort_input.InputError
abbrev Verdict (A : Type) := core.result.Result A InputError

open SortDecision (decodeCase decodeDefault decodeDeclaration decodeExcluded)

def symbol (nm : Option Nat → Sym) (id : Usize) : Sym := nm (some id.val)

def planCase (nm : Option Nat → Sym) (row : PlanCase) : Sym × List (Option Name) :=
  (symbol nm row.1, row.2.val.map (Option.map (symbol nm)))

def planKey (nm : Option Nat → Sym) (row : PlanKey) : Sym × Nat :=
  (symbol nm row.1, row.2.val)

def planDefault (nm : Option Nat → Sym) (row : PlanDefault) : List (Sym × Nat) × Option Name :=
  (row.1.val.map (planKey nm), row.2.map (symbol nm))

def planDeclaration (nm : Option Nat → Sym) (row : PlanDeclaration) : Name × SortDef :=
  (symbol nm row.1, ⟨row.2.cases.val.map (planCase nm), row.2.rest.map (planDefault nm)⟩)

private theorem emit_prefix {A B C : Type} (a : A → C) (b : B → C) {xs : List A} {ys : List B}
    {i : Nat} (inside : i < xs.length) (prefixEq : ys.map b = (xs.take i).map a)
    (value : B) (same : b value = a xs[i]) :
    (ys ++ [value]).map b = (xs.take (i + 1)).map a := by
  rw [List.take_succ_eq_append_getElem inside, List.map_append, List.map_append, prefixEq]
  simp only [List.map_singleton, same]

private theorem emitted_length {A B C : Type} (a : A → C) (b : B → C) {xs : List A} {ys : List B}
    {i : Nat} (range : i ≤ xs.length) (prefixEq : ys.map b = (xs.take i).map a) :
    ys.length = i := by
  simpa [List.length_take, Nat.min_eq_left range] using congrArg List.length prefixEq

private theorem vec_deref {T : Type} (v : Vec T) : v.deref.val = v.val := by
  simp [Vec.deref]

private theorem residual_eq {T : Type} (failure : InputError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame InputError) (.Err failure) = ok (.Err failure) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

private theorem code_spec (nm : Option Nat → Sym) (id width : Usize) :
    sort_input.code id width ⦃ decision =>
      match decision with
      | .Ok word => SortDecision.symbol nm word = symbol nm id ∧ word.val = id.val ∧ id.val < width.val
      | .Err .Capacity => U32.max < id.val
      | .Err .UnknownSymbol => id.val ≤ U32.max ∧ width.val ≤ id.val ⦄ := by
  unfold sort_input.code
  have max32 : core.num.U32.MAX.val = U32.max := by simp [core.num.U32.MAX, U32.rMax, U32.max, U32.numBits]
  have maxFits : core.num.U32.MAX.val ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq, max32]
    rcases Usize.bounds_eq with bits | bits
    · exact bits.ge
    · rw [bits]
      rw [U32.max_eq, U64.max_eq]
      decide
  step with UScalar.cast_inBounds_spec .Usize core.num.U32.MAX maxFits as ⟨largest, enlarged⟩
  have maxEq := enlarged.trans max32
  split
  · exact (WP.spec_ok _).mpr (by scalar_tac)
  · split
    · exact (WP.spec_ok _).mpr ⟨by scalar_tac, by scalar_tac⟩
    · have fits : id.val ≤ U32.max := by scalar_tac
      step with UScalar.cast_inBounds_spec .U32 id (by scalar_tac) as ⟨word, written⟩
      exact ⟨by simp [SortDecision.symbol, symbol, written], written, by scalar_tac⟩

private theorem child_spec (nm : Option Nat → Sym) (id : Option Usize) (width : Usize) :
    sort_input.child id width ⦃ decision =>
      match decision with
      | .Ok word => word.map (SortDecision.symbol nm) = id.map (symbol nm)
      | .Err _ => True ⦄ := by
  unfold sort_input.child
  cases id with
  | none => exact (WP.spec_ok _).mpr rfl
  | some id =>
    step with code_spec nm id width as ⟨decision, exactCode⟩
    cases decision with
    | Ok word => exact (WP.spec_ok _).mpr (congrArg some exactCode.1)
    | Err _ => exact (WP.spec_ok _).mpr trivial

private theorem children_spec (nm : Option Nat → Sym) (source : Slice (Option Usize)) (width : Usize) :
    sort_input.children source width ⦃ decision =>
      match decision with
      | .Ok words => words.val.map (Option.map (SortDecision.symbol nm)) = source.val.map (Option.map (symbol nm))
      | .Err _ => True ⦄ := by
  unfold sort_input.children sort_input.children_loop
  apply loop.spec_decr_nat (fun p : Vec (Option U32) × Usize => source.val.length - p.2.val)
    (fun p => p.2.val ≤ source.val.length ∧
      p.1.val.map (Option.map (SortDecision.symbol nm)) = (source.val.take p.2.val).map (Option.map (symbol nm)))
  · rintro ⟨words, cursor⟩ ⟨range, copied⟩
    dsimp only at range copied
    unfold sort_input.children_loop.body
    dsimp only
    split
    · have full : cursor.val = source.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [full] using copied)
    · have inside : cursor.val < source.val.length := by scalar_tac
      have sliceRoom : source.val.length ≤ Usize.max := by scalar_tac
      have writtenLength := emitted_length (Option.map (symbol nm)) (Option.map (SortDecision.symbol nm)) range copied
      step with Slice.index_usize_spec source cursor inside as ⟨id, read⟩
      step with child_spec nm id width as ⟨decision, exactChild⟩
      cases decision with
      | Err _ => exact (WP.spec_ok _).mpr trivial
      | Ok word =>
        step with Vec.push_spec words word (by omega) as ⟨out, write⟩
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨advance, advanced⟩
        have increment : advance.val = cursor.val + 1 := advanced
        refine ⟨by omega, ?_, by omega⟩
        rw [increment, write]
        apply emit_prefix _ _ inside copied
        rw [← read]
        exact exactChild
  · simp

/-- The declaration observer retains the first position of each emitted name.
Observing constructors leaves the declaration index unchanged. -/
structure CorrectObserver {O : Type} (observer : sort_input.InputObserver O)
    (valid : O → Prop) (namesAt : O → List U32 → Prop) : Prop where
  declaration : ∀ state word position known, valid state → namesAt state known →
    position.val = known.length → observer.declaration state word position ⦃ out =>
      valid out ∧ namesAt out (known ++ [word]) ⦄
  constructor : ∀ state word known, valid state → namesAt state known → observer.constructor state word ⦃ out =>
      valid out ∧ namesAt out known ⦄

private theorem spend_spec (work units : Usize) :
    sort_input.spend work units ⦃ result =>
      match result.1 with
      | .Ok _ => result.2.val + units.val = work.val
      | .Err _ => result.2 = work ⦄ := by
  unfold sort_input.spend
  split
  · exact (WP.spec_ok _).mpr rfl
  · step with Usize.sub_spec (x := work) (y := units) (by scalar_tac) as ⟨out, used⟩
    scalar_tac

def caseWork (rows : List PlanCase) : Nat := (rows.map (fun row => row.2.val.length)).sum

def exclusionCount (body : sort_input.SortDef) : Nat :=
  body.rest.elim 0 (fun rest => rest.1.val.length)

def rowWork (body : sort_input.SortDef) : Nat :=
  1 + body.cases.val.length + caseWork body.cases.val + exclusionCount body

private theorem cases_spec {O : Type} {observer : sort_input.InputObserver O} {valid : O → Prop}
    (collect : ∀ state word, valid state → observer.constructor state word ⦃ out => valid out ⦄)
    (state : O) (live : valid state) (nm : Option Nat → Sym)
    (source : Slice PlanCase) (width work largest : Usize) :
    sort_input.cases observer state source width work largest ⦃ out =>
      valid out.2.1 ∧
        match out.1 with
        | .Ok rows => rows.val.map (decodeCase nm) = source.val.map (planCase nm) ∧
            out.2.2.1.val + caseWork source.val = work.val
        | .Err _ => True ⦄ := by
  unfold sort_input.cases sort_input.cases_loop
  apply loop.spec_decr_nat
    (fun p : O × Usize × Usize × Vec sort_decision.Case × Usize => source.val.length - p.2.2.2.2.val)
    (fun p => p.2.2.2.2.val ≤ source.val.length ∧ valid p.1 ∧
      p.2.2.2.1.val.map (decodeCase nm) = (source.val.take p.2.2.2.2.val).map (planCase nm) ∧
      p.2.1.val + caseWork (source.val.take p.2.2.2.2.val) = work.val)
  · rintro ⟨current, budget, arity, rows, cursor⟩ ⟨range, ready, copied, spent⟩
    dsimp only at range ready copied spent
    unfold sort_input.cases_loop.body
    dsimp only
    split
    · have full : cursor.val = source.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨ready, by simpa [full] using copied, by simpa [full] using spent⟩
    · have inside : cursor.val < source.val.length := by scalar_tac
      have sliceRoom : source.val.length ≤ Usize.max := by scalar_tac
      have writtenLength := emitted_length (planCase nm) (decodeCase nm) range copied
      step with Slice.index_usize_spec source cursor inside as ⟨id, args, read⟩
      step with spend_spec budget args.len as ⟨charge, rest, workEq⟩
      cases charge with
      | Err _ => exact (WP.spec_ok _).mpr ⟨ready, trivial⟩
      | Ok unitValue =>
        step with code_spec nm id width as ⟨head, exactCode⟩
        cases head with
        | Err _ => exact (WP.spec_ok _).mpr ⟨ready, trivial⟩
        | Ok word =>
          step with collect current word ready as ⟨next, readyNext⟩
          simp only [lift, bind_ok]
          step with children_spec nm args.deref width as ⟨decision, exactChildren⟩
          cases decision with
          | Err _ => exact (WP.spec_ok _).mpr ⟨readyNext, trivial⟩
          | Ok words =>
            step with Vec.push_spec rows { constructor := word, children := words } (by omega) as ⟨out, write⟩
            step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨advance, advanced⟩
            have increment : advance.val = cursor.val + 1 := advanced
            refine ⟨by omega, readyNext, ?_, ?_, by omega⟩
            · rw [increment, write]
              apply emit_prefix _ _ inside copied
              rw [← read]
              simpa [decodeCase, planCase, exactCode.1, vec_deref] using exactChildren
            · rw [increment, List.take_succ_eq_append_getElem inside, ← read]
              simp only [caseWork, List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil,
                Nat.add_zero]
              change rest.val + args.val.length = budget.val at workEq
              unfold caseWork at spent
              omega
  · simpa [caseWork] using live

private theorem exclusions_spec {O : Type} {observer : sort_input.InputObserver O} {valid : O → Prop}
    (collect : ∀ state word, valid state → observer.constructor state word ⦃ out => valid out ⦄)
    (state : O) (live : valid state) (nm : Option Nat → Sym)
    (source : Slice PlanKey) (width largest : Usize) :
    sort_input.exclusions observer state source width largest ⦃ out =>
      valid out.2.1 ∧
        match out.1 with
        | .Ok rows => rows.val.map (decodeExcluded nm) = source.val.map (planKey nm)
        | .Err _ => True ⦄ := by
  unfold sort_input.exclusions sort_input.exclusions_loop
  apply loop.spec_decr_nat (fun p : O × Usize × Vec (U32 × Usize) × Usize => source.val.length - p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ source.val.length ∧ valid p.1 ∧
      p.2.2.1.val.map (decodeExcluded nm) = (source.val.take p.2.2.2.val).map (planKey nm))
  · rintro ⟨current, arity, rows, cursor⟩ ⟨range, ready, copied⟩
    dsimp only at range ready copied
    unfold sort_input.exclusions_loop.body
    dsimp only
    split
    · have full : cursor.val = source.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨ready, by simpa [full] using copied⟩
    · have inside : cursor.val < source.val.length := by scalar_tac
      have sliceRoom : source.val.length ≤ Usize.max := by scalar_tac
      have writtenLength := emitted_length (planKey nm) (decodeExcluded nm) range copied
      step with Slice.index_usize_spec source cursor inside as ⟨row, read⟩
      obtain ⟨id, size⟩ := row
      step with code_spec nm id width as ⟨head, exactCode⟩
      cases head with
      | Err _ => exact (WP.spec_ok _).mpr ⟨ready, trivial⟩
      | Ok word =>
        step with collect current word ready as ⟨next, readyNext⟩
        simp only [lift, bind_ok]
        step with Vec.push_spec rows (word, size) (by omega) as ⟨out, write⟩
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨advance, advanced⟩
        have increment : advance.val = cursor.val + 1 := advanced
        refine ⟨by omega, readyNext, ?_, by omega⟩
        rw [increment, write]
        apply emit_prefix _ _ inside copied
        rw [← read]
        simp [decodeExcluded, planKey, exactCode.1]
  · simpa using live

def checkedExclusionCount (row : sort_decision.Declaration) : Nat :=
  row.default.elim 0 (fun rest => rest.excluded.val.length)

private theorem declaration_spec {O : Type} {observer : sort_input.InputObserver O} {valid : O → Prop}
    {namesAt : O → List U32 → Prop} (correct : CorrectObserver observer valid namesAt)
    (state : O) (live : valid state) (known : List U32) (named : namesAt state known)
    (nm : Option Nat → Sym) (id : Usize) (body : sort_input.SortDef)
    (position width work largest : Usize) (counted : position.val = known.length) :
    sort_input.declaration observer state id body position width work largest ⦃ out =>
      valid out.2.1 ∧
        match out.1 with
        | .Ok row => decodeDeclaration nm row = planDeclaration nm (id, body) ∧
            row.cases.val.length = body.cases.val.length ∧ checkedExclusionCount row = exclusionCount body ∧
            out.2.2.1.val + rowWork body = work.val ∧ namesAt out.2.1 (known ++ [row.name])
        | .Err _ => True ⦄ := by
  unfold sort_input.declaration
  step with spend_spec work 1#usize as ⟨marked, afterOne, markEq⟩
  cases marked with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, residual_eq, WP.spec_ok, live]
  | Ok oneValue =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with spend_spec afterOne body.cases.len as ⟨paid, afterWidth, payEq⟩
    cases paid with
    | Err _ => simp [residual_eq, WP.spec_ok, live]
    | Ok widthValue =>
      simp
      step with code_spec nm id width as ⟨head, exactHead⟩
      cases head with
      | Err _ => simp [residual_eq, WP.spec_ok, live]
      | Ok word =>
        simp
        step with correct.declaration state word position known live named counted as ⟨next, ready, knownNext⟩
        have collect : ∀ state symbol, valid state ∧ namesAt state (known ++ [word]) →
            observer.constructor state symbol ⦃ out => valid out ∧ namesAt out (known ++ [word]) ⦄ :=
          fun state symbol h => correct.constructor state symbol _ h.1 h.2
        step with cases_spec collect next ⟨ready, knownNext⟩ nm body.cases.deref width afterWidth largest
          as ⟨convertedCases, afterCases, creditCases, caseArity, liveCases, namedCases, exactCases⟩
        cases convertedCases with
        | Err _ => simp [residual_eq, WP.spec_ok, liveCases]
        | Ok rows =>
          simp
          have casesEq : rows.val.map (decodeCase nm) = body.cases.val.map (planCase nm) := by
            simpa [vec_deref] using exactCases.1
          have casesCount : rows.val.length = body.cases.val.length := by
            simpa using congrArg List.length casesEq
          have casesCharge : creditCases.val + caseWork body.cases.val = afterWidth.val := by
            simpa [vec_deref] using exactCases.2
          have spentOne : afterOne.val + 1 = work.val := markEq
          have spentWidth : afterWidth.val + body.cases.val.length = afterOne.val := payEq
          cases restEq : body.rest with
          | none =>
            refine (WP.spec_ok _).mpr ⟨liveCases, ?_, casesCount, ?_, ?_, namedCases⟩
            · simp [decodeDeclaration, planDeclaration, restEq, casesEq, exactHead.1]
            · simp [checkedExclusionCount, exclusionCount, restEq]
            · simp only [rowWork, exclusionCount, restEq, Option.elim_none, Nat.add_zero]
              omega
          | some rest =>
            obtain ⟨keys, child⟩ := rest
            step with spend_spec creditCases keys.len as ⟨paidKeys, afterKeys, keysCharge⟩
            cases paidKeys with
            | Err _ => simp [residual_eq, WP.spec_ok, liveCases]
            | Ok keysValue =>
              simp
              step with exclusions_spec collect afterCases ⟨liveCases, namedCases⟩ nm keys.deref width caseArity
                as ⟨excluded, afterExcluded, excludedArity, liveExcluded, namedExcluded, exactExcluded⟩
              cases excluded with
              | Err _ => simp [residual_eq, WP.spec_ok, liveExcluded]
              | Ok chosen =>
                simp
                step with child_spec nm child width as ⟨convertedChild, exactChild⟩
                cases convertedChild with
                | Err _ => simp [residual_eq, WP.spec_ok, liveExcluded]
                | Ok childWord =>
                  simp
                  have keysEq : chosen.val.map (decodeExcluded nm) = keys.val.map (planKey nm) := by
                    simpa [vec_deref] using exactExcluded
                  have keysCount : chosen.val.length = keys.val.length := by
                    simpa using congrArg List.length keysEq
                  refine ⟨liveExcluded, ?_, casesCount, ?_, ?_, namedExcluded⟩
                  · simp [decodeDeclaration, planDeclaration, restEq, casesEq, exactHead.1,
                      decodeDefault, planDefault, keysEq, exactChild]
                  · simpa [checkedExclusionCount, exclusionCount, restEq] using keysCount
                  · simp only [rowWork, exclusionCount, restEq, Option.elim_some]
                    have spentKeys : afterKeys.val + keys.val.length = creditCases.val := keysCharge
                    omega

private def prefixWork (rows : List PlanDeclaration) : Nat := (rows.map (fun row => rowWork row.2)).sum

private theorem declarations_spec {O : Type} {observer : sort_input.InputObserver O} {valid : O → Prop}
    {namesAt : O → List U32 → Prop} (correct : CorrectObserver observer valid namesAt)
    (state : O) (live : valid state) (named : namesAt state []) (nm : Option Nat → Sym)
    (source : Slice PlanDeclaration) (width work largest : Usize) :
    sort_input.declarations observer state source width work largest ⦃ out =>
      valid out.2.1 ∧
        match out.1 with
        | .Ok result => result.1.val.map (decodeDeclaration nm) = source.val.map (planDeclaration nm) ∧
            out.2.2.1.val + prefixWork source.val = work.val ∧
            namesAt out.2.1 (result.1.val.map sort_decision.Declaration.name)
        | .Err _ => True ⦄ := by
  unfold sort_input.declarations sort_input.declarations_loop
  let Inv := fun (p : O × Usize × Usize × Vec sort_decision.Declaration × Usize × Usize × Usize) =>
    let (current, remaining, _, rows, casesTotal, excludedTotal, cursor) := p
    cursor.val ≤ source.val.length ∧ valid current ∧
      rows.val.map (decodeDeclaration nm) = (source.val.take cursor.val).map (planDeclaration nm) ∧
      remaining.val + prefixWork (source.val.take cursor.val) = work.val ∧
      casesTotal.val + excludedTotal.val ≤ prefixWork (source.val.take cursor.val) ∧
      namesAt current (rows.val.map sort_decision.Declaration.name)
  apply loop.spec_decr_nat (fun p => source.val.length - p.2.2.2.2.2.2.val) Inv
  · rintro ⟨current, remaining, arity, rows, casesTotal, excludedTotal, cursor⟩ known
    obtain ⟨range, ready, copied, spent, aggregate, readNames⟩ := known
    change cursor.val ≤ source.val.length at range
    unfold sort_input.declarations_loop.body
    dsimp only
    split
    · have full : cursor.val = source.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨ready, by simpa [full] using copied, by simpa [full] using spent, readNames⟩
    · have inside : cursor.val < source.val.length := by scalar_tac
      have sliceRoom : source.val.length ≤ Usize.max := by scalar_tac
      have writtenLength := emitted_length (planDeclaration nm) (decodeDeclaration nm) range copied
      step with Slice.index_usize_spec source cursor inside as ⟨id, body, read⟩
      have nameCount : cursor.val = (rows.val.map sort_decision.Declaration.name).length := by simpa using writtenLength.symm
      step with declaration_spec correct current ready _ readNames nm id body cursor width remaining arity nameCount
        as ⟨answer, next, afterCharge, nextArity, readyNext, exactRow⟩
      cases answer with
      | Err _ => exact (WP.spec_ok _).mpr ⟨readyNext, trivial⟩
      | Ok row =>
        rcases exactRow with ⟨decoded, hc, he, charged, namedNext⟩
        have batch : afterCharge.val + prefixWork (source.val.take (cursor.val + 1)) = work.val := by
          rw [List.take_succ_eq_append_getElem inside, ← read]
          simp only [prefixWork, List.map_append, List.map_singleton, List.sum_append, List.sum_cons,
            List.sum_nil, Nat.add_zero]
          unfold prefixWork at spent
          omega
        have within : excludedTotal.val + checkedExclusionCount row + casesTotal.val + row.cases.val.length ≤
            prefixWork (source.val.take (cursor.val + 1)) := by
          rw [List.take_succ_eq_append_getElem inside, ← read]
          simp only [prefixWork, List.map_append, List.map_singleton, List.sum_append, List.sum_cons,
            List.sum_nil, Nat.add_zero]
          rw [hc, he]
          unfold prefixWork at aggregate
          have rowRoom : body.cases.val.length + exclusionCount body ≤ rowWork body := by
            unfold rowWork
            omega
          omega
        have sumBound : excludedTotal.val + checkedExclusionCount row + casesTotal.val + row.cases.val.length ≤ Usize.max := by
          have limit : work.val ≤ Usize.max := by
            simpa only [UScalar.rMax_eq_max, UScalar.max_USize_eq] using UScalar.hrBounds work
          omega
        have exclusionLength : sort_input.exclusion_count row ⦃ out => out.val = checkedExclusionCount row ⦄ := by
          unfold sort_input.exclusion_count
          cases defEq : row.default <;> apply (WP.spec_ok _).mpr <;> simp [checkedExclusionCount, defEq]
        step with exclusionLength as ⟨excluded, measured⟩
        have measuredCount : excluded.val = checkedExclusionCount row := measured
        step with Usize.add_spec (x := excludedTotal) (y := excluded) (by omega)
          as ⟨updatedExcluded, countExcluded⟩
        have casesRoom : casesTotal.val + row.cases.len.val ≤ Usize.max := by
          rw [Vec.len_val]
          change casesTotal.val + row.cases.val.length ≤ Usize.max
          omega
        step with Usize.add_spec (x := casesTotal) (y := row.cases.len) casesRoom
          as ⟨updatedCases, countCases⟩
        step with Vec.push_spec rows row (by omega) as ⟨out, write⟩
        have advanceRoom : cursor.val + (1#usize).val ≤ Usize.max := by
          change cursor.val + 1 ≤ Usize.max
          omega
        step with Usize.add_spec (x := cursor) (y := 1#usize) advanceRoom as ⟨advance, advanced⟩
        have increment : advance.val = cursor.val + 1 := advanced
        have recordedCases : updatedCases.val = casesTotal.val + row.cases.val.length := countCases
        refine ⟨?_, by omega⟩
        change advance.val ≤ source.val.length ∧ valid next ∧
          out.val.map (decodeDeclaration nm) = (source.val.take advance.val).map (planDeclaration nm) ∧
          afterCharge.val + prefixWork (source.val.take advance.val) = work.val ∧
          updatedCases.val + updatedExcluded.val ≤ prefixWork (source.val.take advance.val) ∧
          namesAt next (out.val.map sort_decision.Declaration.name)
        refine ⟨by omega, readyNext, ?_, by simpa [increment] using batch, by rw [increment]; omega, ?_⟩
        · rw [increment, write]
          apply emit_prefix _ _ inside copied
          rw [← read]
          exact decoded
        · simpa only [write, List.map_append, List.map_singleton] using namedNext
  · simpa [Inv, prefixWork] using And.intro live named

/-- The prepared-table checker receives all plan declarations in their original
order. A successful conversion spends exactly the original structural charge. -/
theorem encode_spec {O : Type} {observer : sort_input.InputObserver O} {valid : O → Prop}
    {namesAt : O → List U32 → Prop} (correct : CorrectObserver observer valid namesAt)
    (state : O) (live : valid state) (named : namesAt state []) (nm : Option Nat → Sym)
    (source : Slice PlanDeclaration) (width work : Usize) :
    sort_input.encode observer state source width work ⦃ out =>
      valid out.2.1 ∧
        match out.1 with
        | .Ok input => SortDecision.SortsAt nm input.declarations.deref (source.val.map (planDeclaration nm)) ∧
            out.2.2.val + prefixWork source.val = work.val ∧
            namesAt out.2.1 (input.declarations.val.map sort_decision.Declaration.name)
        | .Err _ => True ⦄ := by
  unfold sort_input.encode
  step with declarations_spec correct state live named nm source width work 0#usize
    as ⟨converted, next, remaining, largest, ready, copied⟩
  cases converted with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, residual_eq, WP.spec_ok, ready]
  | Ok result =>
    obtain ⟨rows, totalCases, totalExclusions⟩ := result
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
    cases Usize.checked_add largest 1#usize with
    | none => exact (WP.spec_ok _).mpr ⟨ready, trivial⟩
    | some _ => exact (WP.spec_ok _).mpr ⟨ready, by simpa [SortDecision.SortsAt, vec_deref] using copied.1, copied.2.1, copied.2.2⟩

end RwLogVerified.Runtime.Sorts.SortInput
