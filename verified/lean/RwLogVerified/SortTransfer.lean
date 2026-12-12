import RwLogVerified.SourceCertificate

namespace RwLogVerified.SortTransfer

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate SourceCertificate

abbrev NumericCase := Usize × alloc.vec.Vec (Option Usize)
abbrev NumericSort := rwlog_sorts.sort_input.SortDef
abbrev NumericDeclarations := alloc.vec.Vec (Usize × NumericSort)

private def PrefixAt {A B : Type} (raw : List A) (owned : List B) (rel : A → B → Prop) : Prop :=
  ∀ j item, j < owned.length → raw[j]? = some item →
    ∃ copy, owned[j]? = some copy ∧ rel item copy

/-- Each owned entry corresponds to the original entry at the same position. -/
def OrderedAt {A B : Type} (raw : List A) (owned : List B) (rel : A → B → Prop) : Prop :=
  owned.length = raw.length ∧ ∀ (j : Nat) item, raw[j]? = some item →
    ∃ copy, owned[j]? = some copy ∧ rel item copy

def OwnedCaseAt (symbols : Slice String) (raw : RawSortCase) (owned : NumericCase) : Prop :=
  symbols.val[owned.1.val]? = some raw.1 ∧
    OrderedAt raw.2.val owned.2.val (SortArgumentAt symbols)

def OwnedSortAt (symbols : Slice String) (raw : RawSort) (owned : NumericSort) : Prop :=
  OrderedAt raw.cases.val owned.cases.val (OwnedCaseAt symbols) ∧
    match raw.rest, owned.rest with
    | none, none => True
    | some (excluded, child), some (ownedExcluded, ownedChild) =>
      OrderedAt excluded.val ownedExcluded.val (SortExclusionAt symbols) ∧
        SortArgumentAt symbols child ownedChild
    | _, _ => False

def OwnedDeclarationAt (symbols : Slice String) (raw : String × RawSort)
    (row : Usize × NumericSort) : Prop :=
  symbols.val[row.1.val]? = some raw.1 ∧ OwnedSortAt symbols raw.2 row.2

/-- The declaration vector passed to sort admissibility preserves all original
rows and every field read using the accepted symbol table. -/
def OwnedSortsAt (program : RawProgram) (symbols : Slice String) (owned : NumericDeclarations) : Prop :=
  OrderedAt program.sorts.val owned.val (OwnedDeclarationAt symbols)

private def CopyAt {A B : Type} (raw : List A) (rel : A → B → Prop)
    (first limit : Usize) (state : alloc.vec.Vec B × Usize) : Prop :=
  first.val ≤ state.2.val ∧ state.2.val ≤ limit.val ∧
    state.1.val.length = state.2.val - first.val ∧ PrefixAt raw state.1.val rel

private theorem prefix_append {A B : Type} {raw : List A} {past : List B} {rel : A → B → Prop}
    {item : A} {next : B} (previous : PrefixAt raw past rel)
    (position : raw[past.length]? = some item) (exactItem : rel item next) :
    PrefixAt raw (past ++ [next]) rel := by
  intro i rawItem within read
  by_cases earlier : i < past.length
  · obtain ⟨found, stored, agrees⟩ := previous i rawItem earlier read
    exact ⟨found, (List.getElem?_append_left earlier).trans stored, agrees⟩
  · simp only [List.length_append, List.length_singleton] at within
    have last : i = past.length := by omega
    subst i
    have same := Option.some.inj (position.symm.trans read)
    subst rawItem
    exact ⟨next, by simp, exactItem⟩

private theorem complete_copy {A B : Type} {raw : List A} {rel : A → B → Prop}
    {first limit : Usize} {copied : alloc.vec.Vec B} {index : Usize}
    (count : limit.val - first.val = raw.length)
    (known : CopyAt raw rel first limit (copied, index))
    (finished : limit.val ≤ index.val) : OrderedAt raw copied.val rel := by
  obtain ⟨_, upper, length, copiedItems⟩ := known
  have same : index.val = limit.val := Nat.le_antisymm upper finished
  rw [same, count] at length
  refine ⟨length, fun j item read => copiedItems j item ?_ read⟩
  rw [length]
  exact (List.getElem?_eq_some_iff.mp read).choose

private theorem copy_room {A B : Type} {raw : List A} {rel : A → B → Prop}
    {first limit index : Usize} {copied : alloc.vec.Vec B}
    (known : CopyAt raw rel first limit (copied, index)) (active : index < limit) :
    copied.val.length < Usize.max := by
  have count : copied.val.length = index.val - first.val := known.2.2.1
  have running : index.val < limit.val := active
  have maxLimit : limit.val ≤ Usize.max := by scalar_tac
  omega

private theorem after_push {A B : Type} {raw : List A} {rel : A → B → Prop}
    {first limit index progress : Usize} {copied after : alloc.vec.Vec B} {item : A} {next : B}
    (known : CopyAt raw rel first limit (copied, index)) (active : index < limit)
    (read : raw[index.val - first.val]? = some item) (matched : rel item next)
    (appended : after.val = copied.val ++ [next]) (moved : progress.val = index.val + 1) :
    CopyAt raw rel first limit (after, progress) ∧ limit.val - progress.val < limit.val - index.val := by
  obtain ⟨lower, _, length, previous⟩ := known
  change first.val ≤ index.val at lower
  change copied.val.length = index.val - first.val at length
  have running : index.val < limit.val := active
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by omega⟩
  · change first.val ≤ progress.val
    omega
  · change progress.val ≤ limit.val
    omega
  · change after.val.length = progress.val - first.val
    simp only [appended, List.length_append, List.length_singleton]
    omega
  · change PrefixAt raw after.val rel
    rw [appended]
    exact prefix_append previous (length.symm ▸ read) matched

private theorem read_present {A : Type} {values : Slice A} {index : Usize} {item : A}
    (read : values.val[index.val]? = some item) :
    Slice.index_usize values index ⦃ found => found = item ⦄ := by
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  obtain ⟨selected, named⟩ := List.getElem?_eq_some_iff.mp read
  exact WP.spec_mono (Slice.index_usize_spec values index inside) (fun found exactRead =>
    exactRead.trans named)

private theorem current_item {A B : Type} {raw : List A} {values : Slice B}
    {window : source.Window} {rel : A → B → Prop} {index : Usize}
    (windowAt : WindowItems raw values.val window rel) (lower : window.first.val ≤ index.val)
    (inside : index < window.end) :
    ∃ item stored, raw[index.val - window.first.val]? = some item ∧
      values.val[index.val]? = some stored ∧ rel item stored := by
  obtain ⟨⟨_, _, exactLength⟩, each⟩ := windowAt
  have bound : index.val - window.first.val < raw.length := by scalar_tac
  let item := raw[index.val - window.first.val]
  have itemAt : raw[index.val - window.first.val]? = some item := List.getElem?_eq_getElem bound
  obtain ⟨stored, storedAt, matched⟩ := each _ item itemAt
  rw [show window.first.val + (index.val - window.first.val) = index.val by omega] at storedAt
  exact ⟨item, stored, itemAt, storedAt, matched⟩

private theorem copy_window {A B : Type} {raw : List A} {values : Slice B}
    {window : source.Window} {rel : A → B → Prop}
    (checked : WindowItems raw values.val window rel) :
    loop (fun (state : alloc.vec.Vec B × Usize) =>
      if state.2 < window.end then do
        let value ← Slice.index_usize values state.2
        let copied ← state.1.push value
        let next ← state.2 + 1#usize
        Result.ok (.cont (copied, next))
      else Result.ok (.done state.1))
      (alloc.vec.Vec.new B, window.first) ⦃ copied => OrderedAt raw copied.val rel ⦄ := by
  apply loop.spec_decr_nat (fun (state : alloc.vec.Vec B × Usize) => window.end.val - state.2.val)
    (CopyAt raw rel window.first window.end)
  · rintro ⟨copied, index⟩ known
    dsimp only
    split
    · rename_i active
      obtain ⟨item, value, rawRead, storedRead, matched⟩ := current_item checked known.1 active
      refine WP.spec_bind (read_present storedRead) fun stored exactStored => ?_
      subst stored
      step with alloc.vec.Vec.push_spec copied value (copy_room known active) as ⟨after, appended⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨progress, moved⟩
      exact after_push known active rawRead matched appended moved
    · have done : window.end.val ≤ index.val := by scalar_tac
      have complete : OrderedAt raw copied.val rel := complete_copy checked.1.2.2 known done
      rw [WP.spec_ok]
      exact complete
  · exact ⟨le_rfl, checked.1.1, by simp [alloc.vec.Vec.new], by simp [PrefixAt, alloc.vec.Vec.new]⟩

private theorem copy_arguments {tape : source.SourceTape} {case : source.SortCase} {raw : RawSortCase}
    (checked : SortCaseAt tape raw case) :
    gate.sort_arguments tape.arguments case.arguments ⦃ result =>
      ∃ copied, result = some copied ∧ OrderedAt raw.2.val copied.val (SortArgumentAt tape.symbols) ⦄ := by
  unfold gate.sort_arguments gate.sort_arguments_loop gate.sort_arguments_loop.body
  have lower : ¬ case.arguments.first > case.arguments.end := by
    have := checked.2.1.1
    scalar_tac
  have upper : ¬ case.arguments.end > tape.arguments.len := by
    have := checked.2.1.2.1
    scalar_tac
  simp only [lower, upper, ite_false]
  exact WP.spec_bind (copy_window checked.2) fun copied exactCopy =>
    (WP.spec_ok _).mpr ⟨copied, rfl, exactCopy⟩

private theorem copy_exclusions {tape : source.SourceTape} {rest : source.SortDefault} {raw : RawSortDefault}
    (checked : SortDefaultAt tape raw rest) :
    gate.sort_exclusions tape.exclusions rest.excluded ⦃ result =>
      ∃ copied, result = some copied ∧ OrderedAt raw.1.val copied.val (SortExclusionAt tape.symbols) ⦄ := by
  unfold gate.sort_exclusions gate.sort_exclusions_loop gate.sort_exclusions_loop.body
  have lower : ¬ rest.excluded.first > rest.excluded.end := by
    have := checked.1.1.1
    scalar_tac
  have upper : ¬ rest.excluded.end > tape.exclusions.len := by
    have := checked.1.1.2.1
    scalar_tac
  simp only [lower, upper, ite_false]
  exact WP.spec_bind (copy_window checked.1) fun copied exactCopy =>
    (WP.spec_ok _).mpr ⟨copied, rfl, exactCopy⟩


private theorem copy_cases {tape : source.SourceTape} {raw : RawSort} {row : source.Sort}
    (checked : SortAt tape raw row) :
    gate.sort_cases tape.cases tape.arguments row.cases ⦃ result =>
      ∃ copied, result = some copied ∧ OrderedAt raw.cases.val copied.val (OwnedCaseAt tape.symbols) ⦄ := by
  unfold gate.sort_cases gate.sort_cases_loop
  have lower : ¬ row.cases.first > row.cases.end := by
    have := checked.1.1.1
    scalar_tac
  have upper : ¬ row.cases.end > tape.cases.len := by
    have := checked.1.1.2.1
    scalar_tac
  simp only [lower, upper, ite_false]
  apply loop.spec_decr_nat (fun (state : alloc.vec.Vec NumericCase × Usize) => row.cases.end.val - state.2.val)
    (CopyAt raw.cases.val (OwnedCaseAt tape.symbols) row.cases.first row.cases.end)
  · rintro ⟨copied, index⟩ known
    unfold gate.sort_cases_loop.body
    dsimp only
    split
    · rename_i active
      obtain ⟨typed, cell, here, stored, matchesCase⟩ := current_item checked.1 known.1 active
      refine WP.spec_bind (read_present stored) fun item found => ?_
      subst item
      refine WP.spec_bind (copy_arguments matchesCase) fun answer valid => ?_
      obtain ⟨children, rfl, childAt⟩ := valid
      step with alloc.vec.Vec.push_spec copied (cell.head, children) (copy_room known active) as ⟨after, appended⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨progress, moved⟩
      exact after_push known active here
        (show OwnedCaseAt tape.symbols typed (cell.head, children) from ⟨matchesCase.1, childAt⟩)
        appended moved
    · have done : row.cases.end.val ≤ index.val := by scalar_tac
      have complete : OrderedAt raw.cases.val copied.val (OwnedCaseAt tape.symbols) :=
        complete_copy checked.1.1.2.2 known done
      rw [WP.spec_ok]
      exact ⟨copied, rfl, complete⟩
  · exact ⟨le_rfl, checked.1.1.1, by simp [alloc.vec.Vec.new], by simp [PrefixAt, alloc.vec.Vec.new]⟩

/-- Transfer of accepted source windows succeeds and gives the owned numeric
declarations that are supplied to the native sort-admissibility checker. -/
theorem sort_declarations_spec {program : RawProgram} {tape : source.SourceTape}
    (checked : SortsAt program tape) :
    gate.sort_declarations tape.sort_names tape.sorts tape.cases tape.arguments tape.exclusions
      ⦃ result => ∃ owned, result = some owned ∧ OwnedSortsAt program tape.symbols owned ⦄ := by
  unfold gate.sort_declarations gate.sort_declarations_loop
  have matching : tape.sort_names.len = tape.sorts.len := by
    have := checked.namesLength
    have := checked.sortsLength
    scalar_tac
  simp [matching]
  apply loop.spec_decr_nat (fun (state : NumericDeclarations × Usize) => tape.sorts.val.length - state.2.val)
    (CopyAt program.sorts.val (OwnedDeclarationAt tape.symbols) 0#usize tape.sorts.len)
  · rintro ⟨copied, index⟩ known
    unfold gate.sort_declarations_loop.body
    dsimp only
    split
    · rename_i active
      have inside : index.val < program.sorts.val.length := by
        have := checked.sortsLength
        scalar_tac
      have present : ∃ row : String × RawSort, program.sorts.val[index.val]? = some row :=
        ⟨_, List.getElem?_eq_getElem inside⟩
      obtain ⟨⟨spelling, typed⟩, here⟩ := present
      obtain ⟨id, row, named, spelled, rowRead, selected⟩ :=
        checked.declaration index.val spelling typed here
      refine WP.spec_bind (read_present rowRead) fun native readNative => ?_
      subst native
      refine WP.spec_bind (copy_cases selected) fun answer exactCases => ?_
      obtain ⟨cases, rfl, casesAt⟩ := exactCases
      have readHere : program.sorts.val[index.val - (0#usize).val]? = some (spelling, typed) := by
        simpa only [show (0#usize).val = 0 from rfl, Nat.sub_zero] using here
      cases nativeRest : row.rest with
      | none =>
        dsimp only
        let body : NumericSort := ⟨cases, none⟩
        have exactBody : OwnedSortAt tape.symbols typed body := by
          refine ⟨casesAt, ?_⟩
          have structRest := selected.2
          rw [nativeRest] at structRest
          cases sourceRest : typed.rest with
          | none => simp [body]
          | some default => simp [sourceRest] at structRest
        step with read_present named as ⟨readID, sameID⟩
        subst readID
        step with alloc.vec.Vec.push_spec copied (id, body) (copy_room known active) as ⟨after, appended⟩
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨progress, moved⟩
        simpa only [Slice.len_val] using after_push known active readHere
          (show OwnedDeclarationAt tape.symbols (spelling, typed) (id, body) from ⟨spelled, exactBody⟩)
          appended moved
      | some rest =>
        have structRest := selected.2
        rw [nativeRest] at structRest
        cases sourceRest : typed.rest with
        | none => simp [sourceRest] at structRest
        | some original =>
          have exactRest : SortDefaultAt tape original rest := by simpa only [sourceRest] using structRest
          refine WP.spec_bind (copy_exclusions exactRest) fun outcome excludes => ?_
          obtain ⟨excluded, rfl, exactExcludes⟩ := excludes
          dsimp only
          let body : NumericSort := ⟨cases, some (excluded, rest.argument)⟩
          have exactBody : OwnedSortAt tape.symbols typed body := by
            refine ⟨casesAt, ?_⟩
            cases original
            simpa only [sourceRest, body] using And.intro exactExcludes exactRest.2
          step with read_present named as ⟨readID, sameID⟩
          subst readID
          step with alloc.vec.Vec.push_spec copied (id, body) (copy_room known active) as ⟨after, appended⟩
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨progress, moved⟩
          simpa only [Slice.len_val] using after_push known active readHere
            (show OwnedDeclarationAt tape.symbols (spelling, typed) (id, body) from ⟨spelled, exactBody⟩)
            appended moved
    · have done : tape.sorts.len.val ≤ index.val := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨copied, rfl,
        complete_copy (by simp [checked.sortsLength]) known done⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, by simp [alloc.vec.Vec.new], by simp [PrefixAt, alloc.vec.Vec.new]⟩

theorem sort_declarations_sound {program : RawProgram} {tape : source.SourceTape} {owned : NumericDeclarations}
    (checked : SortsAt program tape)
    (transferred : gate.sort_declarations tape.sort_names tape.sorts tape.cases tape.arguments tape.exclusions =
      .ok (some owned)) :
    OwnedSortsAt program tape.symbols owned := by
  have result := sort_declarations_spec checked
  rw [transferred, WP.spec_ok] at result
  obtain ⟨rows, same, contents⟩ := result
  cases Option.some.inj same
  exact contents

end RwLogVerified.SortTransfer
