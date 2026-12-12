import RwlogValidationSource.Funs
import RwLog.Optimized.Validation
import Mathlib.Data.List.Basic

/-! The concrete string index and the actual validation wrapper on the public start path. -/

open Aeneas Aeneas.Std Result rwlog_validation_source

namespace RwLogVerified.NativeValidationEntry

set_option allowUnsafeReducibility true in
attribute [local reducible] Str

abbrev Names := validation.SourceNames
abbrev RawExpr := rwlog_native_graph.source.Expr
abbrev RawProgram := rwlog_native_graph.source.SourceProgram
abbrev RawVerdict := core.result.Result Unit rwlog_graph.source_structure.StructureError
abbrev Verdict := core.result.Result Unit rwlog.validation.ValidationError
abbrev index := validation.SourceNames.Insts.Rwlog_graphSource_structureDefinitionNames

/-- The bytes read by the Rust string equality inside the concrete set operations. -/
def nameBytes (spelling : String) : List U8 :=
  spelling.toByteArray.toList.map (fun x => U8.ofNatCore x.toNat x.toNat_lt_size)

private theorem byteArray_toList_loop (array : ByteArray) (position : Nat) (acc : List UInt8) :
    ByteArray.toList.loop array position acc = acc.reverse ++ array.data.toList.drop position := by
  rw [ByteArray.toList.loop]
  split
  · rename_i inside
    have listInside : position < array.data.toList.length := by simpa using inside
    rw [byteArray_toList_loop, List.drop_eq_getElem_cons listInside]
    simp [List.reverse_cons, List.append_assoc, ByteArray.get!, inside]
  · rename_i outside
    have ended : array.data.toList.length ≤ position := by simpa using Nat.not_lt.mp outside
    simp [List.drop_eq_nil_of_le ended]
termination_by array.size - position

decreasing_by omega

private theorem byteArray_toList (array : ByteArray) : array.toList = array.data.toList := by
  simpa [ByteArray.toList] using byteArray_toList_loop array 0 []

private theorem nameBytes_injective : Function.Injective nameBytes := by
  have byte : Function.Injective (fun x : UInt8 => U8.ofNatCore x.toNat x.toNat_lt_size) := by
    intro a b eq
    apply UInt8.toNat_inj.mp
    simpa only [U8.ofNatCore_val_eq] using congrArg (fun x : U8 => x.val) eq
  intro left right same
  apply String.toByteArray_inj.mp
  have lists := List.map_injective_iff.mpr byte same
  simpa [ByteArray.ext_iff, byteArray_toList] using lists

private theorem as_str_spec (spelling : String) (fits : (nameBytes spelling).length ≤ Usize.max) :
    rwlog_validation_source.alloc.string.String.as_str spelling ⦃ view => view.val = nameBytes spelling ⦄ := by
  unfold rwlog_validation_source.alloc.string.String.as_str native_storage.Model.textView
  have fitsBytes : spelling.toByteArray.toList.length ≤ Usize.max := by simpa [nameBytes] using fits
  simp only [nameBytes, List.length_map, dite_eq_left fitsBytes]
  exact (WP.spec_ok _).mpr (Slice.from_val ..)

private theorem lookup_bytes (items : List Str) (query : Str) :
    StdStorage.lookup (Shared0T.Insts.CoreBorrowBorrow Str) Str.Insts.CoreCmpEq query
      (items.map fun item => (item, ())) =
      .ok (if items.any (fun stored => query.val == stored.val) then some () else none) := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    have borrow : Shared0T.Insts.CoreBorrowBorrow.borrow head = .ok head := rfl
    have eq (other : Str) : Str.Insts.CoreCmpPartialEqStr.eq query other = .ok (query.val == other.val) := rfl
    simp only [List.map_cons, StdStorage.lookup, borrow, eq, bind_ok, List.any_cons, ih]
    by_cases same : (query.val == head.val) = true
    · simp [same]
    · have no : (query.val == head.val) = false := Bool.eq_false_iff.mpr same
      simp [no]

private theorem insert_bytes (items : List Str) (query : Str) :
    StdStorage.insertUnique (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq) query items =
      .ok (if items.any (fun stored => query.val == stored.val)
        then (false, items) else (true, items ++ [query])) := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    have eq : core.cmp.impls.PartialEqShared.eq Str.Insts.CoreCmpPartialEqStr query head =
        .ok (query.val == head.val) := rfl
    simp only [StdStorage.insertUnique, eq, bind_ok, List.any_cons, ih]
    by_cases same : (query.val == head.val) = true
    · simp [same]
    · have no : (query.val == head.val) = false := Bool.eq_false_iff.mpr same
      by_cases further : tail.any (fun stored => query.val == stored.val) = true
      · simp [no, further]
      · have none : tail.any (fun stored => query.val == stored.val) = false := Bool.eq_false_iff.mpr further
        simp [no, none]

/-- Logical contents of the exact runtime index, preserving UTF-8 spelling and the
    insertion order of distinct function names. -/
def Represents (state : Names) (names : List String) : Prop :=
  state.map Slice.val = names.map nameBytes

private theorem any_eq_contains (state : List (Slice U8)) (names : List String) (query : Slice U8)
    (spelling : String) (known : Represents state names) (same : query.val = nameBytes spelling) :
    state.any (fun stored => query.val == stored.val) = names.contains spelling := by
  calc
    _ = (state.map Slice.val).any (fun stored => query.val == stored) := by simp [List.any_map, Function.comp_def]
    _ = _ := by
      rw [known]
      simp only [List.any_map, Function.comp_def, same, List.contains_eq_any_beq]
      apply List.any_congr rfl
      intro other
      simp [nameBytes_injective.eq_iff]

/-- Exact membership in the live borrowed-spelling set. -/
theorem names_contains_spec (state : Names) (names : List String) (spelling : String)
    (known : Represents state names) (fits : (nameBytes spelling).length ≤ Usize.max) :
    index.contains state spelling ⦃ present => present = names.contains spelling ⦄ := by
  unfold index validation.SourceNames.Insts.Rwlog_graphSource_structureDefinitionNames
    validation.SourceNames.Insts.Rwlog_graphSource_structureDefinitionNames.contains
  dsimp only
  step with as_str_spec spelling fits as ⟨query, same⟩
  unfold rwlog_validation_source.std.collections.hash.set.HashSet.contains
  rw [lookup_bytes state query, any_eq_contains state names query spelling known same]
  cases names.contains spelling <;> simp [WP.spec_ok]

/-- The live insert compares exact spellings and changes the contents only for a fresh spelling. -/
theorem names_insert_spec (state : Names) (names : List String) (spelling : String)
    (known : Represents state names) (fits : (nameBytes spelling).length ≤ Usize.max) :
    index.insert state spelling ⦃ out =>
      (out.1 = true ↔ spelling ∉ names) ∧
      (out.1 = true → Represents out.2 (names ++ [spelling])) ⦄ := by
  unfold index validation.SourceNames.Insts.Rwlog_graphSource_structureDefinitionNames
    validation.SourceNames.Insts.Rwlog_graphSource_structureDefinitionNames.insert
  dsimp only
  step with as_str_spec spelling fits as ⟨query, same⟩
  unfold rwlog_validation_source.std.collections.hash.set.HashSet.insert
    _root_.std.collections.hash.set.HashSet.insert
  rw [insert_bytes state query, any_eq_contains state names query spelling known same]
  cases present : names.contains spelling with
  | false =>
    have absent : spelling ∉ names := by
      intro member
      have yes : names.contains spelling = true := List.contains_iff_mem.mpr member
      rw [present] at yes
      cases yes
    simp only [Bool.false_eq_true, ite_false, bind_ok]
    apply (WP.spec_ok _).mpr
    constructor
    · simp [absent]
    · intro _
      unfold Represents at known ⊢
      rw [List.map_append, List.map_append, known]
      exact congrArg (fun payload => List.map nameBytes names ++ [payload]) same
  | true =>
    have member : spelling ∈ names := List.contains_iff_mem.mp present
    simp [member]

/-- The emitted definition scan rejects exactly duplicate names and retains every
    spelling on success. A failure carries the duplicate as read from the source. -/
theorem check_names_spec (defs : Slice (String × RawExpr))
    (fits : ∀ row ∈ defs.val, (nameBytes row.1).length ≤ Usize.max) :
    rwlog_graph.source_structure.check_names index defs [] ⦃ out =>
      match out.1 with
      | .Ok () => (defs.val.map Prod.fst).Nodup ∧ Represents out.2 (defs.val.map Prod.fst)
      | .Err issue => ∃ spelling, issue = .DuplicateDefinition spelling ∧
          spelling ∈ defs.val.map Prod.fst ∧ ¬(defs.val.map Prod.fst).Nodup ⦄ := by
  unfold rwlog_graph.source_structure.check_names rwlog_graph.source_structure.check_names_loop
  apply loop.spec_decr_nat (fun p : Names × Usize => defs.val.length - p.2.val)
    (fun p => p.2.val ≤ defs.val.length ∧ ((defs.val.take p.2.val).map Prod.fst).Nodup ∧
      Represents p.1 ((defs.val.take p.2.val).map Prod.fst))
  · rintro ⟨names, cursor⟩ ⟨range, distinct, known⟩
    unfold rwlog_graph.source_structure.check_names_loop.body
    dsimp only
    split
    · have last : cursor.val = defs.val.length := by scalar_tac
      simpa [WP.spec_ok, last] using And.intro distinct known
    · have inside : cursor.val < defs.val.length := by scalar_tac
      step with Slice.index_usize_spec defs cursor inside as ⟨spelling, body, read⟩
      have rowMember : (spelling, body) ∈ defs.val := read ▸ List.getElem_mem inside
      have nextNames : (defs.val.take (cursor.val + 1)).map Prod.fst =
          (defs.val.take cursor.val).map Prod.fst ++ [spelling] := by
        rw [List.take_succ_eq_append_getElem inside, ← read, List.map_append]
        rfl
      step with names_insert_spec names ((defs.val.take cursor.val).map Prod.fst) spelling
        known (fits (spelling, body) rowMember) as ⟨inserted, after, fresh, updated⟩
      split
      · rename_i success
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, added⟩
        have increment : next.val = cursor.val + 1 := added
        have nextDistinct : ((defs.val.take next.val).map Prod.fst).Nodup := by
          rw [increment, nextNames, ← List.concat_eq_append]
          exact (List.nodup_concat _ _).mpr ⟨fresh.mp success, distinct⟩
        refine ⟨by omega, nextDistinct, ?_, by omega⟩
        rw [increment, nextNames]
        exact updated success
      · rename_i failure
        have duplicate : ¬ (defs.val.map Prod.fst).Nodup := by
          intro allDistinct
          have prefixDistinct := ((List.take_sublist (cursor.val + 1) defs.val).map Prod.fst).nodup allDistinct
          rw [nextNames, ← List.concat_eq_append, List.nodup_concat] at prefixDistinct
          exact failure (fresh.mpr prefixDistinct.1)
        exact (WP.spec_ok _).mpr ⟨spelling, rfl, List.mem_map_of_mem rowMember, duplicate⟩
  · exact ⟨by simp, by simp, rfl⟩

/-- Structural rejection is preserved by the actual public validation wrapper. -/
def reject : rwlog_graph.source_structure.StructureError → rwlog.validation.ValidationError
  | .DuplicateDefinition spelling => .DuplicateDefinition spelling
  | .UndefinedCall spelling => .UndefinedCall spelling
  | .NonFirstOrderSpan => .NonFirstOrderSpan

def verdict : RawVerdict → Verdict
  | .Ok () => .Ok ()
  | .Err issue => .Err (reject issue)

/-- The real entry point starts its actual scanner on the original canonical syntax
    and with an empty borrowed-spelling set, and preserves the exact result. -/
theorem validate_structure_result (program : RawProgram) (query : RawExpr)
    (result : RawVerdict) (observed : Names)
    (scan : rwlog_graph.source_structure.check index
      (alloc.vec.Vec.deref program.defs) query [] = .ok (result, observed)) :
    validation.validate_structure program query = .ok (verdict result) := by
  unfold validation.validate_structure validation.validate_structure_on
  unfold index at scan
  cases result with
  | Ok value => cases value; simp [scan, verdict, std.collections.hash.set.HashSetTRandomStateGlobal.new]
  | Err issue => cases issue <;> simp [scan, verdict, reject,
      std.collections.hash.set.HashSetTRandomStateGlobal.new, alloc.string.String.Insts.CoreCloneClone.clone]

/-- A duplicate in the actual program reaches public validation as a duplicate
    definition error, before traversing either the query or the bodies. -/
theorem validate_structure_rejects_duplicate (program : RawProgram) (query : RawExpr)
    (fits : ∀ row ∈ program.defs.val, (nameBytes row.1).length ≤ Usize.max)
    (duplicate : ¬(program.defs.val.map Prod.fst).Nodup) :
    validation.validate_structure program query ⦃ result => ∃ spelling,
      result = .Err (.DuplicateDefinition spelling) ∧ spelling ∈ program.defs.val.map Prod.fst ⦄ := by
  have contents : (alloc.vec.Vec.deref program.defs).val = program.defs.val := Slice.from_val ..
  have fitsSlice : ∀ row ∈ (alloc.vec.Vec.deref program.defs).val,
      (nameBytes row.1).length ≤ Usize.max := by simpa only [contents] using fits
  have scan : rwlog_graph.source_structure.check index
      (alloc.vec.Vec.deref program.defs) query [] ⦃ (result, _) => ∃ spelling,
        result = .Err (.DuplicateDefinition spelling) ∧ spelling ∈ program.defs.val.map Prod.fst ⦄ := by
    unfold rwlog_graph.source_structure.check
    step with check_names_spec (alloc.vec.Vec.deref program.defs) fitsSlice as ⟨result, after⟩
    rename_i exactNames
    cases result with
    | Ok finished =>
      cases finished
      exact (duplicate (contents ▸ exactNames.1)).elim
    | Err issue =>
      obtain ⟨spelling, rfl, member, _⟩ := exactNames
      dsimp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      simp only [bind_ok, bind_tc_ok, WP.spec_ok]
      exact ⟨spelling, rfl, contents ▸ member⟩
  have on : validation.validate_structure_on index
      (alloc.vec.Vec.deref program.defs) query [] ⦃ (result, _) => ∃ spelling,
        result = .Err (.DuplicateDefinition spelling) ∧ spelling ∈ program.defs.val.map Prod.fst ⦄ := by
    unfold validation.validate_structure_on
    step with scan as ⟨result, after, spelling⟩
    rename_i same member
    subst result
    simpa [alloc.string.String.Insts.CoreCloneClone.clone] using
      (show ∃ key, (core.result.Result.Err (.DuplicateDefinition spelling) : Verdict) =
          .Err (.DuplicateDefinition key) ∧ key ∈ program.defs.val.map Prod.fst from
        ⟨spelling, rfl, member⟩)
  unfold validation.validate_structure
  have empty : std.collections.hash.set.HashSetTRandomStateGlobal.new Str ⦃ names => names = ([] : Names) ⦄ := by
    simp [std.collections.hash.set.HashSetTRandomStateGlobal.new]
  step with empty as ⟨names, noNames⟩
  rw [noNames]
  step with on as ⟨result, after, spelling, same, member⟩
  exact ⟨spelling, same, member⟩

/-- Transfer a checked specification of the actual native scanner to the executed start boundary. -/
theorem validate_structure_spec_of_scan (program : RawProgram) (query : RawExpr) (wellFormed : Prop)
    (scan : rwlog_graph.source_structure.check index
      (alloc.vec.Vec.deref program.defs) query [] ⦃ (result, _) =>
        result = .Ok () ↔ wellFormed ⦄) :
    validation.validate_structure program query ⦃ result => result = .Ok () ↔ wellFormed ⦄ := by
  have on : validation.validate_structure_on index
      (alloc.vec.Vec.deref program.defs) query [] ⦃ (result, _) =>
        result = .Ok () ↔ wellFormed ⦄ := by
    unfold validation.validate_structure_on
    step with scan as ⟨result, after, exactResult⟩
    cases result with
    | Ok value => cases value; simpa [WP.spec_ok] using exactResult
    | Err reason =>
      cases reason <;> simpa [alloc.string.String.Insts.CoreCloneClone.clone] using exactResult
  unfold validation.validate_structure
  have empty : std.collections.hash.set.HashSetTRandomStateGlobal.new Str ⦃ names => names = ([] : Names) ⦄ := by
    simp [std.collections.hash.set.HashSetTRandomStateGlobal.new]
  step with empty as ⟨names, noNames⟩
  rw [noNames]
  step with on as ⟨result, after, exactResult⟩
  exact exactResult


end RwLogVerified.NativeValidationEntry
