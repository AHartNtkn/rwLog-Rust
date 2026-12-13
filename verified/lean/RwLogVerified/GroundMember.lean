import RwLogVerified.GroundIndex
import RwLogVerified.SortCertificate.SortRegularAutomata
import RwLogVerified.StorageRead

/-! A decision from the live ground cache agrees with source sort membership. -/

namespace RwLogVerified.GroundMember

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Sorts
open SortMutualAutomata (Decl Candidate TableOf decoded ColumnFlag admittance_at)
open SortRegularAutomata (TableChecks CommonColumn)
open SortDecision (SortsAt symbol decodeDeclaration)
open StorageRead (read_vec)

private theorem missing_sort {encoded : Slice Decl} {nm : Option Nat → Sym} {S : Sorts}
    {id : Nat} {label : Sym} {value : GTerm}
    (sortsAt : SortsAt nm encoded S) (injective : Function.Injective nm)
    (spelled : nm (some id) = label)
    (absent : encoded.val.findIdx? (fun row => row.name.val == id) = none) :
    ¬ S.Mem label value := by
  have noDeclaration : S.lookup label = none := by
    rw [← sortsAt, List.lookup_eq_none_iff]
    intro row read
    apply bne_iff_ne.mpr
    intro equal
    obtain ⟨original, included, rfl⟩ := List.mem_map.mp read
    have sameName : original.name.val = id := by
      apply Option.some.inj (injective _)
      exact equal.symm.trans spelled.symm
    simpa [sameName] using List.findIdx?_eq_none_iff.mp absent original included
  intro belongs
  cases belongs with
  | case found _ _ _ => rw [noDeclaration] at found; cases found
  | rest found _ _ _ _ _ => rw [noDeclaration] at found; cases found

private theorem select_declaration {encoded : Slice Decl} {id : Nat} {column : Usize}
    (found : encoded.val.findIdx? (fun row => row.name.val == id) = some column.val) :
    ∃ code : U32, code.val = id ∧ column.val < encoded.val.length ∧
      SortAutomataNative.FirstAt encoded.val (fun row => row.name = code) column := by
  obtain ⟨inside, same, earlier⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  let code := (encoded.val[column.val]'inside).name
  refine ⟨code, beq_iff_eq.mp same, inside, ⟨inside.le, ?_, fun _ => rfl⟩⟩
  intro row member duplicate
  obtain ⟨index, below, read⟩ := List.getElem_of_mem member
  have previous : index < column.val := below.trans_le (List.length_take_le _ _)
  apply earlier index previous
  rw [List.getElem_take] at read
  rw [read, duplicate]
  exact same

/-- The native name lookup uses the first source declaration at that spelling.
A missing name denotes an empty sort. -/
theorem sort_column_exact {encoded : Slice Decl} {nm : Option Nat → Sym} {S : Sorts}
    {rawDeclarations : Slice GroundIndex.RawDeclaration} {automaton : ground.Automaton}
    {sortId : Usize} {label : Sym} {selection : Option Usize}
    (sortsAt : SortsAt nm encoded S) (injective : Function.Injective nm)
    (declarationOrder : encoded.val.map (fun row => row.name.val) =
      rawDeclarations.val.map (fun row => row.1.val))
    (indexed : GroundIndex.nameAt automaton.names.val sortId.val =
      some (GroundIndex.declarationAt rawDeclarations.val sortId.val))
    (spelled : nm (some sortId.val) = label)
    (run : ground.sort_column automaton sortId = .ok selection) :
    match selection with
    | none => ∀ value, ¬ S.Mem label value
    | some column => ∃ code : U32, code.val = sortId.val ∧ column.val < encoded.val.length ∧
      SortAutomataNative.FirstAt encoded.val (fun row => row.name = code) column ∧
      symbol nm code = label := by
  have sameDeclaration : encoded.val.findIdx? (fun row => row.name.val == sortId.val) =
      GroundIndex.declarationAt rawDeclarations.val sortId.val := by
    simpa only [GroundIndex.declarationAt, List.findIdx?_map, Function.comp_def] using
      congrArg (List.findIdx? (fun code : Nat => code == sortId.val)) declarationOrder
  simp only [ground.sort_column, read_vec, bind_ok] at run
  cases selected : automaton.names.val[sortId.val]? with
  | none => simp [GroundIndex.nameAt, selected] at indexed
  | some cached =>
    rw [selected] at run
    have agrees : cached = selection := Result.ok_injective run
    subst selection
    cases cached with
    | none =>
      have missing : encoded.val.findIdx? (fun row => row.name.val == sortId.val) = none := by
        simpa only [sameDeclaration, GroundIndex.nameAt, selected, Option.map_some, Option.map_none,
          Option.some.injEq] using indexed.symm
      intro value
      exact missing_sort sortsAt injective spelled missing
    | some column =>
      have found : encoded.val.findIdx? (fun row => row.name.val == sortId.val) = some column.val := by
        simpa only [sameDeclaration, GroundIndex.nameAt, selected, Option.map_some,
          Option.some.injEq] using indexed.symm
      obtain ⟨code, codeAt, inside, first⟩ := select_declaration found
      exact ⟨code, codeAt, inside, first, by simp [symbol, codeAt, spelled]⟩

theorem source_state_at {automaton : ground.Automaton} {argument state : Usize}
    (run : ground.source_state automaton argument = .ok (some state)) :
    automaton.states.val[argument.val]? = some (some state) := by
  simp only [ground.source_state, read_vec, bind_ok] at run
  cases stored : automaton.states.val[argument.val]? <;> simp_all

/-- The exact checked declaration column decides membership for the
automaton's state on the given ground value. -/
theorem column_member_exact {encoded : Slice Decl} {candidate : Candidate} {common : List CommonColumn}
    {anchor : U32} {limit largest : Nat} {nm : Option Nat → Sym} {S : Sorts}
    {automaton : ground.Automaton} {column state : Usize} {code : U32}
    {label : Sym} {value : GTerm} {answer : Bool}
    (checked : TableChecks encoded.val candidate common anchor limit largest)
    (sortsAt : SortsAt nm encoded S) (injective : Function.Injective nm)
    (members : automaton.members.val = candidate.columns.val.map (·.member))
    (first : SortAutomataNative.FirstAt encoded.val (fun row => row.name = code) column)
    (labelAt : symbol nm code = label)
    (actualState : state.val = ((TreeAutomataNative.model nm (TableOf candidate) checked.valid).run value).val)
    (run : ground.column_member automaton column state = .ok (some answer)) :
    answer = true ↔ S.Mem label value := by
  simp only [ground.column_member, read_vec, bind_ok] at run
  cases stored : automaton.members.val[column.val]? with
  | none => simp [stored] at run
  | some bits =>
    rw [stored] at run
    have bitAt : bits.val[state.val]? = some answer := by
      cases flag : bits.val[state.val]? with
      | none => simp [flag] at run
      | some known => simpa [flag] using run
    rw [members, List.getElem?_map] at stored
    obtain ⟨original, originalAt, bitsAt⟩ := Option.map_eq_some_iff.mp stored
    have flagAt : answer = true ↔ ColumnFlag candidate.columns.val column.val state.val := by
      simp [ColumnFlag, originalAt, bitsAt, bitAt]
    let model := TreeAutomataNative.model nm (TableOf candidate) checked.valid
    have inside : (model.run value).val < candidate.shapes.val.length :=
      checked.width.symm ▸ (model.run value).isLt
    have interpreted := SortRegularAutomata.admits_exact injective encoded candidate common
      checked.columnsWidth checked.columns code value inside
      (SortRegularAutomata.encoded_run injective encoded candidate common checked value)
    have decodedAt : decoded nm encoded.val = S := sortsAt
    rw [admittance_at first, ← actualState, labelAt, decodedAt] at interpreted
    exact flagAt.trans interpreted

end RwLogVerified.GroundMember
