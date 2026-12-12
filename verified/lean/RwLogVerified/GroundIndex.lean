import RwLogVerified.SortCertificate.TreeAutomataNative

/-! Source symbol, declaration, and membership-column projections for the live ground automaton. -/

namespace RwLogVerified.GroundIndex

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate rwlog_certificate.rwlog_sorts

abbrev SymbolRow := tree_automata.SymbolRow
abbrev RawDeclaration := Usize × sort_input.SortDef

def atomAt (rows : List SymbolRow) (symbol : Nat) : Usize :=
  ((rows.find? (fun row => row.symbol.val == symbol)).map (·.destination)).getD 0#usize

def declarationAt (declarations : List RawDeclaration) (label : Nat) : Option Nat :=
  declarations.findIdx? (fun entry => entry.1.val == label)

private theorem atom_append_hit {priorRows : List SymbolRow} {row : SymbolRow}
    (fresh : ∀ old ∈ priorRows, old.symbol ≠ row.symbol) :
    atomAt (priorRows ++ [row]) row.symbol.val = row.destination := by
  have noneAt : (priorRows.find? fun old => old.symbol.val == row.symbol.val) = none := by
    apply List.find?_eq_none.mpr
    intro old present same
    exact fresh old present (UScalar.eq_of_val_eq (beq_iff_eq.mp same))
  simp [atomAt, List.find?_append, noneAt]

private theorem atom_append_miss {priorRows : List SymbolRow} {row : SymbolRow} {symbol : Nat}
    (other : row.symbol.val ≠ symbol) :
    atomAt (priorRows ++ [row]) symbol = atomAt priorRows symbol := by
  simp [atomAt, List.find?_append, beq_eq_false_iff_ne.mpr other]

private theorem atom_fresh {rows : List SymbolRow} {index : Nat}
    (distinct : (rows.map (·.symbol)).Nodup) (inside : index < rows.length) :
    ∀ old ∈ rows.take index, old.symbol ≠ rows[index].symbol := by
  have prior := distinct.sublist (List.take_sublist (index + 1) (rows.map (·.symbol)))
  rw [← List.map_take, List.take_succ_eq_append_getElem inside, List.map_append,
    List.map_singleton, ← List.concat_eq_append, List.nodup_concat] at prior
  intro old member equal
  exact prior.1 (List.mem_map.mpr ⟨old, member, equal⟩)

private theorem declaration_append_hit {priorRows : List RawDeclaration} {row : RawDeclaration}
    (unused : declarationAt priorRows row.1.val = none) :
    declarationAt (priorRows ++ [row]) row.1.val = some priorRows.length := by
  unfold declarationAt at unused ⊢
  simp [unused]

private theorem declaration_append_kept {priorRows : List RawDeclaration} {row : RawDeclaration}
    {label index : Nat} (prior : declarationAt priorRows label = some index) :
    declarationAt (priorRows ++ [row]) label = some index := by
  unfold declarationAt at prior ⊢
  simp [prior]

private theorem declaration_append_miss {priorRows : List RawDeclaration} {row : RawDeclaration}
    {label : Nat} (other : row.1.val ≠ label) :
    declarationAt (priorRows ++ [row]) label = declarationAt priorRows label := by
  simp [declarationAt, beq_eq_false_iff_ne.mpr other]

open alloc.vec (Vec)

private theorem fill_constant {α : Type} (item : α) (count : Usize)
    (body : Vec α × Usize → Result (ControlFlow (Vec α × Usize) (Vec α)))
    (transition : ∀ values index, body (values, index) =
      if index < count then do
        let values ← values.push item
        let index ← index + 1#usize
        .ok (.cont (values, index))
      else .ok (.done values)) :
    loop body (Vec.new α, 0#usize) ⦃ values => values.val = List.replicate count.val item ⦄ := by
  apply loop.spec_decr_nat (fun state : Vec α × Usize => count.val - state.2.val)
    (fun state => state.2.val ≤ count.val ∧ state.1.val = List.replicate state.2.val item)
  · rintro ⟨values, index⟩ ⟨upper, same⟩
    dsimp only at upper same ⊢
    rw [transition]
    split
    · rename_i active
      have inside : index.val < count.val := active
      have room : values.val.length < Usize.max := by
        simp only [same, List.length_replicate]
        scalar_tac
      step with Vec.push_spec values item room as ⟨added, stored⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, moved⟩
      exact ⟨by omega, by rw [stored, same, moved, List.replicate_succ'], by omega⟩
    · rename_i stopped
      have lower : count.val ≤ index.val := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [show index.val = count.val by omega] using same)
  · simp [Vec.new]

private theorem atom_write {atoms : List Usize} {priorRows : List SymbolRow} {row : SymbolRow}
    (checked : ∀ i, i < atoms.length → atoms[i]? = some (atomAt priorRows i))
    (inside : row.symbol.val < atoms.length)
    (fresh : ∀ old ∈ priorRows, old.symbol ≠ row.symbol) :
    ∀ i, i < atoms.length → (atoms.set row.symbol.val row.destination)[i]? =
      some (atomAt (priorRows ++ [row]) i) := by
  intro i below
  by_cases same : i = row.symbol.val
  · subst i
    rw [List.getElem?_set_self inside, atom_append_hit fresh]
  · rw [List.getElem?_set_ne (Ne.symm same), checked i below, atom_append_miss (Ne.symm same)]

def nameAt (names : List (Option Usize)) (i : Nat) : Option (Option Nat) :=
  names[i]?.map (Option.map UScalar.val)

private theorem name_write {names : List (Option Usize)} {priorRows : List RawDeclaration}
    {entry : RawDeclaration} {index : Usize}
    (checked : ∀ i, i < names.length → nameAt names i = some (declarationAt priorRows i))
    (inside : entry.1.val < names.length)
    (unused : declarationAt priorRows entry.1.val = none) (position : index.val = priorRows.length) :
    ∀ i, i < names.length → nameAt (names.set entry.1.val (some index)) i =
      some (declarationAt (priorRows ++ [entry]) i) := by
  intro i below
  by_cases same : i = entry.1.val
  · subst i
    simp [nameAt, List.getElem?_set_self inside, declaration_append_hit unused, position]
  · unfold nameAt
    rw [List.getElem?_set_ne (Ne.symm same), ← nameAt, checked i below,
      declaration_append_miss (Ne.symm same)]

private def AtomIndexAt (count : Nat) (rows : List SymbolRow) (atoms : Vec Usize) : Prop :=
  atoms.val.length = count ∧ ∀ i < count, atoms.val[i]? = some (atomAt rows i)

private theorem atom_index_loop (symbols : Slice SymbolRow) (count : Nat) (atoms : Vec Usize)
    (index : Usize) (distinct : (symbols.val.map (·.symbol)).Nodup)
    (bounded : index.val ≤ symbols.val.length)
    (known : AtomIndexAt count (symbols.val.take index.val) atoms) :
    ground.atom_index_loop1 symbols atoms index ⦃ out => AtomIndexAt count symbols.val out ⦄ := by
  unfold ground.atom_index_loop1
  apply loop.spec_decr_nat (fun state : Vec Usize × Usize => symbols.val.length - state.2.val)
    (fun state => state.2.val ≤ symbols.val.length ∧ AtomIndexAt count (symbols.val.take state.2.val) state.1)
  · rintro ⟨atoms, index⟩ ⟨bounded, known⟩
    dsimp only at bounded known ⊢
    unfold ground.atom_index_loop1.body
    dsimp only
    split
    · rename_i active
      have inside : index.val < symbols.val.length := by scalar_tac
      step with Slice.index_usize_spec symbols index inside as ⟨row, read⟩
      have castAt : lift (UScalar.cast .Usize row.symbol) ⦃ symbol => symbol.val = row.symbol.val ⦄ :=
        (WP.spec_ok _).mpr (U32.cast_Usize_val_eq row.symbol)
      step with castAt as ⟨symbol, code⟩
      have observed : symbols.val.take (index.val + 1) = symbols.val.take index.val ++ [row] := by
        rw [List.take_succ_eq_append_getElem inside, ← read]
      have changed : (if symbol < atoms.len then do
          let (_, write) ← atoms.index_mut_usize symbol
          .ok (write row.destination)
        else .ok atoms) ⦃ out => AtomIndexAt count (symbols.val.take (index.val + 1)) out ⦄ := by
        rw [observed]
        obtain ⟨size, key⟩ := known
        split
        · rename_i within
          have present : symbol.val < atoms.val.length := by scalar_tac
          step with Vec.index_mut_usize_spec atoms symbol present as ⟨_, write, _, writeAt⟩
          rw [writeAt]
          have fresh := atom_fresh distinct inside
          rw [← read] at fresh
          refine ⟨by simp [size], ?_⟩
          intro i below
          rw [Vec.set_val_eq, code]
          exact atom_write (by simpa only [← size] using key) (code ▸ present) fresh i (size.symm ▸ below)
        · rename_i outside
          apply (WP.spec_ok _).mpr
          refine ⟨size, fun i below => ?_⟩
          have lower : count ≤ row.symbol.val := by scalar_tac
          rw [atom_append_miss (by omega)]
          exact key i below
      step with changed as ⟨updated, verified⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, moved⟩
      exact ⟨by omega, by simpa only [moved] using verified, by omega⟩
    · rename_i stopped
      have atEnd : index.val = symbols.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [atEnd] using known)
  · exact ⟨bounded, known⟩

/-- Each checked symbol row overwrites its default destination exactly once. -/
theorem atom_index_exact {symbols : Slice SymbolRow} {count : Usize} {atoms : Vec Usize}
    (distinct : (symbols.val.map (·.symbol)).Nodup)
    (run : ground.atom_index symbols count = .ok atoms) :
    atoms.val.length = count.val ∧ ∀ i < count.val, atoms.val[i]? = some (atomAt symbols.val i) := by
  have fills : ground.atom_index_loop0 count (Vec.new Usize) 0#usize ⦃ out =>
      out.val = List.replicate count.val 0#usize ⦄ :=
    fill_constant 0#usize count (fun (atoms, index) => ground.atom_index_loop0.body count atoms index)
      (by intros; rfl)
  have verified : ground.atom_index symbols count ⦃ out => AtomIndexAt count.val symbols.val out ⦄ := by
    unfold ground.atom_index
    step with fills as ⟨initial, defaults⟩
    apply atom_index_loop symbols count.val initial 0#usize distinct (by simp)
    constructor
    · simp [defaults]
    · intro i inside
      simp [defaults, atomAt, inside]
  rwa [run, WP.spec_ok] at verified

private def DeclarationIndexAt (count : Nat) (rows : List RawDeclaration)
    (names : Vec (Option Usize)) : Prop :=
  names.val.length = count ∧ ∀ i < count, nameAt names.val i = some (declarationAt rows i)

private theorem declaration_index_loop (declarations : Slice RawDeclaration)
    (count : Nat) (names : Vec (Option Usize)) (index : Usize)
    (bounded : index.val ≤ declarations.val.length)
    (known : DeclarationIndexAt count (declarations.val.take index.val) names) :
    ground.declaration_index_loop1 declarations names index ⦃ out =>
      DeclarationIndexAt count declarations.val out ⦄ := by
  unfold ground.declaration_index_loop1
  apply loop.spec_decr_nat (fun state : Vec (Option Usize) × Usize => declarations.val.length - state.2.val)
    (fun state => state.2.val ≤ declarations.val.length ∧
      DeclarationIndexAt count (declarations.val.take state.2.val) state.1)
  · rintro ⟨names, index⟩ ⟨bounded, known⟩
    dsimp only at bounded known ⊢
    unfold ground.declaration_index_loop1.body
    dsimp only
    split
    · have inside : index.val < declarations.val.length := by scalar_tac
      step with Slice.index_usize_spec declarations index inside as ⟨label, defn, read⟩
      have observed : declarations.val.take (index.val + 1) =
          declarations.val.take index.val ++ [(label, defn)] := by
        rw [List.take_succ_eq_append_getElem inside, ← read]
      have changed : (if label < names.len then do
          let old ← names.index_usize label
          if old.isNone then do
            let (_, write) ← names.index_mut_usize label
            .ok (write (some index))
          else .ok names
        else .ok names) ⦃ out => DeclarationIndexAt count (declarations.val.take (index.val + 1)) out ⦄ := by
        rw [observed]
        obtain ⟨size, keys⟩ := known
        split
        · rename_i within
          have present : label.val < names.val.length := by scalar_tac
          have inCount : label.val < count := size ▸ present
          step with Vec.index_usize_spec names label present as ⟨previous, previousAt⟩
          have lookup := keys label.val inCount
          unfold nameAt at lookup
          rw [List.getElem?_eq_getElem present, ← previousAt] at lookup
          cases existing : previous with
          | none =>
            simp only [Option.isNone_none, ↓reduceIte]
            step with Vec.index_mut_usize_spec names label present as ⟨_, write, _, writeAt⟩
            rw [writeAt]
            have unused : declarationAt (declarations.val.take index.val) label.val = none := by
              simpa [existing] using lookup.symm
            have position : index.val = (declarations.val.take index.val).length := by
              simp [List.length_take, Nat.min_eq_left bounded]
            refine ⟨by simp [size], ?_⟩
            intro i below
            rw [Vec.set_val_eq]
            exact name_write (entry := (label, defn)) (by simpa only [← size] using keys)
              present unused position i (size.symm ▸ below)
          | some prior =>
            simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
            apply (WP.spec_ok _).mpr
            refine ⟨size, fun i below => ?_⟩
            by_cases same : i = label.val
            · subst i
              have found : declarationAt (declarations.val.take index.val) label.val = some prior.val := by
                simpa [existing] using lookup.symm
              rw [declaration_append_kept found]
              exact (keys label.val below).trans (congrArg some found)
            · rw [declaration_append_miss (Ne.symm same)]
              exact keys i below
        · rename_i outside
          apply (WP.spec_ok _).mpr
          refine ⟨size, fun i below => ?_⟩
          have lower : count ≤ label.val := by scalar_tac
          rw [declaration_append_miss (by change label.val ≠ i; omega)]
          exact keys i below
      step with changed as ⟨updated, verified⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, moved⟩
      exact ⟨by omega, by simpa only [moved] using verified, by omega⟩
    · have atEnd : index.val = declarations.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [atEnd] using known)
  · exact ⟨bounded, known⟩

/-- Source declaration order is preserved, including repeated sort labels. -/
theorem declaration_index_exact {declarations : Slice RawDeclaration} {count : Usize}
    {names : Vec (Option Usize)} (run : ground.declaration_index declarations count = .ok names) :
    names.val.length = count.val ∧ ∀ i < count.val,
      nameAt names.val i = some (declarationAt declarations.val i) := by
  have fills : ground.declaration_index_loop0 count (Vec.new (Option Usize)) 0#usize ⦃ out =>
      out.val = List.replicate count.val none ⦄ :=
    fill_constant none count (fun (names, index) => ground.declaration_index_loop0.body count names index)
      (by intros; rfl)
  have verified : ground.declaration_index declarations count ⦃ out =>
      DeclarationIndexAt count.val declarations.val out ⦄ := by
    unfold ground.declaration_index
    step with fills as ⟨initial, defaults⟩
    apply declaration_index_loop declarations count.val initial 0#usize (by simp)
    constructor
    · simp [defaults]
    · intro i inside
      simp [defaults, declarationAt, nameAt, inside]
  rwa [run, WP.spec_ok] at verified

abbrev Column := sort_mutual_automata.DeclarationColumn

/-- Moving the member vectors out of the certificate preserves their declaration order. -/
theorem member_columns_exact {columns : Vec Column} {members : Vec (Vec Bool)}
    (run : ground.member_columns columns = .ok members) :
    members.val = columns.val.map (·.member) := by
  have verified : ground.member_columns columns ⦃ out => out.val = columns.val.map (·.member) ⦄ := by
    unfold ground.member_columns ground.member_columns_loop
    apply loop.spec_decr_nat
      (fun state : Vec Column × Vec (Vec Bool) × Usize => columns.val.length - state.2.2.val)
      (fun state => state.1.val.length = columns.val.length ∧ state.2.2.val ≤ columns.val.length ∧
        state.1.val.drop state.2.2.val = columns.val.drop state.2.2.val ∧
        state.2.1.val = (columns.val.take state.2.2.val).map (·.member))
    · rintro ⟨remaining, copied, index⟩ ⟨length, bounded, same, completed⟩
      dsimp only at length bounded same completed ⊢
      simp only [ground.member_columns_loop.body]
      split
      · have inside : index.val < remaining.val.length := by scalar_tac
        have original : index.val < columns.val.length := length ▸ inside
        have agrees : remaining.val[index.val] = columns.val[index.val] := by
          have atHead := congrArg (fun rows : List Column => rows[0]?) same
          simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem inside,
            List.getElem?_eq_getElem original, Option.some.injEq] at atHead
          exact atHead
        rw [Vec.index_mut_slice_index]
        step with Vec.index_mut_usize_spec remaining index inside as ⟨row, write, read, writeAt⟩
        have space : copied.val.length < Usize.max := by
          simp only [completed, List.length_map, List.length_take, Nat.min_eq_left bounded]
          scalar_tac
        step with Vec.push_spec copied row.member space as ⟨extended, pushed⟩
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, moved⟩
        refine ⟨by simp [writeAt, length], by omega, ?_, ?_, by omega⟩
        · rw [writeAt, Vec.set_val_eq, moved, List.drop_set_of_lt (by omega)]
          simpa [List.drop_drop, Nat.add_comm] using congrArg (List.drop 1) same
        · rw [pushed, completed, moved, List.take_succ_eq_append_getElem original,
            List.map_append, List.map_singleton, read, agrees]
      · have stopped : index.val = columns.val.length := by scalar_tac
        exact (WP.spec_ok _).mpr (by simpa [stopped] using completed)
    · simp [Vec.new]
  rwa [run, WP.spec_ok] at verified

end RwLogVerified.GroundIndex
