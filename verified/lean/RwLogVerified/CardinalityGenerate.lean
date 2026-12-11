import RwLogVerified.TreeCardinalityNative
import RwLogVerified.SortRegularAutomata

/-!
# Constructing native tree-cardinality certificates

The finite sweeps inspect the checked application table. The final checker
certifies the generated evidence before a grade is reported to callers.
-/

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_core alloc.vec

namespace RwLogVerified.CardinalityGenerate

open TreeAutomataNative (Machine SymbolRow Valid model)
open TreeCardinalityNative (Witness NativeGrade NativeProduction GradesAt decodeGrade maskedLanguage)
open RwLog.Optimized.TreeAutomata.CardinalityCertificate (GradeAt)

variable {nm : Option Nat → Sym}

private theorem position_loop_total (states : Slice Usize) (target index : Usize)
    (hi : index.val ≤ states.val.length) :
    tree_cardinality_synth.position_loop states target index ⦃ out => out.val ≤ states.val.length ⦄ := by
  unfold tree_cardinality_synth.position_loop
  apply loop.spec_decr_nat (fun i : Usize => states.val.length - i.val)
    (fun i => i.val ≤ states.val.length)
  · intro index hi
    unfold tree_cardinality_synth.position_loop.body
    dsimp only
    split
    · have hidx : index.val < states.val.length := by scalar_tac
      step with Slice.index_usize_spec states index hidx as ⟨state, hstate⟩
      split
      · exact (WP.spec_ok _).mpr hi
      · step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        exact ⟨by omega, by omega⟩
    · exact (WP.spec_ok _).mpr hi
  · exact hi

private theorem position_total (states : Slice Usize) (target : Usize) :
    tree_cardinality_synth.position states target ⦃ out => out.val ≤ states.val.length ⦄ := by
  unfold tree_cardinality_synth.position
  exact position_loop_total states target 0#usize (by simp)

private theorem initial_loop_spec (states : Slice Usize) (origins : Slice NativeProduction)
    (width : Usize) (rows : Vec Witness) (state : Usize)
    (hsize : rows.val.length = state.val) (hstate : state.val ≤ width.val) :
    tree_cardinality_synth.initial_loop states origins width rows state ⦃ out => out.val.length = width.val ⦄ := by
  unfold tree_cardinality_synth.initial_loop
  apply loop.spec_decr_nat (fun args : Vec Witness × Usize => width.val - args.2.val)
    (fun args => args.1.val.length = args.2.val ∧ args.2.val ≤ width.val)
  · rintro ⟨rows, state⟩ ⟨hsize, hstate⟩
    unfold tree_cardinality_synth.initial_loop.body
    dsimp only at hsize hstate ⊢
    split
    · have hi : state.val < width.val := by scalar_tac
      step with position_total states state as ⟨rank, hrank⟩
      have hspace : rows.val.length < Usize.max := by scalar_tac
      split
      · have hb : rank.val < origins.val.length := by scalar_tac
        step with Slice.index_usize_spec origins rank hb as ⟨origin, horigin⟩
        step with Vec.push_spec rows _ hspace as ⟨out, hout⟩
        step with Usize.add_spec (x := state) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        rw [hout, List.length_append, List.length_singleton]
        exact ⟨by omega, by omega, by omega⟩
      · simp only [tree_cardinality_synth.empty, bind_ok]
        step with Vec.push_spec rows _ hspace as ⟨out, hout⟩
        step with Usize.add_spec (x := state) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        rw [hout, List.length_append, List.length_singleton]
        exact ⟨by omega, by omega, by omega⟩
    · have he : state.val = width.val := by scalar_tac
      exact (WP.spec_ok _).mpr (hsize.trans he)
  · exact ⟨hsize, hstate⟩

private theorem initial_spec (states : Slice Usize) (origins : Slice NativeProduction) (width : Usize) :
    tree_cardinality_synth.initial states origins width ⦃ out => out.val.length = width.val ⦄ := by
  unfold tree_cardinality_synth.initial
  exact initial_loop_spec states origins width (Vec.new Witness) 0#usize (by simp [Vec.new]) (by simp)

private theorem another_symbol_loop_total (symbols : Slice SymbolRow) (state : Usize) (origin : NativeProduction)
    (index : Usize) (hi : index.val ≤ symbols.val.length) :
    tree_cardinality_synth.another_symbol_loop symbols state origin index ⦃ _ => True ⦄ := by
  unfold tree_cardinality_synth.another_symbol_loop
  apply loop.spec_decr_nat (fun i : Usize => symbols.val.length - i.val)
    (fun i => i.val ≤ symbols.val.length)
  · intro index hi
    unfold tree_cardinality_synth.another_symbol_loop.body
    dsimp only
    split
    · have hb : index.val < symbols.val.length := by scalar_tac
      step with Slice.index_usize_spec symbols index hb as ⟨row, hrow⟩
      split
      · step with TreeCardinalityNative.same_spec origin (.Tracked index) as ⟨equal, heq⟩
        split
        · step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          exact ⟨by omega, by omega⟩
        · exact (WP.spec_ok _).mpr trivial
      · step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        exact ⟨by omega, by omega⟩
    · exact (WP.spec_ok _).mpr trivial
  · exact hi

private theorem another_symbol_total (symbols : Slice SymbolRow) (state : Usize) (origin : NativeProduction) :
    tree_cardinality_synth.another_symbol symbols state origin ⦃ _ => True ⦄ := by
  unfold tree_cardinality_synth.another_symbol
  exact another_symbol_loop_total symbols state origin 0#usize (by simp)

private theorem max_rank_total (left right : Usize) :
    tree_cardinality_synth.max_rank left right ⦃ out => out.val = max left.val right.val ⦄ := by
  unfold tree_cardinality_synth.max_rank
  split
  · have h : right.val ≤ left.val := by scalar_tac
    exact (WP.spec_ok _).mpr (max_eq_left h).symm
  · have h : left.val ≤ right.val := by scalar_tac
    exact (WP.spec_ok _).mpr (max_eq_right h).symm

private theorem evidence_grade_total (evidence : tree_cardinality.Evidence) :
    tree_cardinality_synth.evidence_grade evidence ⦃ _ => True ⦄ := by
  cases evidence <;> exact (WP.spec_ok _).mpr trivial

private theorem many_total (grade : NativeGrade) : tree_cardinality_synth.many grade ⦃ _ => True ⦄ := by
  cases grade <;> exact (WP.spec_ok _).mpr trivial

private theorem cell_bounds (apps width i : Nat) (hshape : apps = width * width) (hi : i < apps) :
    0 < width ∧ i / width < width ∧ i % width < width := by
  have hpos : 0 < width := by
    by_contra hn
    have hz : width = 0 := by omega
    simp [hshape, hz] at hi
  exact ⟨hpos, (Nat.div_lt_iff_lt_mul hpos).mpr (hshape ▸ hi), Nat.mod_lt _ hpos⟩

open TreeCardinalityNative (gradeAt productive_spec infinite_spec same_spec)

def Obstructs (applications : List Usize) (rows : List Witness) (state : Usize) (index : Nat) : Prop :=
  applications[index]? = some state ∧
    gradeAt rows (index / rows.length) ≠ .Empty ∧
    gradeAt rows (index % rows.length) ≠ .Empty ∧
    (gradeAt rows (index / rows.length) = .Infinite ∨ gradeAt rows (index % rows.length) = .Infinite)

def PromotionAt (applications : List Usize) (rows : List Witness) (state : Usize) :
    Option tree_cardinality_synth.Finite → Prop
  | none => ∃ i < applications.length, Obstructs applications rows state i
  | some _ => ∀ i < applications.length, ¬ Obstructs applications rows state i

private theorem rank_step_total (largest : Usize) :
    (if largest = core.num.Usize.MAX then ok largest else largest + 1#usize) ⦃ _ => True ⦄ := by
  split
  · exact (WP.spec_ok _).mpr trivial
  · have hmax : core.num.Usize.MAX.val = Usize.max := rfl
    step with Usize.add_spec (x := largest) (y := 1#usize) (by scalar_tac)

private theorem promote_loop_spec (applications : Slice Usize) (rows : Slice Witness)
    (state : Usize) (origin : NativeProduction) (evidence : tree_cardinality.Evidence)
    (rank index : Usize) (shape : applications.val.length = rows.val.length * rows.val.length)
    (hi : index.val ≤ applications.val.length)
    (hp : ∀ i < index.val, ¬ Obstructs applications.val rows.val state i) :
    tree_cardinality_synth.promote_loop applications rows state origin evidence rank index rows.len
      ⦃ out => PromotionAt applications.val rows.val state out ⦄ := by
  unfold tree_cardinality_synth.promote_loop
  apply loop.spec_decr_nat
    (fun config : tree_cardinality.Evidence × Usize × Usize => applications.val.length - config.2.2.val)
    (fun config => config.2.2.val ≤ applications.val.length ∧
      ∀ i < config.2.2.val, ¬ Obstructs applications.val rows.val state i)
  · rintro ⟨evidence, rank, index⟩ ⟨hi, hp⟩
    unfold tree_cardinality_synth.promote_loop.body
    dsimp only at hi hp ⊢
    split
    · have hidx : index.val < applications.val.length := by scalar_tac
      have advance (hno : ¬ Obstructs applications.val rows.val state index.val)
          (nextEvidence : tree_cardinality.Evidence) (nextRank : Usize) : (do
          let next ← index + 1#usize; ok (cont (nextEvidence, nextRank, next))) ⦃ out =>
            match out with
            | .done value => PromotionAt applications.val rows.val state value
            | .cont x => x.2.2.val ≤ applications.val.length ∧
                (∀ i < x.2.2.val, ¬ Obstructs applications.val rows.val state i) ∧
                applications.val.length - x.2.2.val < applications.val.length - index.val ⦄ := by
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        refine ⟨by omega, ?_, by omega⟩
        intro i hi
        by_cases he : i = index.val
        · exact he.symm ▸ hno
        · exact hp i (by omega)
      step with Slice.index_usize_spec applications index hidx as ⟨target, htarget⟩
      have hcell : applications.val[index.val]? = some target := by
        rw [List.getElem?_eq_getElem hidx, htarget]
      split
      · rename_i ht
        obtain ⟨hw, hl, hr⟩ := cell_bounds _ _ _ shape hidx
        step with Usize.div_spec index (y := rows.len) (Nat.ne_of_gt hw) as ⟨left, hleft⟩
        step with Usize.rem_spec index (y := rows.len) (Nat.ne_of_gt hw) as ⟨right, hright⟩
        change left.val = index.val / rows.val.length at hleft
        change right.val = index.val % rows.val.length at hright
        step with Slice.index_usize_spec rows left (hleft.symm ▸ hl) as ⟨a, ha⟩
        step with Slice.index_usize_spec rows right (hright.symm ▸ hr) as ⟨b, hb⟩
        have ha' : gradeAt rows.val (index.val / rows.val.length) = a.grade := by
          rw [← hleft, gradeAt, List.getElem?_eq_getElem (hleft.symm ▸ hl), ← ha]
          rfl
        have hb' : gradeAt rows.val (index.val % rows.val.length) = b.grade := by
          rw [← hright, gradeAt, List.getElem?_eq_getElem (hright.symm ▸ hr), ← hb]
          rfl
        have test : Obstructs applications.val rows.val state index.val ↔
            a.grade ≠ .Empty ∧ b.grade ≠ .Empty ∧ (a.grade = .Infinite ∨ b.grade = .Infinite) := by
          simp [Obstructs, hcell, ht, ha', hb']
        step with productive_spec a.grade as ⟨liveA, hLiveA⟩
        split
        · rename_i htA
          step with productive_spec b.grade as ⟨liveB, hLiveB⟩
          split
          · rename_i htB
            step with infinite_spec a.grade as ⟨infA, hInfA⟩
            split
            · rename_i hyes
              exact (WP.spec_ok _).mpr ⟨index.val, hidx,
                test.mpr ⟨hLiveA.mp htA, hLiveB.mp htB, .inl (hInfA.mp hyes)⟩⟩
            · rename_i hnoA
              step with infinite_spec b.grade as ⟨infB, hInfB⟩
              split
              · rename_i hyes
                exact (WP.spec_ok _).mpr ⟨index.val, hidx,
                  test.mpr ⟨hLiveA.mp htA, hLiveB.mp htB, .inr (hInfB.mp hyes)⟩⟩
              · rename_i hnoB
                have hno : ¬ Obstructs applications.val rows.val state index.val := by
                  intro h
                  rcases (test.mp h).2.2 with h | h
                  · exact hnoA (hInfA.mpr h)
                  · exact hnoB (hInfB.mpr h)
                step with max_rank_total a.finite_rank b.finite_rank as ⟨largest, hLargest⟩
                step with rank_step_total largest as ⟨nextRank⟩
                step with max_rank_total rank nextRank as ⟨next, hNext⟩
                step with TreeCardinalityNative.same_spec origin (.Application left right) as ⟨equal, he⟩
                cases evidence <;> cases equal <;> simp only [Bool.false_eq_true, ite_false, ite_true, bind_ok]
                all_goals
                  first
                  | solve
                    | refine WP.spec_mono (advance hno _ next) ?_
                      intro result h
                      cases result <;> exact h
                  | step with many_total a.grade as ⟨aMany⟩
                    split
                    · try simp only [bind_ok]
                      refine WP.spec_mono (advance hno _ next) ?_
                      intro result h
                      cases result <;> exact h
                    · step with many_total b.grade as ⟨bMany⟩
                      split <;> (try simp only [bind_ok]) <;>
                        exact WP.spec_mono (advance hno _ next) (by intro result h; cases result <;> exact h)
          · rename_i hno
            refine WP.spec_mono (advance (fun h => hno (hLiveB.mpr (test.mp h).2.1)) evidence rank) ?_
            intro result h
            cases result <;> exact h
        · rename_i hno
          refine WP.spec_mono (advance (fun h => hno (hLiveA.mpr (test.mp h).1)) evidence rank) ?_
          intro result h
          cases result <;> exact h
      · rename_i hno
        have he : ¬ Obstructs applications.val rows.val state index.val := by
          intro h
          exact hno (Option.some.inj (hcell.symm.trans h.1))
        refine WP.spec_mono (advance he evidence rank) ?_
        intro result h
        cases result <;> exact h
    · have he : index.val = applications.val.length := by scalar_tac
      step with evidence_grade_total evidence as ⟨grade⟩
      exact fun i hi => hp i (by omega)
  · exact ⟨hi, hp⟩

private theorem promote_spec (symbols : Slice SymbolRow) (applications : Slice Usize) (rows : Slice Witness)
    (state : Usize) (origin : NativeProduction) (shape : applications.val.length = rows.val.length * rows.val.length) :
    tree_cardinality_synth.promote symbols applications rows state origin
      ⦃ out => PromotionAt applications.val rows.val state out ⦄ := by
  unfold tree_cardinality_synth.promote
  step with another_symbol_total symbols state origin as ⟨evidence⟩
  exact promote_loop_spec applications rows state origin evidence 0#usize 0#usize shape (by simp) (by simp)

def InfiniteBranchAt (applications : List Usize) (rows : List Witness) (state : Usize) :
    Option tree_cardinality.Evidence → Prop
  | some (.Branch left right) => ∃ i < applications.length,
      Obstructs applications rows state i ∧ left.val = i / rows.length ∧ right.val = i % rows.length
  | some _ => False
  | none => ∀ i < applications.length, ¬ Obstructs applications rows state i

private theorem infinite_branch_loop_spec (applications : Slice Usize) (rows : Slice Witness)
    (state index : Usize) (shape : applications.val.length = rows.val.length * rows.val.length)
    (hi : index.val ≤ applications.val.length)
    (hp : ∀ i < index.val, ¬ Obstructs applications.val rows.val state i) :
    tree_cardinality_synth.infinite_branch_loop applications rows state rows.len index
      ⦃ out => InfiniteBranchAt applications.val rows.val state out ⦄ := by
  unfold tree_cardinality_synth.infinite_branch_loop
  apply loop.spec_decr_nat (fun i : Usize => applications.val.length - i.val)
    (fun i => i.val ≤ applications.val.length ∧ ∀ j < i.val, ¬ Obstructs applications.val rows.val state j)
  · intro index ⟨hi, hp⟩
    unfold tree_cardinality_synth.infinite_branch_loop.body
    dsimp only
    split
    · have hidx : index.val < applications.val.length := by scalar_tac
      have advance (hno : ¬ Obstructs applications.val rows.val state index.val) : (do
          let next ← index + 1#usize; ok (cont next)) ⦃ out =>
            match out with
            | .done result => InfiniteBranchAt applications.val rows.val state result
            | .cont next => next.val ≤ applications.val.length ∧
                (∀ i < next.val, ¬ Obstructs applications.val rows.val state i) ∧
                applications.val.length - next.val < applications.val.length - index.val ⦄ := by
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        refine ⟨by omega, ?_, by omega⟩
        intro i hi
        by_cases he : i = index.val
        · exact he.symm ▸ hno
        · exact hp i (by omega)
      step with Slice.index_usize_spec applications index hidx as ⟨target, htarget⟩
      have hcell : applications.val[index.val]? = some target := by
        rw [List.getElem?_eq_getElem hidx, htarget]
      split
      · rename_i ht
        obtain ⟨hw, hl, hr⟩ := cell_bounds _ _ _ shape hidx
        step with Usize.div_spec index (y := rows.len) (Nat.ne_of_gt hw) as ⟨left, hleft⟩
        step with Usize.rem_spec index (y := rows.len) (Nat.ne_of_gt hw) as ⟨right, hright⟩
        change left.val = index.val / rows.val.length at hleft
        change right.val = index.val % rows.val.length at hright
        step with Slice.index_usize_spec rows left (hleft.symm ▸ hl) as ⟨a, ha⟩
        step with Slice.index_usize_spec rows right (hright.symm ▸ hr) as ⟨b, hb⟩
        have ha' : gradeAt rows.val (index.val / rows.val.length) = a.grade := by
          rw [← hleft, gradeAt, List.getElem?_eq_getElem (hleft.symm ▸ hl), ← ha]
          rfl
        have hb' : gradeAt rows.val (index.val % rows.val.length) = b.grade := by
          rw [← hright, gradeAt, List.getElem?_eq_getElem (hright.symm ▸ hr), ← hb]
          rfl
        have test : Obstructs applications.val rows.val state index.val ↔
            a.grade ≠ .Empty ∧ b.grade ≠ .Empty ∧ (a.grade = .Infinite ∨ b.grade = .Infinite) := by
          simp [Obstructs, hcell, ht, ha', hb']
        have found (h : Obstructs applications.val rows.val state index.val) :
            InfiniteBranchAt applications.val rows.val state (.some (.Branch left right)) :=
          ⟨index.val, hidx, h, hleft, hright⟩
        cases hA : a.grade <;> cases hB : b.grade <;>
          simp [tree_cardinality.infinite, tree_cardinality.productive, bind_ok] <;>
          first
          | exact found (test.mpr (by simp [hA, hB]))
          | refine WP.spec_mono (advance (by intro h; simpa [hA, hB] using test.mp h)) ?_
            intro result h
            cases result <;> exact h
      · rename_i hno
        refine WP.spec_mono (advance (fun h => hno (Option.some.inj (hcell.symm.trans h.1)))) ?_
        intro result h
        cases result <;> exact h
    · have he : index.val = applications.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun i hi => hp i (by omega))
  · exact ⟨hi, hp⟩

private theorem infinite_branch_spec (applications : Slice Usize) (rows : Slice Witness)
    (state : Usize) (shape : applications.val.length = rows.val.length * rows.val.length) :
    tree_cardinality_synth.infinite_branch applications rows state
      ⦃ out => InfiniteBranchAt applications.val rows.val state out ⦄ := by
  unfold tree_cardinality_synth.infinite_branch
  exact infinite_branch_loop_spec applications rows state 0#usize shape (by simp) (by simp)

private theorem copy_row_spec (row : Witness) : tree_cardinality_synth.copy_row row ⦃ out => out = row ⦄ :=
  (WP.spec_ok _).mpr rfl

def Ready (machine : Machine) (rows : List Witness) (state : Usize) (row : Witness) : Prop :=
  state ≠ machine.default ∧ row.grade = .Infinite ∧
    ∀ i < machine.application.val.length, ¬ Obstructs machine.application.val rows state i

/-- A synchronous sweep promotes exactly a nondefault productive state that
has no incoming productive application with an unresolved child. -/
theorem sweep_row_spec (machine : Machine) (hv : Valid machine) (rows : Slice Witness)
    (state : Usize) (row : Witness) (width : rows.val.length = machine.accepting.val.length) :
    tree_cardinality_synth.sweep_row machine rows state row ⦃ out =>
      (out.2 = true ↔ Ready machine rows.val state row) ∧ (out.2 = false → out.1 = row) ⦄ := by
  unfold tree_cardinality_synth.sweep_row
  simp only [tree_automata.parts, bind_ok]
  have shape : machine.application.val.length = rows.val.length * rows.val.length := by
    rw [width]; exact hv.shape
  change (if (state != machine.default) = true then _ else _) ⦃ _ ⦄
  split
  · rename_i hState
    have hn : state ≠ machine.default := by simpa using hState
    step with infinite_spec row.grade as ⟨inf, hInf⟩
    split
    · rename_i hyes
      step with promote_spec machine.symbols machine.application rows state row.origin shape as ⟨out, hout⟩
      cases out with
      | none =>
        step with copy_row_spec row as ⟨copy, hcopy⟩
        obtain ⟨i, hi, hBlock⟩ := hout
        have hno : ¬ Ready machine rows.val state row := fun h => h.2.2 i hi hBlock
        exact ⟨by simp [hno], fun _ => hcopy⟩
      | some finite =>
        have hReady : Ready machine rows.val state row := ⟨hn, hInf.mp hyes, hout⟩
        exact (WP.spec_ok _).mpr ⟨by simp [hReady], by simp⟩
    · rename_i hno
      step with copy_row_spec row as ⟨copy, hcopy⟩
      have hn' : ¬ Ready machine rows.val state row := fun h => hno (hInf.mpr h.2.1)
      exact ⟨by simp [hn'], fun _ => hcopy⟩
  · rename_i hno
    have he : state = machine.default := UScalar.eq_of_val_eq (by simpa using hno)
    step with copy_row_spec row as ⟨copy, hcopy⟩
    exact ⟨by simp [Ready, he], fun _ => hcopy⟩

private theorem sweep_loop_spec (machine : Machine) (hv : Valid machine) (rows : Slice Witness)
    (width : rows.val.length = machine.accepting.val.length) (changed : Bool) (next : Vec Witness)
    (state : Usize) (hsize : next.val.length = state.val) (hbound : state.val ≤ rows.val.length) :
    tree_cardinality_synth.sweep_loop machine.symbols machine.default machine.application machine.accepting
      rows changed next state ⦃ out => out.1.val.length = rows.val.length ⦄ := by
  unfold tree_cardinality_synth.sweep_loop
  apply loop.spec_decr_nat (fun x : Bool × Vec Witness × Usize => rows.val.length - x.2.2.val)
    (fun x => x.2.1.val.length = x.2.2.val ∧ x.2.2.val ≤ rows.val.length)
  · rintro ⟨changed, next, state⟩ ⟨hsize, hbound⟩
    unfold tree_cardinality_synth.sweep_loop.body
    dsimp only at hsize hbound ⊢
    split
    · have hi : state.val < rows.val.length := by scalar_tac
      step with Slice.index_usize_spec rows state hi as ⟨row, hrow⟩
      step with sweep_row_spec machine hv rows state row width as ⟨updated, promoted, hpromoted, hunchanged⟩
      cases changed <;> simp only [Bool.false_eq_true, ite_false, ite_true, bind_ok]
      all_goals
        step with Vec.push_spec next updated (by scalar_tac) as ⟨out, hout⟩
        step with Usize.add_spec (x := state) (y := 1#usize) (by scalar_tac) as ⟨index, hindex⟩
        rw [hout, List.length_append, List.length_singleton]
        exact ⟨by omega, by omega, by omega⟩
    · have he : state.val = rows.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (hsize.trans he)
  · exact ⟨hsize, hbound⟩

private theorem sweep_spec (machine : Machine) (hv : Valid machine) (rows : Slice Witness)
    (width : rows.val.length = machine.accepting.val.length) :
    tree_cardinality_synth.sweep machine rows ⦃ out => out.1.val.length = rows.val.length ⦄ := by
  unfold tree_cardinality_synth.sweep
  exact sweep_loop_spec machine hv rows width false (Vec.new Witness) 0#usize (by simp [Vec.new]) (by simp)

def FinishRowAt (machine : Machine) (rows : List Witness) (state : Usize) (row : Witness) :
    core.result.Result Witness tree_cardinality_synth.Failure → Prop
  | .Ok _ => True
  | .Err .MissingInfiniteBranch => Ready machine rows state row
  | .Err _ => False

theorem finish_row_spec (machine : Machine) (hv : Valid machine) (rows : Slice Witness)
    (state : Usize) (row : Witness) (width : rows.val.length = machine.accepting.val.length) :
    tree_cardinality_synth.finish_row machine rows state row ⦃ out =>
      FinishRowAt machine rows.val state row out ⦄ := by
  unfold tree_cardinality_synth.finish_row
  simp only [tree_automata.parts, bind_ok]
  have shape : machine.application.val.length = rows.val.length * rows.val.length := by
    rw [width]; exact hv.shape
  change (if (state != machine.default) = true then _ else _) ⦃ _ ⦄
  split
  · rename_i hState
    have hn : state ≠ machine.default := by simpa using hState
    step with infinite_spec row.grade as ⟨inf, hInf⟩
    split
    · rename_i hyes
      step with infinite_branch_spec machine.application rows state shape as ⟨out, hout⟩
      cases out with
      | none => exact (WP.spec_ok _).mpr ⟨hn, hInf.mp hyes, hout⟩
      | some evidence => exact (WP.spec_ok _).mpr trivial
    · step with copy_row_spec row as ⟨copy, hcopy⟩
      trivial
  · step with copy_row_spec row as ⟨copy, hcopy⟩
    trivial

def WidthAt (width : Nat) : core.result.Result (Vec Witness) tree_cardinality_synth.Failure → Prop
  | .Ok rows => rows.val.length = width
  | .Err _ => True

private theorem finish_loop_spec (machine : Machine) (hv : Valid machine) (rows : Slice Witness)
    (width : rows.val.length = machine.accepting.val.length) (result : Vec Witness) (state : Usize)
    (hsize : result.val.length = state.val) (hbound : state.val ≤ rows.val.length) :
    tree_cardinality_synth.finish_loop machine.symbols machine.default machine.application machine.accepting
      rows result state ⦃ out => WidthAt rows.val.length out ⦄ := by
  unfold tree_cardinality_synth.finish_loop
  apply loop.spec_decr_nat (fun x : Vec Witness × Usize => rows.val.length - x.2.val)
    (fun x => x.1.val.length = x.2.val ∧ x.2.val ≤ rows.val.length)
  · rintro ⟨result, state⟩ ⟨hsize, hbound⟩
    unfold tree_cardinality_synth.finish_loop.body
    dsimp only at hsize hbound ⊢
    split
    · have hi : state.val < rows.val.length := by scalar_tac
      step with Slice.index_usize_spec rows state hi as ⟨row, hrow⟩
      step with finish_row_spec machine hv rows state row width as ⟨out, hout⟩
      cases out with
      | Err reason => exact (WP.spec_ok _).mpr trivial
      | Ok generated =>
        step with Vec.push_spec result generated (by scalar_tac) as ⟨next, hnext⟩
        step with Usize.add_spec (x := state) (y := 1#usize) (by scalar_tac) as ⟨index, hindex⟩
        rw [hnext, List.length_append, List.length_singleton]
        exact ⟨by omega, by omega, by omega⟩
    · have he : state.val = rows.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (hsize.trans he)
  · exact ⟨hsize, hbound⟩

private theorem finish_spec (machine : Machine) (hv : Valid machine) (rows : Slice Witness)
    (width : rows.val.length = machine.accepting.val.length) :
    tree_cardinality_synth.finish machine rows ⦃ out => WidthAt rows.val.length out ⦄ := by
  unfold tree_cardinality_synth.finish
  exact finish_loop_spec machine hv rows width (Vec.new Witness) 0#usize (by simp [Vec.new]) (by simp)

private theorem generate_loop_spec (machine : Machine) (hv : Valid machine) (sweeps : Usize)
    (rows : Vec Witness) (used : Usize) (width : rows.val.length = machine.accepting.val.length)
    (hused : used.val ≤ sweeps.val) :
    tree_cardinality_synth.generate_loop machine.symbols machine.default machine.application machine.accepting
      sweeps rows used ⦃ out => WidthAt machine.accepting.val.length out ⦄ := by
  unfold tree_cardinality_synth.generate_loop
  apply loop.spec_decr_nat (fun x : Vec Witness × Usize => sweeps.val - x.2.val)
    (fun x => x.1.val.length = machine.accepting.val.length ∧ x.2.val ≤ sweeps.val)
  · rintro ⟨rows, used⟩ ⟨width, hused⟩
    unfold tree_cardinality_synth.generate_loop.body
    dsimp only at width hused ⊢
    split
    · exact (WP.spec_ok _).mpr trivial
    · have hu : used.val < sweeps.val := by scalar_tac
      have hsize : rows.deref.val.length = machine.accepting.val.length := by simpa [Vec.deref] using width
      step with sweep_spec machine hv rows.deref hsize as ⟨next, changed, hnext⟩
      have hwidth : next.val.length = machine.accepting.val.length := hnext.trans hsize
      split
      · step with Usize.add_spec (x := used) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
        have ha : after.val = used.val + 1 := by scalar_tac
        exact ⟨hwidth, by omega, by omega⟩
      · have hn : next.deref.val.length = machine.accepting.val.length := by simpa [Vec.deref] using hwidth
        step with finish_spec machine hv next.deref hn as ⟨out, hout⟩
        rwa [hn] at hout
  · exact ⟨width, hused⟩

private theorem generate_spec (machine : Machine) (hv : Valid machine) (rows : Vec Witness) (sweeps : Usize)
    (width : rows.val.length = machine.accepting.val.length) :
    tree_cardinality_synth.generate machine rows sweeps ⦃ out => WidthAt machine.accepting.val.length out ⦄ := by
  unfold tree_cardinality_synth.generate
  exact generate_loop_spec machine hv sweeps rows 0#usize width (by simp)

def SynthesisAt (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine) :
    core.result.Result (Vec Witness) tree_cardinality_synth.Failure → Prop
  | .Ok rows => GradesAt nm machine hv rows.val
  | .Err _ => True

/-- The solver reports only generated rows accepted by the same cardinality
checker that accepts caller-supplied witnesses. -/
theorem synthesize_spec (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    (states : Slice Usize) (origins : Slice NativeProduction) (limits : tree_cardinality_synth.Limits) :
    tree_cardinality_synth.synthesize machine states origins limits ⦃ out => SynthesisAt nm machine hv out ⦄ := by
  unfold tree_cardinality_synth.synthesize
  simp only [tree_automata.parts, bind_ok]
  change (if (states.len != origins.len) = true then _ else _) ⦃ _ ⦄
  split
  · exact (WP.spec_ok _).mpr trivial
  · split
    · exact (WP.spec_ok _).mpr trivial
    · split
      · exact (WP.spec_ok _).mpr trivial
      · split
        · exact (WP.spec_ok _).mpr trivial
        · split
          · exact (WP.spec_ok _).mpr trivial
          · step with initial_spec states origins machine.accepting.len as ⟨initial, hinitial⟩
            step with generate_spec machine hv initial limits.sweeps hinitial as ⟨generated, hgenerated⟩
            cases generated with
            | Err error => exact (WP.spec_ok _).mpr trivial
            | Ok rows =>
              step with TreeCardinalityNative.check_cardinalities_spec hnm machine hv rows.deref limits.verify
                as ⟨checked, hchecked⟩
              cases checked with
              | Err error => exact (WP.spec_ok _).mpr trivial
              | Ok checked =>
                obtain ⟨he, hcert⟩ := hchecked
                rw [he] at hcert
                exact (WP.spec_ok _).mpr (by simpa [SynthesisAt, Vec.deref] using hcert)

/-- A reported grade is exact for the checked acceptance mask. A failed
construction or a budget refusal returns no cardinality decision. -/
theorem synthesize_classify_spec (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    (states : Slice Usize) (origins : Slice NativeProduction) (limits : tree_cardinality_synth.Limits) :
    tree_cardinality_synth.synthesize_classify machine states origins limits ⦃ result =>
      match result with
      | .Ok grade => GradeAt (maskedLanguage nm machine hv machine.accepting.val) (decodeGrade grade)
      | .Err _ => True ⦄ := by
  unfold tree_cardinality_synth.synthesize_classify
  simp only [tree_automata.parts, bind_ok]
  step with synthesize_spec hnm machine hv states origins limits as ⟨out, hout⟩
  cases out with
  | Err error => exact (WP.spec_ok _).mpr trivial
  | Ok rows =>
    have hcert : GradesAt nm machine hv rows.deref.val := by simpa [SynthesisAt, Vec.deref] using hout
    step with TreeCardinalityNative.classify_spec nm machine hv ⟨rows.deref⟩ machine.accepting hcert
      as ⟨result, hresult⟩
    cases result with
    | Err error => exact (WP.spec_ok _).mpr trivial
    | Ok grade => exact (WP.spec_ok _).mpr hresult

/-- After regular source validation, the generated cardinality class describes
exactly the named rwLog sort under its ordered declaration semantics. -/
theorem synthesize_classifies_source (hnm : Function.Injective nm) (sorts : Slice SortMutualAutomata.Decl)
    (candidate : SortMutualAutomata.Candidate) (common : List SortRegularAutomata.CommonColumn)
    {query : U32} {limit largest : Nat}
    (source : SortRegularAutomata.TableChecks sorts.val candidate common query limit largest)
    (states : Slice Usize) (origins : Slice NativeProduction) (limits : tree_cardinality_synth.Limits) :
    tree_cardinality_synth.synthesize_classify (SortMutualAutomata.TableOf candidate) states origins limits
      ⦃ result => match result with
      | .Ok grade => GradeAt
          {term | (SortMutualAutomata.decoded nm sorts.val).Mem (SortDecision.symbol nm query) term}
          (decodeGrade grade)
      | .Err _ => True ⦄ := by
  let machine := SortMutualAutomata.TableOf candidate
  have hl : maskedLanguage nm machine source.valid machine.accepting.val =
      {term | (SortMutualAutomata.decoded nm sorts.val).Mem (SortDecision.symbol nm query) term} := by
    ext term
    let state := (model nm machine source.valid).run term
    change machine.accepting.val[state.val]? = some true ↔ _
    rw [List.getElem?_eq_getElem state.isLt, Option.some.injEq]
    exact SortRegularAutomata.language_exact hnm sorts candidate common source term
  refine WP.spec_mono (synthesize_classify_spec hnm machine source.valid states origins limits) ?_
  intro result hresult
  cases result with
  | Err error => trivial
  | Ok grade => exact hl ▸ hresult

end RwLogVerified.CardinalityGenerate
