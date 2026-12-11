import RwLogVerified.Runtime.Term.Model
import RwLogVerified.Runtime.Term.Control

/-! The extracted occurs traversal preserves the exact pending occurrence search. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result rwlog_term RwLog

def ValidView (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (v : View) : Prop :=
  ∃ t, TermAt nodes symbol width v t

theorem valid_head {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {v : View}
    (known : ValidView nodes symbol width v) : ∃ head, HeadAt nodes width v head := by
  obtain ⟨_, valid⟩ := known
  cases valid with
  | var root => exact ⟨_, root⟩
  | sym root => exact ⟨_, root⟩
  | app root _ _ => exact ⟨_, root⟩

theorem app_parts {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {v l r : View}
    (root : HeadAt nodes width v (.App l r)) (known : ValidView nodes symbol width v) :
    ∃ a b, TermAt nodes symbol width l a ∧ TermAt nodes symbol width r b := by
  obtain ⟨_, valid⟩ := known
  cases valid with
  | var other => cases head_unique root other
  | sym other => cases head_unique root other
  | app other left right =>
    obtain ⟨rfl, rfl⟩ := view.Head.App.inj (head_unique root other)
    exact ⟨_, _, left, right⟩

def Hit (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (θ : Nat → Pat) (x : Nat) (v : View) : Prop :=
  ∃ t, TermAt nodes symbol width v t ∧ x ∈ (t.bind θ).vars

def Hits (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (θ : Nat → Pat) (x : Nat) (pending : List View) : Prop :=
  ∃ v ∈ pending, Hit nodes symbol width θ x v

private theorem hit_exact {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {θ : Nat → Pat} {x : Nat}
    {v : View} {t : Pat} (term : TermAt nodes symbol width v t) :
    Hit nodes symbol width θ x v ↔ x ∈ (t.bind θ).vars := by
  constructor
  · rintro ⟨other, observed, found⟩
    exact term_unique observed term ▸ found
  · intro found
    exact ⟨t, term, found⟩

private theorem hits_append {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {θ : Nat → Pat} {x : Nat}
    (earlierViews : List View) (candidate : View) :
    Hits nodes symbol width θ x (earlierViews ++ [candidate]) ↔
      Hits nodes symbol width θ x earlierViews ∨ Hit nodes symbol width θ x candidate := by
  simp only [Hits, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨handle, earlier | rfl, found⟩
    · exact .inl ⟨handle, earlier, found⟩
    · exact .inr found
  · rintro (⟨handle, earlier, found⟩ | found)
    · exact ⟨handle, .inl earlier, found⟩
    · exact ⟨candidate, .inr rfl, found⟩

private theorem hit_link {nodes : Slice Node} {symbol : Nat → Sym} {bindings : Slice (Option View)} {θ : Nat → Pat}
    {x : Nat} {candidate next : View} (model : Model nodes symbol bindings.val.length bindings.val θ)
    (link : Link nodes bindings candidate next) :
    ValidView nodes symbol bindings.val.length next ∧
    (Hit nodes symbol bindings.val.length θ x candidate ↔ Hit nodes symbol bindings.val.length θ x next) := by
  obtain ⟨idx, root, stored⟩ := link
  obtain ⟨t, represented, equal⟩ := model.solves idx.val next (by simp [slot, stored])
  refine ⟨⟨t, represented⟩, ?_⟩
  rw [hit_exact (.var root), hit_exact represented, RwLog.Term.bind_var, equal]

structure OccursInvariant (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (θ : Nat → Pat)
    (x : Nat) (rhs : Pat) (pending : List View) : Prop where
  valid : ∀ v ∈ pending, ValidView nodes symbol width v
  exactOccurrences : x ∈ (rhs.bind θ).vars ↔ Hits nodes symbol width θ x pending

theorem OccursInvariant.singleton {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {θ : Nat → Pat}
    {x : Nat} {rhs : View} {t : Pat} (represented : TermAt nodes symbol width rhs t) :
    OccursInvariant nodes symbol width θ x t [rhs] := by
  refine ⟨?_, ?_⟩
  · intro v found
    obtain rfl := List.mem_singleton.mp found
    exact ⟨t, represented⟩
  · constructor
    · intro found
      exact ⟨rhs, by simp, (hit_exact represented).mpr found⟩
    · rintro ⟨v, member, found⟩
      obtain rfl := List.mem_singleton.mp member
      exact (hit_exact represented).mp found

def ScanAt (nodes : Slice Node) (symbol : Nat → Sym) (θ : Nat → Pat) (before : KernelState)
    (target : Usize) (rhs : View) (t : Pat) (phase : Phase) (after : KernelState) : Prop :=
  after.pending = before.pending ∧ after.occurs.val.length ≤ before.occurs.val.length + 1 ∧
  match phase with
  | .Pending => after.bindings.val = before.bindings.val.set target.val (some rhs) ∧
      after.occurs.val = [] ∧ target.val ∉ (t.bind θ).vars
  | .Occurs index candidate => index = target ∧ candidate = rhs ∧ after.bindings = before.bindings ∧
      OccursInvariant nodes symbol before.bindings.val.length θ target.val t after.occurs.val
  | .Done .NoSolution => after.bindings = before.bindings ∧ target.val ∈ (t.bind θ).vars
  | _ => False

theorem scan_occurs_spec (nodes : Slice Node) (symbol : Nat → Sym) (θ : Nat → Pat) (before : KernelState)
    (target : Usize) (rhs : View) (t : Pat)
    (model : Model nodes symbol before.bindings.val.length before.bindings.val θ)
    (inside : target.val < before.bindings.val.length)
    (room : before.occurs.val.length + 1 ≤ Usize.max)
    (input : OccursInvariant nodes symbol before.bindings.val.length θ target.val t before.occurs.val) :
    before.scan_occurs nodes target rhs ⦃ phase after => ScanAt nodes symbol θ before target rhs t phase after ⦄ := by
  rw [unify.Unification.scan_occurs]
  step with take_last_spec _ before.occurs as ⟨item, tail, taken⟩
  cases item with
  | none =>
    obtain ⟨empty, finish⟩ := taken
    have okay : target.val ∉ (t.bind θ).vars := by
      intro used
      have found := input.exactOccurrences.mp used
      simp [empty, Hits] at found
    step with alloc.vec.Vec.index_mut_usize_spec before.bindings target inside as ⟨old, write, _, changeCell⟩
    refine ⟨rfl, by simp [finish], ?_, finish, okay⟩
    rw [changeCell]
    exact alloc.vec.Vec.set_val_eq _ _ _
  | some candidate =>
    have splitStack : before.occurs.val = tail.val ++ [candidate] := taken
    have stackCount : before.occurs.val.length = tail.val.length + 1 := by simp [splitStack]
    have prefixValid (v : View) (earlier : v ∈ tail.val) :=
      input.valid v (by rw [splitStack]; exact List.mem_append_left _ earlier)
    have candidateValid : ValidView nodes symbol before.bindings.val.length candidate :=
      input.valid candidate (by simp [splitStack])
    have splitHits : target.val ∈ (t.bind θ).vars ↔
        Hits nodes symbol before.bindings.val.length θ target.val tail.val ∨
          Hit nodes symbol before.bindings.val.length θ target.val candidate := by
      rw [input.exactOccurrences, splitStack, hits_append]
    have smaller : tail.val.length + 2 ≤ Usize.max := by omega
    step with hop_spec nodes (alloc.vec.Vec.deref before.bindings) candidate as ⟨answer, known⟩
    cases answer with
    | Err reason =>
      cases reason with
      | Limit => exact known.elim
      | Malformed =>
        have invalid : ¬ ∃ head, HeadAt nodes before.bindings.val.length candidate head := by
          simpa only [HopAt, deref_list] using known
        exact (invalid (valid_head candidateValid)).elim
    | Ok hop =>
      cases hop with
      | Link next =>
        have represented : Model nodes symbol (alloc.vec.Vec.deref before.bindings).val.length
            (alloc.vec.Vec.deref before.bindings).val θ := by simpa only [deref_list] using model
        have semantic := hit_link (x := target.val) represented known
        obtain ⟨nextValid, same⟩ := semantic
        rw [deref_list] at nextValid same
        step with alloc.vec.Vec.push_spec tail next (by scalar_tac) as ⟨stack, pushed⟩
        refine ⟨rfl, by simp only [pushed, List.length_append, List.length_singleton, stackCount]; omega,
          rfl, rfl, rfl, ?_⟩
        constructor
        · intro v found
          rw [pushed, List.mem_append, List.mem_singleton] at found
          rcases found with prior | rfl
          · exact prefixValid v prior
          · exact nextValid
        · rw [pushed, hits_append, ← same]
          exact splitHits
      | Ready head =>
        obtain ⟨root, free⟩ := known
        rw [deref_list] at root
        cases head with
        | Var found =>
          dsimp only
          have unused : slot before.bindings.val found.val = none := by
            have law : (alloc.vec.Vec.deref before.bindings).val[found.val]? = some none := free
            simp only [deref_list] at law
            simp [slot, law]
          have same : Hit nodes symbol before.bindings.val.length θ target.val candidate ↔ target.val = found.val := by
            rw [hit_exact (TermAt.var root), RwLog.Term.bind_var, model.identity _ unused]
            simp [RwLog.Term.vars]
          split
          · rename_i reached
            exact (WP.spec_ok _).mpr ⟨rfl, (by change tail.val.length ≤ before.occurs.val.length + 1; omega), rfl, splitHits.mpr (.inr (same.mpr (by scalar_tac)))⟩
          · rename_i different
            apply (WP.spec_ok _).mpr
            refine ⟨rfl, (by change tail.val.length ≤ before.occurs.val.length + 1; omega), rfl, rfl, rfl, ⟨prefixValid, ?_⟩⟩
            have absent : ¬ Hit nodes symbol before.bindings.val.length θ target.val candidate :=
              fun present => different (UScalar.eq_of_val_eq (same.mp present).symm)
            simpa only [absent, or_false] using splitHits
        | Sym code =>
          have absent : ¬ Hit nodes symbol before.bindings.val.length θ target.val candidate := by
            rw [hit_exact (TermAt.sym root)]
            simp [RwLog.Term.vars]
          apply (WP.spec_ok _).mpr
          refine ⟨rfl, (by change tail.val.length ≤ before.occurs.val.length + 1; omega), rfl, rfl, rfl, ⟨prefixValid, ?_⟩⟩
          simpa only [absent, or_false] using splitHits
        | App left right =>
          obtain ⟨a, b, leftAt, rightAt⟩ := app_parts root candidateValid
          have parts : Hit nodes symbol before.bindings.val.length θ target.val candidate ↔
              Hit nodes symbol before.bindings.val.length θ target.val left ∨
                Hit nodes symbol before.bindings.val.length θ target.val right := by
            rw [hit_exact (TermAt.app root leftAt rightAt), hit_exact leftAt, hit_exact rightAt]
            exact List.mem_append
          step with alloc.vec.Vec.push_spec tail right (by scalar_tac) as ⟨rightStack, placedRight⟩
          step with alloc.vec.Vec.push_spec rightStack left (by simp [placedRight]; scalar_tac)
            as ⟨stack, placedLeft⟩
          refine ⟨rfl, by simp only [placedLeft, placedRight, List.length_append, List.length_singleton, stackCount, le_rfl],
            rfl, rfl, rfl, ?_⟩
          constructor
          · intro v found
            simp only [placedLeft, placedRight, List.mem_append, List.mem_singleton] at found
            rcases found with (prior | rfl) | rfl
            · exact prefixValid v prior
            · exact ⟨b, rightAt⟩
            · exact ⟨a, leftAt⟩
          · rw [placedLeft, placedRight, hits_append, hits_append, splitHits, parts]
            tauto

end RwLogVerified.Runtime.Term
