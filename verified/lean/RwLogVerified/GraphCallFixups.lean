import RwLogVerified.GraphLowering

/-! Named calls are assigned stable tape addresses before the definition directory is complete. -/

open Aeneas Aeneas.Std Result ControlFlow alloc.vec rwlog_native_graph RwLog RwLog.Runtime

namespace RwLogVerified.GraphCallFixups

open GraphLowering

abbrev Fixup := lowering.CallFixup

/-- Every recorded fixup points at a call instruction, and each call address is touched once. -/
structure FixupsAt (calls : List Fixup) (nodes : List Instruction) : Prop where
  read : ∀ i (hi : i < calls.length), ∃ old left right,
    nodes[calls[i].index.val]? = some (.Call old left right)
  unique : ∀ i j (hi : i < calls.length) (hj : j < calls.length),
    calls[i].index.val = calls[j].index.val → i = j

def Written (calls : List Fixup) (position address : Nat) : Prop :=
  ∃ (i : Nat) (hi : i < calls.length), i < position ∧ calls[i].index.val = address

def CallSitesAt (calls : List Fixup) (nodes : List Instruction) : Prop :=
  ∀ (pc : Nat) (target left right : Usize), nodes[pc]? = some (.Call target left right) →
    Written calls calls.length pc

/-- Each actual call stores caller endpoints that can move under a fresh two-slot binder. -/
def CallOffsetsFit (source : List Instruction) : Prop :=
  ∀ (pc : Nat) (target left right : Usize), source[pc]? = some (.Call target left right) →
    left.val + 2 ≤ Usize.max ∧ right.val + 2 ≤ Usize.max

def Target := Name → Option Usize

/-- All visited addresses carry their first-match target; every other address is unchanged. -/
structure ResolvedPrefix (target : Target) (calls : List Fixup) (before after : List Instruction)
    (position : Nat) : Prop where
  length_eq : after.length = before.length
  patched : ∀ i (hi : i < calls.length), i < position → ∀ old left right,
    before[calls[i].index.val]? = some (.Call old left right) →
    after[calls[i].index.val]? = some (.Call ((target calls[i].relation).getD 0#usize) left right)
  unchanged : ∀ address, ¬ Written calls position address → after[address]? = before[address]?

private theorem ResolvedPrefix.changed_call {target : Target} {calls : List Fixup}
    {before after : List Instruction} {position address : Nat} (resolved : ResolvedPrefix target calls before after position)
    (records : FixupsAt calls before) (written : Written calls position address) :
    ∃ old next left right : Usize, before[address]? = some (.Call old left right) ∧
      after[address]? = some (.Call next left right) := by
  obtain ⟨i, inside, visited, rfl⟩ := written
  obtain ⟨old, left, right, stored⟩ := records.read i inside
  exact ⟨old, _, left, right, stored, resolved.patched i inside visited old left right stored⟩

theorem ResolvedPrefix.preserves_postorder {target : Target} {calls : List Fixup} {before after : List Instruction}
    {position : Nat} (resolved : ResolvedPrefix target calls before after position) (records : FixupsAt calls before)
    (ordered : Postorder before) : Postorder after := by
  intro pc instruction read
  by_cases written : Written calls position pc
  · obtain ⟨_, next, left, right, _, stored⟩ := resolved.changed_call records written
    rw [read] at stored
    cases Option.some.inj stored
    exact trivial
  · exact ordered pc instruction ((resolved.unchanged pc written).symm.trans read)

theorem ResolvedPrefix.preserves_call_offsets {target : Target} {calls : List Fixup}
    {before after : List Instruction} {position : Nat} (resolved : ResolvedPrefix target calls before after position)
    (records : FixupsAt calls before) (fits : CallOffsetsFit before) : CallOffsetsFit after := by
  intro pc callTarget left right read
  by_cases written : Written calls position pc
  · obtain ⟨old, next, oldLeft, oldRight, atOld, atNext⟩ := resolved.changed_call records written
    obtain ⟨_, rfl, rfl⟩ := plan.Instruction.Call.inj (Option.some.inj (read.symm.trans atNext))
    exact fits pc old left right atOld
  · exact fits pc callTarget left right ((resolved.unchanged pc written).symm.trans read)

theorem ResolvedPrefix.preserves_empty {target : Target} {calls : List Fixup} {before after : List Instruction}
    {position : Nat} (resolved : ResolvedPrefix target calls before after position) (records : FixupsAt calls before)
    (empty : before[0]? = some .Empty) : after[0]? = some .Empty := by
  have untouched : ¬ Written calls position 0 := by
    intro written
    obtain ⟨old, _, left, right, stored, _⟩ := resolved.changed_call records written
    rw [empty] at stored
    cases Option.some.inj stored
  exact (resolved.unchanged 0 untouched).trans empty

theorem ResolvedPrefix.targets_in_bounds {target : Target} {calls : List Fixup} {before after : List Instruction}
    (resolved : ResolvedPrefix target calls before after calls.length) (records : FixupsAt calls before)
    (allCalls : CallSitesAt calls before) (directory : ∀ decl, ((target decl).getD 0#usize).val < before.length) :
    CallTargetsAt after := by
  intro pc entry l r read
  have written : Written calls calls.length pc := by
    by_contra untouched
    exact untouched (allCalls pc entry l r ((resolved.unchanged pc untouched).symm.trans read))
  obtain ⟨i, inside, visited, rfl⟩ := written
  obtain ⟨old, left, right, stored⟩ := records.read i inside
  have patched := resolved.patched i inside visited old left right stored
  have same := plan.Instruction.Call.inj (Option.some.inj (read.symm.trans patched))
  rw [resolved.length_eq, same.1]
  exact directory _

private theorem ResolvedPrefix.start (target : Target) (calls : List Fixup) (nodes : List Instruction) :
    ResolvedPrefix target calls nodes nodes 0 :=
  ⟨rfl, fun _ _ impossible => (Nat.not_lt_zero _ impossible).elim, fun _ _ => rfl⟩

private theorem ResolvedPrefix.take_step {target : Target} {calls : List Fixup}
    {before after : List Instruction} {position : Nat} (records : FixupsAt calls before)
    (prior : ResolvedPrefix target calls before after position) (positionOk : position < calls.length)
    (new : Fixup) (atPosition : new = calls[position]) (old left right : Usize)
    (oldCall : before[new.index.val]? = some (.Call old left right)) :
    ResolvedPrefix target calls before
      (after.set new.index.val (.Call ((target new.relation).getD 0#usize) left right)) (position + 1) := by
  have addressOk : new.index.val < after.length := by
    rw [prior.length_eq]
    exact (List.getElem?_eq_some_iff.mp oldCall).choose
  constructor
  · simp [prior.length_eq]
  · intro i inside reached previous l r source
    by_cases same : i = position
    · subst i
      rw [← atPosition] at source ⊢
      have equivalent := plan.Instruction.Call.inj (Option.some.inj (source.symm.trans oldCall))
      obtain ⟨_, rfl, rfl⟩ := equivalent
      exact List.getElem?_set_self addressOk
    · have diff : new.index.val ≠ calls[i].index.val := by
        intro equalAddress
        apply same
        exact records.unique _ _ inside positionOk (by simpa [atPosition] using equalAddress.symm)
      rw [List.getElem?_set_ne diff]
      exact prior.patched i inside (by omega) previous l r source
  · intro address notWritten
    have diff : new.index.val ≠ address := by
      intro equalAddress
      exact notWritten ⟨position, positionOk, Nat.lt_succ_self _, atPosition ▸ equalAddress⟩
    rw [List.getElem?_set_ne diff]
    exact prior.unchanged address (fun ⟨i, inside, reached, same⟩ => notWritten ⟨i, inside, by omega, same⟩)

/-- The shared driver revisits the recorded calls once. The only adapter operation is the named
lookup, and its successful value must agree with the immutable definition directory. -/
theorem patch_calls_spec {D : Type} (lookup : lowering.DefinitionLookup D)
    (definitions : D) (target : Target)
    (lookupSpec : ∀ decl, lookup.definition definitions decl ⦃ actual => actual = target decl ⦄)
    (nodes : Vec Instruction) (calls : Slice Fixup) (records : FixupsAt calls.val nodes.val) :
    lowering.patch_calls lookup nodes calls definitions ⦃ out =>
      out.1 = true ∧ ResolvedPrefix target calls.val nodes.val out.2.val calls.val.length ⦄ := by
  unfold lowering.patch_calls lowering.patch_calls_loop
  apply loop.spec_decr_nat (fun (st : Vec Instruction × Usize) => calls.val.length - st.2.val)
    (fun st => st.2.val ≤ calls.val.length ∧ ResolvedPrefix target calls.val nodes.val st.1.val st.2.val)
  · rintro ⟨current, position⟩ ⟨within, prior⟩
    unfold lowering.patch_calls_loop.body
    dsimp only at within prior ⊢
    split
    · rename_i native
      have inRange : position.val < calls.val.length := by scalar_tac
      step with Slice.index_usize_spec calls position inRange as ⟨call, here⟩
      obtain ⟨old, left, right, original⟩ := records.read position.val inRange
      rw [← here] at original
      have untouched : ¬ Written calls.val position.val call.index.val := by
        rintro ⟨i, inside, past, atIndex⟩
        have same := records.unique i position.val inside inRange (by simpa [here] using atIndex)
        omega
      have actual := (prior.unchanged call.index.val untouched).trans original
      step with lookupSpec call.relation as ⟨address, targets⟩
      step with patch_call_spec current call.index address old left right actual as ⟨okFlag, next, good, changes⟩
      simp only [good, ite_true]
      step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨after, counter⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [changes, targets, counter]
      exact prior.take_step records inRange call here old left right original
    · have endOfCalls : position.val = calls.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨rfl, by rw [← endOfCalls]; exact prior⟩
  · exact ⟨Nat.zero_le _, ResolvedPrefix.start target calls.val nodes.val⟩


/-- The instructions a compiler client can observe after fixups. Open structural proofs only
consult non-call tape rows and named call rows with a recorded fixup. -/
structure FutureTape (plan : DecodedPlan) (term : Usize → Pat)
    (before : List Instruction) (calls : List Fixup) : Prop where
  structural : ∀ (pc : Nat) instr, before[pc]? = some instr →
    (∀ t l r : Usize, instr ≠ .Call t l r) →
    plan.nodes[pc]? = some (decodeInstruction term instr)
  call : ∀ i (hi : i < calls.length) old left right,
    before[calls[i].index.val]? = some (.Call old left right) →
    plan.nodes[calls[i].index.val]? = some (.call (plan.body calls[i].relation) left.val right.val)

/-- The successful native fixup pass discharges the deferred interpretation of calls. -/
theorem FutureTape.of_resolved {plan : DecodedPlan} {term : Usize → Pat} {before after : List Instruction}
    {calls : List Fixup} {target : Target} (records : FixupsAt calls before)
    (closed : ResolvedPrefix target calls before after calls.length)
    (body : ∀ decl, ((target decl).getD 0#usize).val = plan.body decl)
    (decoded : DecodesTape plan term after) : FutureTape plan term before calls := by
  constructor
  · intro pc instr read plain
    have neverWritten : ¬ Written calls calls.length pc := by
      rintro ⟨i, hi, _, equal⟩
      obtain ⟨old, left, right, isCall⟩ := records.read i hi
      rw [equal] at isCall
      exact plain old left right (Option.some.inj (read.symm.trans isCall))
    exact decoded _ _ ((closed.unchanged pc neverWritten).trans read)
  · intro i hi old left right original
    have patched := closed.patched i hi hi old left right original
    simpa only [decodeInstruction, body] using decoded _ _ patched

/-- An open graph becomes encoded whenever the prospective tape resolves those exact fixups. -/
def OpenEncoded (term : Usize → Pat) (nodes : List Instruction) (calls : List Fixup)
    (pc : Nat) (graph : Optimized.Graph) : Prop :=
  ∀ plan, FutureTape plan term nodes calls → plan.Encoded pc graph

theorem OpenEncoded.empty {term : Usize → Pat} {nodes : List Instruction} {calls : List Fixup}
    {pc : Nat} (read : nodes[pc]? = some .Empty) : OpenEncoded term nodes calls pc .empty := by
  intro plan tape
  exact .empty (tape.structural _ _ read (by intro t l r h; cases h))

theorem OpenEncoded.call {term : Usize → Pat} {nodes : List Instruction} {calls : List Fixup}
    (i : Nat) (hi : i < calls.length) (old left right : Usize)
    (read : nodes[calls[i].index.val]? = some (.Call old left right)) :
    OpenEncoded term nodes calls calls[i].index.val (.call calls[i].relation left.val right.val) := by
  intro plan tape
  exact .call (tape.call i hi old left right read)

theorem OpenEncoded.choice {term : Usize → Pat} {nodes : List Instruction} {calls : List Fixup}
    {pc : Nat} {left right : Usize} {a b : Optimized.Graph}
    (read : nodes[pc]? = some (.Choice left right)) (first : OpenEncoded term nodes calls left.val a)
    (second : OpenEncoded term nodes calls right.val b) : OpenEncoded term nodes calls pc (.choice a b) := by
  intro plan tape
  exact .choice (tape.structural _ _ read (by intro t l r h; cases h)) (first plan tape) (second plan tape)

theorem OpenEncoded.both {term : Usize → Pat} {nodes : List Instruction} {calls : List Fixup}
    {pc : Nat} {left right : Usize} {a b : Optimized.Graph}
    (read : nodes[pc]? = some (.Both left right)) (first : OpenEncoded term nodes calls left.val a)
    (second : OpenEncoded term nodes calls right.val b) : OpenEncoded term nodes calls pc (.both a b) := by
  intro plan tape
  exact .both (tape.structural _ _ read (by intro t l r h; cases h)) (first plan tape) (second plan tape)

theorem OpenEncoded.hide {term : Usize → Pat} {nodes : List Instruction} {calls : List Fixup}
    {pc : Nat} {count target : Usize} {graph : Optimized.Graph}
    (read : nodes[pc]? = some (.Hide count target)) (child : OpenEncoded term nodes calls target.val graph) :
    OpenEncoded term nodes calls pc (.hide count.val graph) := by
  intro plan tape
  exact .hide (tape.structural _ _ read (by intro t l r h; cases h)) (child plan tape)

private theorem read_prefix {T : Type} {old extended : List T} (prefixAt : old <+: extended)
    {i : Nat} {instruction : T} (read : old[i]? = some instruction) : extended[i]? = some instruction := by
  obtain ⟨suffix, rfl⟩ := prefixAt
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose, read]

/-- Appending unrelated instructions and their fixups preserves every existing graph root. -/
theorem OpenEncoded.extend {term : Usize → Pat} {nodes extra : List Instruction} {calls extraCalls : List Fixup}
    {pc : Nat} {graph : Optimized.Graph} (encoded : OpenEncoded term nodes calls pc graph)
    (nodePrefix : nodes <+: extra) (callPrefix : calls <+: extraCalls) :
    OpenEncoded term extra extraCalls pc graph := by
  intro plan next
  apply encoded plan
  constructor
  · intro i row read plain
    exact next.structural i row (read_prefix nodePrefix read) plain
  · intro i hi old left right read
    have hlarge : i < extraCalls.length := hi.trans_le callPrefix.length_le
    have same : calls[i] = extraCalls[i] := callPrefix.getElem hi
    have emitted : extra[extraCalls[i].index.val]? = some (.Call old left right) := by
      rw [← same]
      exact read_prefix nodePrefix read
    simpa only [← same] using next.call i hlarge old left right emitted

/-- Source definitions and their emitted roots use identical declaration order. -/
inductive BodiesAt (term : Usize → Pat) (nodes : List Instruction) (calls : List Fixup) :
    List (Name × Rel) → List (Name × Nat) → Prop where
  | nil : BodiesAt term nodes calls [] []
  | cons {decl : Name} {body : Rel} {address : Nat}
      {defs : List (Name × Rel)} {roots : List (Name × Nat)} :
      OpenEncoded term nodes calls address (Optimized.compileGraph body) → BodiesAt term nodes calls defs roots →
      BodiesAt term nodes calls ((decl, body) :: defs) ((decl, address) :: roots)

theorem BodiesAt.lookup {term : Usize → Pat} {nodes : List Instruction} {calls : List Fixup}
    {defs : List (Name × Rel)} {roots : List (Name × Nat)} (bodies : BodiesAt term nodes calls defs roots)
    (empty : OpenEncoded term nodes calls 0 .empty) (decl : Name) :
    OpenEncoded term nodes calls ((roots.lookup decl).getD 0) (Optimized.compileGraph ((defs.lookup decl).getD .zero)) := by
  induction bodies with
  | nil => exact empty
  | @cons relationName body address defs roots enc rest ih =>
    by_cases same : decl = relationName
    · simp only [List.lookup_cons, same, beq_self_eq_true, Option.getD_some]
      exact enc
    · have unequal : (decl == relationName) = false := beq_eq_false_iff_ne.mpr same
      simp only [List.lookup_cons, unequal]
      exact ih

/-- Resolve the actual named addresses and take the source decoder's final ordered sorts. -/
theorem source_at_of_resolved {plan : DecodedPlan} {term : Usize → Pat}
    {nodes final : List Instruction} {calls : List Fixup} {target : Target}
    (program : Program) (query : Rel) (roots : List (Name × Nat))
    (records : FixupsAt calls nodes) (resolved : ResolvedPrefix target calls nodes final calls.length)
    (decoded : DecodesTape plan term final) (sorts : plan.sorts = program.sorts)
    (directory : ∀ decl, ((target decl).getD 0#usize).val = (roots.lookup decl).getD 0)
    (body : plan.body = fun decl => (roots.lookup decl).getD 0)
    (empty : nodes[0]? = some .Empty)
    (queryOpen : OpenEncoded term nodes calls plan.root (Optimized.compileGraph query))
    (bodies : BodiesAt term nodes calls program.defs roots) : plan.SourceAt program query := by
  have seam : FutureTape plan term nodes calls :=
    .of_resolved records resolved (fun decl => by rw [directory, body]) decoded
  exact ⟨sorts, queryOpen plan seam, fun decl => by
    rw [body, ProgramOf.body]
    exact (bodies.lookup (.empty empty) decl) plan seam⟩

end RwLogVerified.GraphCallFixups
