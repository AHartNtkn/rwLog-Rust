import RwLogVerified.FailureSession
import RwLogVerified.ProducerStreamsInit

/-! A bounded store of independently checked source exclusions. -/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog RwLog.Optimized

namespace RwLogVerified.FailureStore

open FailureSession (Pins pins pins_spec EvidenceAt view_spec view_at PermitAt permit_spec ChangeAt Installs DeclineAt)
open Optimized.FailureReplay (Snapshot Mask PossibleIn)
open FailureReplay (SnapshotAt)

abbrev Store := failure_store.FailureStore
abbrev Evidence := failure_session.Evidence

structure StoreAt (snapshot : Snapshot 2 U32) (state : Store) : Prop where
  table : SnapshotAt (FailureCapture.view state.captured) snapshot
  capacity : state.lemmas.val.length ≤ state.capacity.val
  checked : ∀ entry ∈ state.lemmas.val, EvidenceAt entry snapshot

def SourceAt (encode : Sym → Option U32) (q : Rel) (state : Store) : Prop :=
  ∃ snapshot : Snapshot 2 U32, FailureReplaySource.compile encode 0 q = some snapshot ∧ StoreAt snapshot state

def retainedProofRecords (state : Store) : Nat :=
  (state.lemmas.val.map fun entry => entry.certificate.val.length).sum

private theorem proof_records {snapshot : Snapshot 2 U32} (entries : List Evidence)
    (checked : ∀ evidence ∈ entries, EvidenceAt evidence snapshot) :
    (entries.map fun entry => entry.certificate.val.length).sum = entries.length * snapshot.entries.length := by
  induction entries with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨proof, hproof, hcomplete⟩ := checked head List.mem_cons_self
    have hhead : head.certificate.val.length = snapshot.entries.length := by
      simpa only [Vec.deref, Slice.from_val] using hproof.length_eq.trans hcomplete.length_eq.symm
    have htail := ih (fun e hm => checked e (List.mem_cons_of_mem _ hm))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, hhead, htail, Nat.add_comm]

/-- Every live slot retains one proof row per captured entry. -/
theorem retained_proof_bound {snapshot : Snapshot 2 U32} {state : Store} (hs : StoreAt snapshot state) :
    retainedProofRecords state ≤ state.capacity.val * snapshot.entries.length := by
  rw [retainedProofRecords, proof_records _ hs.checked]
  exact Nat.mul_le_mul_right _ hs.capacity

theorem snapshot_spec (state : Store) :
    state.snapshot ⦃ out => out = FailureCapture.view state.captured ⦄ :=
  FailureCapture.snapshot_spec state.captured

theorem new_spec (scope : failure_session.Scope) (captured : failure_capture.Captured) (capacity : Usize)
    {encode : Sym → Option U32} {q : Rel} (hSource : FailureCapture.CapturedAt encode q captured) :
    failure_store.FailureStore.new scope captured capacity ⦃ result =>
      match result with
      | .CapacityLimit original => original = captured ∧ ProducerStreams.maxSlots < capacity.val
      | .Ready state => state.source = scope ∧ state.captured = captured ∧ state.capacity = capacity ∧
          state.lemmas.val = [] ∧ capacity.val ≤ ProducerStreams.maxSlots ∧ SourceAt encode q state ⦄ := by
  obtain ⟨snapshot, hsource, htable⟩ := hSource
  unfold failure_store.FailureStore.new failure_store.MAX_LEMMAS
  step with ProducerStreams.max_slots_spec as ⟨limit, hlimit⟩
  split
  · rw [WP.spec_ok]
    exact ⟨rfl, by scalar_tac⟩
  · rw [WP.spec_ok]
    exact ⟨rfl, rfl, rfl, rfl, by scalar_tac, snapshot, hsource, htable,
      Nat.zero_le _, fun _ impossible => by simp [Vec.new] at impossible⟩

def Fits (mask : Pins) (grade : Usize) (entry : Evidence) : Prop :=
  grade.val ≤ entry.grade.val ∧ Mask.Implies (pins mask) (pins entry.mask)


def NoHitBefore (lemmas : Slice Evidence) (mask : Pins) (grade : Usize) (limit : Nat) : Prop :=
  ∀ i entry, i < limit → lemmas.val[i]? = some entry → ¬ Fits mask grade entry

structure ScanAt (lemmas : Slice Evidence) (mask : Pins) (grade : Usize) (fuel : Nat)
    (status : failure_store.ProbeStatus) (examined charged : Nat) : Prop where
  count : charged = 4 * examined
  room : charged ≤ fuel
  within : examined ≤ lemmas.val.length
  outcome : match status with
    | .Hit slot => examined = slot.val + 1 ∧ NoHitBefore lemmas mask grade slot.val ∧
        ∃ entry, lemmas.val[slot.val]? = some entry ∧ Fits mask grade entry
    | .Miss => examined = lemmas.val.length ∧ NoHitBefore lemmas mask grade examined
    | .WorkLimit => examined < lemmas.val.length ∧ fuel < charged + 4 ∧
        NoHitBefore lemmas mask grade examined
    | .WrongScope => False

private theorem noHit_succ {lemmas : Slice Evidence} {mask : Pins} {grade : Usize} {index : Nat}
    {entry : Evidence} (prior : NoHitBefore lemmas mask grade index)
    (hentry : lemmas.val[index]? = some entry) (hmiss : ¬ Fits mask grade entry) :
    NoHitBefore lemmas mask grade (index + 1) := by
  intro j matched hj hfound
  by_cases hl : j < index
  · exact prior j matched hl hfound
  · obtain rfl : j = index := by omega
    cases Option.some.inj (hfound.symm.trans hentry)
    exact hmiss

private theorem scan_loop_spec (table : failure_replay.Snapshot) (snapshot : Snapshot 2 U32)
    (htable : SnapshotAt table snapshot) (lemmas : Slice Evidence)
    (hlemmas : ∀ entry ∈ lemmas.val, EvidenceAt entry snapshot)
    (mask : Pins) (grade fuel : Usize) :
    failure_store.scan_loop table.parameters table.entries lemmas mask grade fuel 0#usize fuel
      ⦃ status examined charged => ScanAt lemmas mask grade fuel.val status examined.val charged.val ⦄ := by
  cases table with
  | mk parameters entries =>
    unfold failure_store.scan_loop
    apply loop.spec_decr_nat (fun state : Usize × Usize => lemmas.val.length - state.1.val)
      (fun state : Usize × Usize => state.1.val ≤ lemmas.val.length ∧
        state.2.val + 4 * state.1.val = fuel.val ∧ NoHitBefore lemmas mask grade state.1.val)
    · rintro ⟨index, remaining⟩ ⟨hlen, hpaid, hn⟩
      unfold failure_store.scan_loop.body
      dsimp only at hlen hpaid hn ⊢
      split
      · rename_i hindex
        have hi : index.val < lemmas.val.length := hindex
        split
        · rename_i hlimit
          step with Usize.sub_spec (x := fuel) (y := remaining) (by scalar_tac) as ⟨spent, hspent⟩
          exact ⟨by omega, by omega, hlen, hi, by scalar_tac, hn⟩
        · rename_i hlimit
          step with Slice.index_usize_spec lemmas index hi as ⟨entry, hentry⟩
          have hfind : lemmas.val[index.val]? = some entry := by
            rw [List.getElem?_eq_getElem hi, hentry]
          have hAt := hlemmas entry (List.mem_of_getElem? hfind)
          step with view_spec entry ⟨parameters, entries⟩ as ⟨verified, hverified⟩
          subst verified
          obtain ⟨ex, hex, hmask, hgrade⟩ := view_at htable hAt
          simp only [lift, bind_ok]
          step with FailureReplay.probe_spec _ snapshot ex hex mask.to_slice (pins mask)
            (pins_spec mask) grade 3#usize as ⟨checked, hchecked⟩
          rw [ite_eq_left (by decide : 2 + 1 ≤ (3 : Nat))] at hchecked
          generalize hb : Optimized.FailureReplay.checkReuse ex (pins mask) grade.val = bit at hchecked
          have hbit : checked.answer = some bit := hchecked.1
          have hfit : bit = true ↔ Fits mask grade entry := by
            simp only [← hb, Optimized.FailureReplay.checkReuse_exact, hmask, hgrade, Fits]
          step with Usize.sub_spec (x := remaining) (y := 4#usize) (by scalar_tac) as ⟨left, hleft⟩
          have hindexRoom : index.val < Usize.max := hi.trans_le lemmas.length_ineq
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
          have hi' : next.val = index.val + 1 := by scalar_tac
          rw [hbit]
          cases bit with
          | true =>
            simp only [ite_true]
            step with Usize.sub_spec (x := fuel) (y := left) (by scalar_tac) as ⟨spent, hspent⟩
            exact ⟨by omega, by omega, by omega, hi', hn, entry, hfind, hfit.mp rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
            have hmiss : ¬ Fits mask grade entry := fun fit => Bool.noConfusion (hfit.mpr fit)
            refine ⟨by omega, ?_, hi'.symm ▸ noHit_succ hn hfind hmiss, ?_⟩
            · have hreserve : left.val + 4 = remaining.val := by scalar_tac
              omega
            · omega
      · rename_i hmiss
        have htotal : index.val = lemmas.val.length := by scalar_tac
        step with Usize.sub_spec (x := fuel) (y := remaining) (by scalar_tac) as ⟨spent, hspent⟩
        exact ⟨by omega, by omega, hlen, htotal, hn⟩
    · exact ⟨Nat.zero_le _, by scalar_tac, fun _ _ hi => by scalar_tac⟩

theorem scan_spec (table : failure_replay.Snapshot) (snapshot : Snapshot 2 U32)
    (htable : SnapshotAt table snapshot) (lemmas : Slice Evidence)
    (hlemmas : ∀ entry ∈ lemmas.val, EvidenceAt entry snapshot)
    (mask : Pins) (grade fuel : Usize) :
    failure_store.scan table lemmas mask grade fuel ⦃ report =>
      ScanAt lemmas mask grade fuel.val report.status report.examined.val report.charged.val ⦄ := by
  unfold failure_store.scan
  step with scan_loop_spec table snapshot htable lemmas hlemmas mask grade fuel as ⟨status, examined, spent, hs⟩
  exact hs

/-- Scoped lookup accounts one paid scope check and four units per admitted
lemma. A started scan either hits the first applicable entry or reports
the exact examined prefix. -/
structure ProbeAt (state : Store) (request : failure_session.Scope) (mask : Pins) (grade fuel : Usize)
    (report : failure_store.Probe) : Prop where
  budget : report.charged.val ≤ fuel.val
  route :
    (request = state.source ∧ 0 < fuel.val ∧ report.charged.val = 1 + 4 * report.examined.val ∧
      ScanAt state.lemmas.deref mask grade (fuel.val - 1) report.status report.examined.val
        (report.charged.val - 1)) ∨
    (¬ (request = state.source ∧ 0 < fuel.val) ∧ report.examined.val = 0 ∧
      report.charged.val ≤ 1 ∧ (report.status = .WorkLimit ∨ report.status = .WrongScope))

theorem probe_spec (state : Store) (snapshot : Snapshot 2 U32) (hstate : StoreAt snapshot state)
    (request : failure_session.Scope) (mask : Pins) (grade fuel : Usize) :
    state.probe request mask grade fuel ⦃ ProbeAt state request mask grade fuel ⦄ := by
  unfold failure_store.FailureStore.probe
  step with permit_spec state.source request fuel as ⟨permission, hpermit⟩
  cases permission with
  | Declined update =>
    dsimp only
    rcases hpermit.2.2.2 with hstatus | hstatus <;> rw [hstatus, WP.spec_ok]
    · exact ⟨hpermit.1, Or.inr ⟨hpermit.2.2.1, rfl, hpermit.2.1, Or.inl rfl⟩⟩
    · exact ⟨hpermit.1, Or.inr ⟨hpermit.2.2.1, rfl, hpermit.2.1, Or.inr rfl⟩⟩
  | Ready remaining =>
    obtain ⟨hscope, hremaining⟩ := hpermit
    step with snapshot_spec state as ⟨table, htable⟩
    have hm : ∀ entry ∈ state.lemmas.deref.val, EvidenceAt entry snapshot := by
      simpa only [Vec.deref, Slice.from_val] using hstate.checked
    step with scan_spec table snapshot (htable.symm ▸ hstate.table) state.lemmas.deref hm mask grade remaining
      as ⟨scanned, hscan⟩
    have hwork := hscan.room
    step with Usize.add_spec (x := 1#usize) (y := scanned.charged) (by scalar_tac) as ⟨spent, hspent⟩
    refine ⟨by scalar_tac, Or.inl ⟨hscope, by omega, ?_, ?_⟩⟩
    · have hc := hscan.count
      dsimp only
      scalar_tac
    · have hcap : remaining.val = fuel.val - 1 := by omega
      have hcost : scanned.charged.val = spent.val - 1 := by scalar_tac
      simpa only [← hcap, ← hcost] using hscan

theorem ProbeAt.hit {state : Store} {request : failure_session.Scope} {mask : Pins} {grade fuel : Usize}
    {report : failure_store.Probe} (h : ProbeAt state request mask grade fuel report) {slot : Usize}
    (hhit : report.status = .Hit slot) :
    request = state.source ∧
      ∃ entry, state.lemmas.val[slot.val]? = some entry ∧ Fits mask grade entry := by
  rcases h.route with ⟨hscope, _, _, hscan⟩ | ⟨_, _, _, hbad⟩
  · have hm := hscan.outcome
    rw [hhit] at hm
    exact ⟨hscope, by simpa only [Vec.deref, Slice.from_val] using hm.2.2⟩
  · rw [hhit] at hbad
    simp at hbad

/-- A positive native lookup excludes the corresponding masked graded
source slice. Limits and misses carry no negative source conclusion. -/
theorem probe_source_empty_spec (state : Store) (request : failure_session.Scope)
    (mask : Pins) (grade fuel : Usize) {encode : Sym → Option U32} {q : Rel} {label : U32 → Sym}
    (hsource : SourceAt encode q state) (hkeys : ∀ n code, encode n = some code → label code = n)
    (hinj : Function.Injective label) (P : Program) :
    state.probe request mask grade fuel ⦃ report => ProbeAt state request mask grade fuel report ∧
      ∀ slot, report.status = .Hit slot → request = state.source ∧
        levelPairs P grade.val q ∩ {pair | ∃ v, Mask.Accepts (pins mask) v ∧ FailureReplaySource.observe label v = pair} = ∅ ⦄ := by
  obtain ⟨snapshot, hcompiled, hs⟩ := hsource
  have bridge := FailureReplaySource.compile_sourceBridge hkeys hinj P q 0 hcompiled
  refine WP.spec_mono (probe_spec state snapshot hs request mask grade fuel) ?_
  intro report hr
  refine ⟨hr, fun slot hh => ?_⟩
  obtain ⟨hscope, entry, hlookup, hfit⟩ := hr.hit hh
  obtain ⟨ex, _, hm, hg⟩ := view_at hs.table (hs.checked entry (List.mem_of_getElem? hlookup))
  have accepted : Optimized.FailureReplay.checkReuse ex (pins mask) grade.val = true := by
    rw [Optimized.FailureReplay.checkReuse_exact, hm, hg]
    exact hfit
  exact ⟨hscope, Optimized.FailureReplay.checkReuse_source_empty bridge accepted⟩

private def SetupAt (source request : failure_session.Scope) (fuel : Usize) :
    failure_store.Setup → Prop
  | .Ready remaining => request = source ∧ remaining.val + 2 = fuel.val
  | .Declined update => update.charged.val ≤ fuel.val ∧
      ∃ status, update.status = .Declined status ∧ status ≠ .Witness

private theorem setup_spec (source request : failure_session.Scope) (fuel : Usize) :
    failure_store.prepare_update source request fuel ⦃ SetupAt source request fuel ⦄ := by
  unfold failure_store.prepare_update
  step with permit_spec source request fuel as ⟨permission, hp⟩
  cases permission with
  | Declined update =>
    rw [WP.spec_ok]
    refine ⟨hp.1, update.status, rfl, ?_⟩
    rcases hp.2.2.2 with hw | hw <;> rw [hw] <;> simp
  | Ready remaining =>
    obtain ⟨hscope, hremaining⟩ := hp
    dsimp only
    split
    · rw [WP.spec_ok]
      exact ⟨by scalar_tac, .Paused, rfl, by simp⟩
    · step with Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac) as ⟨left, hleft⟩
      exact ⟨hscope, by scalar_tac⟩

private theorem full_append_spec (slot length capacity : Usize) :
    failure_store.full_append slot length capacity ⦃ full =>
      full = true ↔ slot.val = length.val ∧ length.val = capacity.val ⦄ := by
  unfold failure_store.full_append
  by_cases h : slot = length
  · subst slot
    rw [ite_eq_left rfl, WP.spec_ok]
    simp only [decide_eq_true_eq, true_and]
    exact ⟨congrArg (fun n : Usize => n.val), UScalar.eq_of_val_eq⟩
  · rw [ite_eq_right h, WP.spec_ok]
    simp [show slot.val ≠ length.val from fun hv => h (UScalar.eq_of_val_eq hv)]

def Placement (before after : Store) (slot : Usize) (entry : Evidence) : failure_store.Edit → Prop
  | .Appended position => position = slot ∧ slot.val = before.lemmas.val.length ∧
      after.lemmas.val = before.lemmas.val ++ [entry]
  | .Replaced position => position = slot ∧ slot.val < before.lemmas.val.length ∧
      after.lemmas.val = before.lemmas.val.set slot.val entry
  | _ => False

def Installed : failure_store.Edit → Bool
  | .Appended _ | .Replaced _ => true
  | _ => false

def SourceRetained (before after : Store) : Prop :=
  after.source = before.source ∧ after.captured = before.captured ∧ after.capacity = before.capacity

private theorem checked_of_placement {snapshot : Snapshot 2 U32} {before after : Store}
    {slot : Usize} {entry : Evidence} {status : failure_store.Edit}
    (hs : StoreAt snapshot before) (he : EvidenceAt entry snapshot) (hkeep : SourceRetained before after)
    (hlegal : slot.val = before.lemmas.val.length → before.lemmas.val.length < before.capacity.val)
    (hw : Placement before after slot entry status) : StoreAt snapshot after := by
  refine ⟨hkeep.2.1.symm ▸ hs.table, ?_, ?_⟩
  · rw [hkeep.2.2]
    cases status with
    | Appended position =>
      rw [hw.2.2, List.length_append]
      have hc := hlegal hw.2.1
      simp only [List.length_singleton]
      omega
    | Replaced position => rw [hw.2.2, List.length_set]; exact hs.capacity
    | _ => exact hw.elim
  · intro e hm
    cases status with
    | Appended _ =>
      rw [hw.2.2, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hs.checked e hm
      · exact (List.mem_singleton.mp hm).symm ▸ he
    | Replaced _ =>
      rw [hw.2.2] at hm
      rcases List.mem_or_eq_of_mem_set hm with hm | rfl
      · exact hs.checked e hm
      · exact he
    | _ => exact hw.elim

private theorem install_spec (state : Store) (slot : Usize) (entry : Evidence) (charged : Usize)
    (hslot : slot.val ≤ state.lemmas.val.length)
    (hcap : slot.val = state.lemmas.val.length → state.lemmas.val.length < state.capacity.val) :
    state.install slot entry charged ⦃ update after =>
      update.charged = charged ∧ SourceRetained state after ∧ Placement state after slot entry update.status ⦄ := by
  unfold failure_store.FailureStore.install
  dsimp only
  split
  · rename_i he
    have hEq : slot.val = state.lemmas.val.length := by scalar_tac
    have hRoom := hcap hEq
    step with Vec.push_spec state.lemmas entry (by scalar_tac) as ⟨lemmas, hl⟩
    exact ⟨⟨rfl, rfl, rfl⟩, rfl, hEq, hl⟩
  · rename_i he
    have hi : slot.val < state.lemmas.val.length := by scalar_tac
    simp only [Vec.index_mut_slice_index]
    step with Vec.index_mut_usize_spec state.lemmas slot hi as ⟨_, write, _, hwrite⟩
    refine ⟨⟨rfl, rfl, rfl⟩, rfl, hi, ?_⟩
    rw [hwrite, Vec.set_val_eq]

def EditEffect (snapshot : Snapshot 2 U32) (before after : Store) (request : failure_session.Scope)
    (slot : Usize) (mask : Pins) (grade : Option Usize) (status : failure_store.Edit) : Prop :=
  if Installed status then
    request = before.source ∧ ∃ entry, entry.mask = mask ∧ grade = some entry.grade ∧ EvidenceAt entry snapshot ∧
      Placement before after slot entry status
  else
    match status with
    | .Declined .Witness => after = before ∧ request = before.source ∧
        ∃ g, grade = some g ∧ PossibleIn snapshot.entries g.val (pins mask)
    | _ => after = before

structure UpdateAt (snapshot : Snapshot 2 U32) (before after : Store) (request : failure_session.Scope)
    (slot : Usize) (mask : Pins) (grade : Option Usize) (fuel : Usize) (update : failure_store.Update) : Prop where
  budget : update.charged.val ≤ fuel.val
  kept : SourceRetained before after
  valid : StoreAt snapshot after
  effect : EditEffect snapshot before after request slot mask grade update.status

private theorem update_denied {snapshot : Snapshot 2 U32} {state : Store} {request : failure_session.Scope}
    {slot : Usize} {mask : Pins} {grade : Option Usize} {fuel : Usize}
    {update : failure_store.Update} (hs : StoreAt snapshot state)
    (denied : SetupAt state.source request fuel (.Declined update)) :
    UpdateAt snapshot state state request slot mask grade fuel update := by
  obtain ⟨hspent, status, he, hn⟩ := denied
  refine ⟨hspent, ⟨rfl, rfl, rfl⟩, hs, ?_⟩
  rw [he]
  cases status <;> first | exact rfl | exact (hn rfl).elim

private theorem update_declined {snapshot : Snapshot 2 U32} {state : Store} {request : failure_session.Scope}
    {slot : Usize} {mask : Pins} {grade : Option Usize} {g fuel charged : Usize} {status : failure_session.UpdateStatus}
    (hs : StoreAt snapshot state) (hgrade : grade = some g) (hscope : request = state.source)
    (hcharged : charged.val ≤ fuel.val) (hdecline : DeclineAt snapshot (pins mask) g.val status) :
    UpdateAt snapshot state state request slot mask grade fuel ⟨.Declined status, charged⟩ := by
  refine ⟨hcharged, ⟨rfl, rfl, rfl⟩, hs, ?_⟩
  cases status
  case Stored => exact hdecline.elim
  case Witness => exact ⟨rfl, hscope, g, hgrade, hdecline⟩
  all_goals rfl

private theorem update_installed {snapshot : Snapshot 2 U32} {before after : Store} {request : failure_session.Scope}
    {slot : Usize} {mask : Pins} {grade : Option Usize} {fuel : Usize} {report : failure_store.Update}
    {entry : Evidence} (hb : StoreAt snapshot before) (hscope : request = before.source)
    (hcap : slot.val = before.lemmas.val.length → before.lemmas.val.length < before.capacity.val)
    (hcharge : report.charged.val ≤ fuel.val) (hm : entry.mask = mask) (hg : grade = some entry.grade)
    (hcheck : EvidenceAt entry snapshot) (hkeep : SourceRetained before after)
    (hwrite : Placement before after slot entry report.status) :
    UpdateAt snapshot before after request slot mask grade fuel report := by
  refine ⟨hcharge, hkeep, checked_of_placement hb hcheck hkeep hcap hwrite, ?_⟩
  have he : Installed report.status := by
    cases h : report.status <;> rw [h] at hwrite
    all_goals trivial
  unfold EditEffect
  rw [ite_eq_left he]
  exact ⟨hscope, entry, hm, hg, hcheck, hwrite⟩

/-- Admission replaces exactly one requested slot or appends at the end.
Every incomplete check, refusal, or source witness leaves the store intact. -/
theorem learn_at_spec (state : Store) (snapshot : Snapshot 2 U32) (hs : StoreAt snapshot state)
    (request : failure_session.Scope) (slot : Usize) (mask : Pins) (grade fuel : Usize) :
    state.learn_at request slot mask grade fuel ⦃ update after =>
      UpdateAt snapshot state after request slot mask (some grade) fuel update ⦄ := by
  unfold failure_store.FailureStore.learn_at
  step with setup_spec state.source request fuel as ⟨setup, hsetup⟩
  cases setup with
  | Declined update => exact (WP.spec_ok _).mpr (update_denied hs hsetup)
  | Ready remaining =>
    obtain ⟨hscope, hremaining⟩ := hsetup
    dsimp only
    split
    · exact (WP.spec_ok _).mpr ⟨by scalar_tac, ⟨rfl, rfl, rfl⟩, hs, rfl⟩
    · rename_i hslt
      have hslot : slot.val ≤ state.lemmas.val.length := by scalar_tac
      step with full_append_spec slot state.lemmas.len state.capacity as ⟨full, hfull⟩
      cases full
      · simp only [Bool.false_eq_true, ite_false]
        have hcap : slot.val = state.lemmas.val.length → state.lemmas.val.length < state.capacity.val := by
          intro heq
          by_contra hbad
          have hcapacity := hs.capacity
          have he : state.lemmas.val.length = state.capacity.val := by omega
          exact Bool.noConfusion (hfull.mpr ⟨heq, he⟩)
        step with snapshot_spec state as ⟨table, htable⟩
        step with FailureSession.learn_spec table snapshot (htable.symm ▸ hs.table) mask grade remaining
          as ⟨change, spent, hspent, hchange⟩
        step with Usize.add_spec (x := 2#usize) (y := spent) (by scalar_tac) as ⟨charged, hcharged⟩
        have hbudget : charged.val ≤ fuel.val := by scalar_tac
        cases change with
        | ReuseCertificate =>
          obtain ⟨_, impossible, _⟩ := hchange
          cases impossible
        | Install certificate =>
          step with install_spec state slot ⟨mask, grade, certificate⟩ charged hslot hcap
            as ⟨report, after, hcharge, hkeep, hw⟩
          exact update_installed (entry := ⟨mask, grade, certificate⟩) hs hscope hcap
            (hcharge.symm ▸ hbudget) rfl rfl hchange hkeep hw
        | Declined status =>
          exact (WP.spec_ok _).mpr (update_declined hs rfl hscope hbudget hchange)
      · simp only [ite_true, WP.spec_ok]
        exact ⟨by scalar_tac, ⟨rfl, rfl, rfl⟩, hs, rfl⟩

def storedGrade (state : Store) (slot : Usize) : Option Usize :=
  state.lemmas.val[slot.val]?.map (·.grade)

def Promotion (before : Store) (slot : Usize) (mask : Pins) (report : failure_store.Update) : Prop :=
  Installed report.status → report.status = .Replaced slot ∧
    ∃ old, before.lemmas.val[slot.val]? = some old ∧ Mask.Implies (pins old.mask) (pins mask)

/-- Successful promotion retains the same grade, checks a weaker premise
mask, and preserves every slot other than the one being promoted. -/
theorem weaken_at_spec (state : Store) (snapshot : Snapshot 2 U32) (hs : StoreAt snapshot state)
    (request : failure_session.Scope) (slot : Usize) (mask : Pins) (fuel : Usize) :
    state.try_weaken_at request slot mask fuel ⦃ report after =>
      UpdateAt snapshot state after request slot mask (storedGrade state slot) fuel report ∧
        Promotion state slot mask report ⦄ := by
  unfold failure_store.FailureStore.try_weaken_at
  step with setup_spec state.source request fuel as ⟨setup, hsetup⟩
  cases setup with
  | Declined update =>
    refine (WP.spec_ok _).mpr ⟨update_denied hs hsetup, ?_⟩
    obtain ⟨_, status, he, _⟩ := hsetup
    rw [Promotion, he]
    exact fun impossible => Bool.noConfusion impossible
  | Ready remaining =>
    obtain ⟨hscope, hremaining⟩ := hsetup
    dsimp only
    split
    · exact (WP.spec_ok _).mpr ⟨⟨by scalar_tac, ⟨rfl, rfl, rfl⟩, hs, rfl⟩,
        fun impossible => Bool.noConfusion impossible⟩
    · rename_i hslot
      have hi : slot.val < state.lemmas.val.length := by scalar_tac
      have hcap : slot.val = state.lemmas.val.length → state.lemmas.val.length < state.capacity.val :=
        fun he => (Nat.ne_of_lt hi he).elim
      step with Vec.index_usize_spec state.lemmas slot hi as ⟨old, hold⟩
      have hlookup : state.lemmas.val[slot.val]? = some old := by
        rw [List.getElem?_eq_getElem hi, hold]
      have hgrade : storedGrade state slot = some old.grade := by simp [storedGrade, hlookup]
      have hchecked := hs.checked old (List.mem_of_getElem? hlookup)
      step with snapshot_spec state as ⟨table, htable⟩
      step with FailureSession.weaken_spec table snapshot (htable.symm ▸ hs.table) old hchecked mask remaining
        as ⟨change, spent, hspent, hchange, himplies⟩
      step with Usize.add_spec (x := 2#usize) (y := spent) (by scalar_tac) as ⟨charged, hcharged⟩
      have hbudget : charged.val ≤ fuel.val := by scalar_tac
      cases change with
      | ReuseCertificate =>
        obtain ⟨cert, hcert, hcertified⟩ := hchange
        have he := Option.some.inj hcert
        subst cert
        step with Vec.index_mut_usize_spec state.lemmas slot hi as ⟨current, write, hcurrent, hwrite⟩
        have hsame : current = old := hcurrent.trans hold.symm
        rw [hsame]
        have hinstalled : Placement state {state with lemmas := write {old with mask}}
            slot {old with mask} (.Replaced slot) := ⟨rfl, hi, by rw [hwrite, Vec.set_val_eq]⟩
        exact ⟨update_installed (entry := {old with mask}) hs hscope hcap hbudget
          rfl hgrade hcertified ⟨rfl, rfl, rfl⟩ hinstalled,
          fun _ => ⟨rfl, old, hlookup, himplies trivial⟩⟩
      | Install certificate =>
        step with install_spec state slot {old with mask, certificate} charged hi.le hcap
          as ⟨report, after, hcharge, hkeep, hwrite⟩
        refine ⟨update_installed (entry := {old with mask, certificate}) hs hscope hcap
          (hcharge.symm ▸ hbudget) rfl hgrade hchange hkeep hwrite, ?_⟩
        intro hinstalled
        have he : report.status = .Replaced slot := by
          cases hstatus : report.status <;> rw [hstatus] at hwrite
          case Appended => exact (Nat.ne_of_lt hi hwrite.2.1).elim
          case Replaced position => rw [hwrite.1]
          all_goals exact hwrite.elim
        exact ⟨he, old, hlookup, himplies trivial⟩
      | Declined status =>
        exact (WP.spec_ok _).mpr ⟨update_declined hs hgrade hscope hbudget hchange,
          fun impossible => Bool.noConfusion impossible⟩

theorem UpdateAt.source {snapshot : Snapshot 2 U32} {before after : Store} {request : failure_session.Scope}
    {slot : Usize} {mask : Pins} {grade : Option Usize} {fuel : Usize} {report : failure_store.Update}
    {encode : Sym → Option U32} {q : Rel} (h : UpdateAt snapshot before after request slot mask grade fuel report)
    (compiled : FailureReplaySource.compile encode 0 q = some snapshot) : SourceAt encode q after :=
  ⟨snapshot, compiled, h.valid⟩

/-- The ordinary source witness reported by a paid failed learning attempt
retains its original grade and premises. It never mutates the proof store. -/
theorem UpdateAt.source_witness {snapshot : Snapshot 2 U32} {before after : Store}
    {request : failure_session.Scope} {slot : Usize} {mask : Pins} {grade : Option Usize} {fuel : Usize}
    {report : failure_store.Update} {P : Program} {q : Rel}
    {observe : Optimized.FailureReplay.Assignment 2 U32 → GTerm × GTerm}
    (h : UpdateAt snapshot before after request slot mask grade fuel report)
    (hwitness : report.status = .Declined .Witness)
    (bridge : Optimized.FailureReplay.SourceBridge snapshot P q observe) :
    after = before ∧ request = before.source ∧ ∃ g, grade = some g ∧ ∃ values,
      Mask.Accepts (pins mask) values ∧ observe values ∈ levelPairs P g.val q := by
  have he := h.effect
  rw [hwitness] at he
  obtain ⟨heq, hscope, g, hgrade, values, hmask, hpossible⟩ := he
  exact ⟨heq, hscope, g, hgrade, values, hmask, (bridge.exactAt _ _).mp hpossible⟩

end RwLogVerified.FailureStore
