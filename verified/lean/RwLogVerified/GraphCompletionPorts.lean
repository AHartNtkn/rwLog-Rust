import RwLogVerified.GraphCompletionLayers
import RwLogVerified.GraphAdapterState

/-! The native call-port preparation preserves every prior term and records the
four exact variable handles used when a completed layer crosses scopes. -/

open Aeneas Aeneas.Std Result ControlFlow alloc.vec rwlog_graph RwLog

namespace RwLogVerified.GraphCompletionPorts

open ArenaInterning GraphCompletionLayers GraphAdapterState GraphSpanDriver
open GraphCallFixups (CallOffsetsFit)

private structure ArenaAt {S : Type} (lookup : S → Node → Option Usize)
    (nodes : Vec Node) (state : S) (widths : Vec (Option Usize)) : Prop where
  indexed : IndexAt id nodes.val (lookup state)
  ranked : Ranked nodes.val
  widthsAt : WidthIndex nodes.val widths.val

def SlotAt (nodes : List Node) (address : Usize) (slot : Nat) : Prop :=
  ∃ raw : Usize, raw.val = slot ∧ nodes[address.val]? = some (.Var raw)

structure StoredPorts (nodes : List Node) (ports : cut_scope.Ports) (left right : Nat) : Prop where
  innerLeft : SlotAt nodes ports.inner_left 0
  outerLeft : SlotAt nodes ports.outer_left (left + 2)
  innerRight : SlotAt nodes ports.inner_right 1
  outerRight : SlotAt nodes ports.outer_right (right + 2)

private theorem SlotAt.extend {before after : List Node} {address : Usize} {slot : Nat}
    (known : SlotAt before address slot) (kept : before <+: after) : SlotAt after address slot := by
  obtain ⟨raw, same, read⟩ := known
  obtain ⟨suffix, rfl⟩ := kept
  exact ⟨raw, same, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1).trans read⟩

private theorem StoredPorts.extend {before after : List Node} {ports : cut_scope.Ports} {left right : Nat}
    (known : StoredPorts before ports left right) (kept : before <+: after) :
    StoredPorts after ports left right :=
  ⟨known.innerLeft.extend kept, known.outerLeft.extend kept,
    known.innerRight.extend kept, known.outerRight.extend kept⟩

theorem StoredPorts.decoded {nodes : List Node} {ports : cut_scope.Ports} {left right : Nat}
    (known : StoredPorts nodes ports left right) (term : Usize → Pat)
    (decodeVar : ∀ address (slot : Usize), nodes[address.val]? = some (.Var slot) → term address = .var slot.val) :
    PortTerms term ports left right := by
  have decode addresses slot (read : SlotAt nodes addresses slot) : term addresses = .var slot := by
    obtain ⟨raw, same, read⟩ := read
    simpa only [same] using decodeVar addresses raw read
  exact ⟨decode _ _ known.innerLeft, decode _ _ known.outerLeft,
    decode _ _ known.innerRight, decode _ _ known.outerRight⟩

private theorem intern_slot_spec {S : Type} (ops : interning.NodeIndex S)
    (lookup : S → Node → Option Usize) (exactOps : ExactNodeIndex ops lookup)
    (nodes : Vec Node) (state : S) (widths : Vec (Option Usize)) (slot : Usize)
    (live : ArenaAt lookup nodes state widths) (room : nodes.val.length < Usize.max) :
    interning.intern_scoped ops nodes state widths (.Var slot) ⦃ (address, next, st, ws) =>
      ArenaAt lookup next st ws ∧ SlotAt next.val address slot.val ∧
        nodes.val <+: next.val ∧ next.val.length ≤ nodes.val.length + 1 ⦄ := by
  have append := intern_scoped_spec ops lookup exactOps state nodes widths (.Var slot)
    live.indexed live.widthsAt live.ranked trivial (fun _ => room)
  apply WP.spec_mono append
  rintro ⟨address, next, st, ws⟩ ⟨indexed, ranked, read, kept, size, widthAt⟩
  refine ⟨⟨indexed, ranked, widthAt⟩, ⟨slot, rfl, read⟩, kept, ?_⟩
  split at size <;> omega

private def CallPrepared (nodes : List Node) (value : Option cut_scope.Ports) (left right : Nat) : Prop :=
  if left + 2 ≤ Usize.max ∧ right + 2 ≤ Usize.max then
    ∃ stored, value = some stored ∧ StoredPorts nodes stored left right
  else value = none

private theorem intern_ports_spec {S : Type} (ops : interning.NodeIndex S)
    (lookup : S → Node → Option Usize) (exactOps : ExactNodeIndex ops lookup)
    (nodes : Vec Node) (state : S) (widths : Vec (Option Usize)) (left right : Usize)
    (live : ArenaAt lookup nodes state widths) (room : nodes.val.length + 4 ≤ Usize.max) :
    cut_scope.intern_ports ops nodes state widths left right ⦃ (value, next, st, ws) =>
      ArenaAt lookup next st ws ∧ nodes.val <+: next.val ∧ next.val.length ≤ nodes.val.length + 4 ∧
        CallPrepared next.val value left.val right.val ⦄ := by
  unfold cut_scope.intern_ports
  simp only [lift, Std.bind_ok]
  have leftAdd := Usize.checked_add_bv_spec left 2#usize
  cases leftResult : Usize.checked_add left 2#usize with
  | none =>
    rw [WP.spec_ok]
    rw [leftResult] at leftAdd
    have absent : ¬ (left.val + 2 ≤ Usize.max ∧ right.val + 2 ≤ Usize.max) := by scalar_tac
    exact ⟨live, List.prefix_refl _, by omega, by simp [CallPrepared, absent]⟩
  | some outerLeft =>
    rw [leftResult] at leftAdd
    have rightAdd := Usize.checked_add_bv_spec right 2#usize
    cases rightResult : Usize.checked_add right 2#usize with
    | none =>
      rw [rightResult] at rightAdd
      have absent : ¬ (left.val + 2 ≤ Usize.max ∧ right.val + 2 ≤ Usize.max) := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨live, List.prefix_refl _, by omega, by simp [CallPrepared, absent]⟩
    | some outerRight =>
      rw [rightResult] at rightAdd
      have leftSlot : outerLeft.val = left.val + 2 := leftAdd.2.1
      have rightSlot : outerRight.val = right.val + 2 := rightAdd.2.1
      step with intern_slot_spec ops lookup exactOps nodes state widths 0#usize live (by omega)
        as ⟨il, n₁, s₁, w₁, live₁, innerLeft, ext₁, size₁⟩
      step with intern_slot_spec ops lookup exactOps n₁ s₁ w₁ outerLeft live₁ (by omega)
        as ⟨ol, n₂, s₂, w₂, live₂, outerLeftAt, ext₂, size₂⟩
      step with intern_slot_spec ops lookup exactOps n₂ s₂ w₂ 1#usize live₂ (by omega)
        as ⟨ir, n₃, s₃, w₃, live₃, innerRight, ext₃, size₃⟩
      step with intern_slot_spec ops lookup exactOps n₃ s₃ w₃ outerRight live₃ (by omega)
        as ⟨or, n₄, s₄, w₄, live₄, outerRightAt, ext₄, size₄⟩
      have fits : left.val + 2 ≤ Usize.max ∧ right.val + 2 ≤ Usize.max := by scalar_tac
      refine ⟨live₄, ((ext₁.trans ext₂).trans ext₃).trans ext₄, by omega, ?_⟩
      rw [CallPrepared, ite_eq_left fits]
      refine ⟨_, rfl, ?_⟩
      exact ⟨by simpa using SlotAt.extend innerLeft ((ext₂.trans ext₃).trans ext₄),
        by simpa only [leftSlot] using SlotAt.extend outerLeftAt (ext₃.trans ext₄),
        by simpa using SlotAt.extend innerRight ext₄,
        by simpa only [rightSlot] using outerRightAt⟩

private def PreparedAt (nodes : List Node) (value : Option cut_scope.Ports) : plan.Instruction → Prop
  | .Call _ left right => CallPrepared nodes value left.val right.val
  | _ => value = none

private theorem PreparedAt.extend {before after : List Node} {value : Option cut_scope.Ports}
    {code : plan.Instruction} (known : PreparedAt before value code) (kept : before <+: after) :
    PreparedAt after value code := by
  cases code with
  | Call _ left right =>
    change CallPrepared before value left.val right.val at known
    change CallPrepared after value left.val right.val
    unfold CallPrepared at known ⊢
    split
    · rename_i fits
      rw [ite_eq_left fits] at known
      obtain ⟨stored, same, slots⟩ := known
      exact ⟨stored, same, slots.extend kept⟩
    · rename_i absent
      rwa [ite_eq_right absent] at known
  | _ => exact known

private theorem prepare_at_spec {S : Type} (ops : interning.NodeIndex S)
    (lookup : S → Node → Option Usize) (exactOps : ExactNodeIndex ops lookup)
    (nodes : Vec Node) (state : S) (widths : Vec (Option Usize)) (code : plan.Instruction)
    (live : ArenaAt lookup nodes state widths) (room : nodes.val.length + 4 ≤ Usize.max) :
    cut_scope.prepare_at ops nodes state widths code ⦃ (value, next, st, ws) =>
      ArenaAt lookup next st ws ∧ nodes.val <+: next.val ∧ next.val.length ≤ nodes.val.length + 4 ∧
        PreparedAt next.val value code ⦄ := by
  cases code with
  | Call _ left right =>
    exact intern_ports_spec ops lookup exactOps nodes state widths left right live room
  | _ => exact (WP.spec_ok _).mpr ⟨live, List.prefix_refl _, by omega, rfl⟩

def PreparedPrefix (source : List plan.Instruction) (nodes : List Node)
    (ports : List (Option cut_scope.Ports)) : Prop :=
  ∀ (pc : Nat) code, pc < ports.length → source[pc]? = some code →
    ∃ value, ports[pc]? = some value ∧ PreparedAt nodes value code

private theorem PreparedPrefix.push {source : List plan.Instruction} {before after : List Node}
    {ports : List (Option cut_scope.Ports)} {code : plan.Instruction} {value : Option cut_scope.Ports}
    (prior : PreparedPrefix source before ports) (kept : before <+: after)
    (read : source[ports.length]? = some code) (prepared : PreparedAt after value code) :
    PreparedPrefix source after (ports ++ [value]) := by
  intro pc found within actual
  by_cases older : pc < ports.length
  · obtain ⟨old, atPort, matched⟩ := prior pc found older actual
    exact ⟨old, (List.getElem?_append_left older).trans atPort, matched.extend kept⟩
  · have endAt : pc = ports.length := by simp at within; omega
    subst pc
    have same := Option.some.inj (actual.symm.trans read)
    subst found
    exact ⟨value, List.getElem?_concat_length, prepared⟩

theorem PreparedPrefix.call_ports_at {source : List plan.Instruction} {nodes : List Node}
    {ports : List (Option cut_scope.Ports)} (known : PreparedPrefix source nodes ports)
    (size : ports.length = source.length) (fits : CallOffsetsFit source) (term : Usize → Pat)
    (decodeVar : ∀ address (slot : Usize), nodes[address.val]? = some (.Var slot) → term address = .var slot.val) :
    CallPortsAt term source ports := by
  intro pc target left right read
  have inside : pc < ports.length := size.symm ▸ (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨value, atPort, matched⟩ := known pc (.Call target left right) inside read
  change CallPrepared nodes value left.val right.val at matched
  rw [CallPrepared, ite_eq_left (fits pc target left right read)] at matched
  obtain ⟨stored, someAt, physical⟩ := matched
  exact ⟨stored, atPort.trans (congrArg some someAt), physical.decoded term decodeVar⟩

theorem PreparedPrefix.call_ports_at_of_storage {S : Type} (m : StorageModel S) (state : S)
    {source : List plan.Instruction} {ports : List (Option cut_scope.Ports)}
    (known : PreparedPrefix source (m.nodes state) ports) (size : ports.length = source.length)
    (fits : CallOffsetsFit source) (term : Usize → Pat) (decoded : DecodesTerms m.Rep state term) :
    CallPortsAt term source ports :=
  known.call_ports_at size fits term (fun address slot read => decoded address (.var slot.val) (.var read))

/-- Compile the call-port table with the same native term interner used by source lowering.
The original term arena is a prefix of the resulting arena and every issued call handle
reads the exact dense slot chosen by the Rust preparation pass. -/
theorem prepare_ports_spec {S : Type} (ops : interning.NodeIndex S)
    (lookup : S → Node → Option Usize) (exactOps : ExactNodeIndex ops lookup)
    (nodes : Vec Node) (state : S) (widths : Vec (Option Usize)) (source : Slice plan.Instruction)
    (indexed : IndexAt id nodes.val (lookup state)) (ranked : Ranked nodes.val)
    (widthIndex : WidthIndex nodes.val widths.val)
    (room : nodes.val.length + 4 * source.val.length ≤ Usize.max) :
    cut_scope.prepare_ports ops nodes state widths source ⦃ (ports, after, st, ws) =>
      IndexAt id after.val (lookup st) ∧ Ranked after.val ∧ WidthIndex after.val ws.val ∧
        nodes.val <+: after.val ∧ after.val.length ≤ nodes.val.length + 4 * source.val.length ∧
        ports.val.length = source.val.length ∧ PreparedPrefix source.val after.val ports.val ⦄ := by
  unfold cut_scope.prepare_ports cut_scope.prepare_ports_loop
  apply loop.spec_decr_nat
    (fun s : Vec Node × S × Vec (Option Usize) × Vec (Option cut_scope.Ports) × Usize =>
      source.val.length - s.2.2.2.2.val)
    (fun s => ArenaAt lookup s.1 s.2.1 s.2.2.1 ∧
      nodes.val <+: s.1.val ∧ s.1.val.length ≤ nodes.val.length + 4 * s.2.2.2.2.val ∧
      s.2.2.2.2.val ≤ source.val.length ∧ s.2.2.2.1.val.length = s.2.2.2.2.val ∧
      PreparedPrefix source.val s.1.val s.2.2.2.1.val)
  · rintro ⟨current, st, ws, ports, pc⟩ ⟨live, kept, bounded, within, count, prior⟩
    dsimp only at live kept bounded within count prior ⊢
    unfold cut_scope.prepare_ports_loop.body
    dsimp only
    split
    · have inside : pc.val < source.val.length := by scalar_tac
      have capacity : source.val.length ≤ Usize.max := source.property
      step with Slice.index_usize_spec source pc inside as ⟨cell, read⟩
      have atCell : source.val[pc.val]? = some cell := List.getElem?_eq_some_iff.mpr ⟨inside, read.symm⟩
      have available : current.val.length + 4 ≤ Usize.max := by omega
      step with prepare_at_spec ops lookup exactOps current st ws cell live available
        as ⟨value, newNodes, newState, newWidths, liveNext, grew, size, exactSlot⟩
      step with Vec.push_spec ports value (by omega) as ⟨nextPorts, appended⟩
      step with Usize.add_spec (x := pc) (y := 1#usize) (by scalar_tac) as ⟨next, advanced⟩
      have increment : next.val = pc.val + 1 := advanced
      refine ⟨liveNext, kept.trans grew, by omega, by omega, ?_, ?_, by omega⟩
      · simp [appended, count, increment]
      · rw [appended]
        exact prior.push grew (count.symm ▸ atCell) exactSlot
    · have full : pc.val = source.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨live.indexed, live.ranked, live.widthsAt, kept, by omega, count.trans full, prior⟩
  · simp [ArenaAt.mk indexed ranked widthIndex, Vec.with_capacity, PreparedPrefix]

end RwLogVerified.GraphCompletionPorts
