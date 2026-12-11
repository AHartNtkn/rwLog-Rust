import RwLogVerified.ArenaInterning
import RwLogVerified.GraphSortLowering

/-! The sort compiler's symbol callback is the same append-only arena operation
used by the term compiler. The source string's borrowed UTF-8 view is explicit. -/

open Aeneas Aeneas.Std Result alloc.vec rwlog_graph RwLog

namespace RwLogVerified.ArenaSortInput

open ArenaInterning

abbrev SymbolState (K I : Type) := Vec K × I

/-- Model the symbol portion of the sort callback, which borrows the owned
spelling and calls `Arena::intern_symbol` on the plan's current arena. -/
def sink {K I : Type} (ops : interning.SymbolIndex I K) (bytes : Name → Str) :
    sort_lowering.SymbolSink (SymbolState K I) :=
  ⟨fun state spelling => interning.intern_name ops state.1 state.2 (bytes spelling)⟩

def valid {K I : Type} (decode : K → Sym) (lookup : I → Sym → Option Usize) (state : SymbolState K I) : Prop :=
  IndexAt decode state.1.val (lookup state.2)

def readback {K I : Type} (decode : K → Sym) (state : SymbolState K I) (id : Nat) : Option Name :=
  state.1.val[id]?.map decode

/-- The term arena is untouched during sort lowering. Its size remains a fixed
lower bound for the common plan footprint. -/
def footprint {K I : Type} (nodeCount : Nat) (state : SymbolState K I) : Nat :=
  max nodeCount state.1.val.length

/-- The native append and lookup refinement discharges the sort interner
contract while carrying the same capacity bound as the term compiler. -/
theorem sink_spec {K I : Type} (ops : interning.SymbolIndex I K) (decode : K → Sym)
    (lookup : I → Sym → Option Usize) (exactOps : ExactSymbolIndex ops decode lookup)
    (bytes : Name → Str) (faithful : ∀ spelling, StrAt (bytes spelling) spelling) (nodeCount : Nat) :
    GraphSortLowering.CorrectSymbolSink (sink ops bytes) (valid decode lookup)
      (GraphSortLowering.RealizesReadback (readback decode)) (footprint nodeCount) := by
  apply GraphSortLowering.CorrectSymbolSink.of_readback
  intro state spelling live room
  have namesRoom : state.1.val.length < Usize.max := lt_of_le_of_lt (Nat.le_max_right _ _) room
  unfold sink
  refine WP.spec_mono (intern_name_spec ops decode lookup exactOps state.2 state.1 (bytes spelling) spelling
    (faithful spelling) live (fun _ => namesRoom)) ?_
  rintro ⟨id, names, index⟩ ⟨known, emitted, preserved, length⟩
  refine ⟨known, ?_, emitted, ?_⟩
  · change max nodeCount names.val.length ≤ max nodeCount state.1.val.length + 1
    apply Nat.max_le.mpr
    constructor
    · exact (Nat.le_max_left _ _).trans (Nat.le_succ _)
    · have ancestral : state.1.val.length ≤ max nodeCount state.1.val.length := Nat.le_max_right _ _
      cases seen : lookup state.2 spelling <;> simp [seen] at length <;> omega
  · intro old spelling oldRead
    unfold readback at oldRead ⊢
    have inBounds : old < state.1.val.length := by
      cases seen : state.1.val[old]? with
      | none => simp [seen] at oldRead
      | some key => exact (List.getElem?_eq_some_iff.mp seen).choose
    obtain ⟨suffix, extended⟩ := preserved
    rw [← extended, List.getElem?_append_left inBounds]
    exact oldRead

end RwLogVerified.ArenaSortInput
