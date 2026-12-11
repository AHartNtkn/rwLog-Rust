import RwLog.Optimized.TermView

/-!
# Binary application contexts

A frame keeps one child of a source application live and supplies a fixed
closed term for the other child. A sequence of frames contains exactly one
hole. In the native index both the frame sequence and each closed sibling
can be represented without allocating the trees in this specification.
-/

namespace RwLog.Optimized.RankedContext

open TermView (ScopedVar ScopedTerm)

inductive Frame where
  | keepLeft (right : GTerm)
  | keepRight (left : GTerm)

def ground (term : GTerm) : ScopedTerm :=
  term.rename Empty.elim

def Frame.apply (frame : Frame) (tail : ScopedTerm) : ScopedTerm :=
  match frame with
  | .keepLeft right => .app tail (ground right)
  | .keepRight left => .app (ground left) tail

def plug (frames : List Frame) (tail : ScopedTerm) : ScopedTerm :=
  frames.foldr Frame.apply tail

theorem plug_append (outer inner : List Frame) (tail : ScopedTerm) :
    plug (outer ++ inner) tail = plug outer (plug inner tail) := by
  simp [plug, List.foldr_append]

theorem plug_cons (frame : Frame) (rest : List Frame) (tail : ScopedTerm) :
    plug (frame :: rest) tail = frame.apply (plug rest tail) := rfl

def Frame.holeLeft (frame : Frame) : Bool :=
  match frame with
  | .keepLeft _ => true
  | .keepRight _ => false

def Frame.sibling (frame : Frame) : GTerm :=
  match frame with
  | .keepLeft right => right
  | .keepRight left => left

/-- Following the live branch never inspects the sibling. -/
theorem Frame.live_child (frame : Frame) (tail : ScopedTerm) :
    ∃ l r, frame.apply tail = .app l r ∧
      (if frame.holeLeft then l else r) = tail ∧
      (if frame.holeLeft then r else l) = ground frame.sibling := by
  cases frame <;> exact ⟨_, _, rfl, rfl, rfl⟩

theorem Frame.apply_injective (frame : Frame) : Function.Injective frame.apply := by
  intro l r h
  cases frame with
  | keepLeft t => exact (Term.app.inj h).1
  | keepRight t => exact (Term.app.inj h).2

/-- One-hole contexts preserve the identity of the inserted scoped term. -/
theorem plug_injective (frames : List Frame) : Function.Injective (plug frames) := by
  induction frames with
  | nil => exact fun _ _ h => h
  | cons frame rest ih =>
    intro l r h
    exact ih (frame.apply_injective h)

end RwLog.Optimized.RankedContext
