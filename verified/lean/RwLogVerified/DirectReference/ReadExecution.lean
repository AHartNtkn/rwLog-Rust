import RwLogVerified.DirectReference.ReadSpanFinish

/-! The readback trace lifts through the protected public Reference.step
dispatcher and the Ready row enters the same native assembly branch. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (Node)

def readingState (before : machine.Reference) (how : machine.ReadFor) (reader : readback.Readback)
    (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize) : machine.Reference :=
  { before with nodes, guards, phase := .Reading reader how }

theorem step_reading_pending (before : machine.Reference) (how : machine.ReadFor) (reader after : readback.Readback)
    (nodes recent : alloc.vec.Vec Node) (guards kept : alloc.vec.Vec Usize)
    (read : reader.step before.input nodes guards = .ok (.Pending, after, recent, kept)) :
    (readingState before how reader nodes guards).step =
      .ok (.Pending, readingState before how after recent kept) := by
  simp [readingState, machine.Reference.step, core.mem.replace, machine.Reference.read_step, read, bind_ok]

theorem step_reading_ready (before : machine.Reference) (how : machine.ReadFor) (reader after : readback.Readback)
    (nodes recent : alloc.vec.Vec Node) (guards kept : alloc.vec.Vec Usize) (row : machine.Row)
    (assembled : machine.Reference) (read : reader.step before.input nodes guards = .ok (.Ready row, after, recent, kept))
    (stored : ({ before with phase := .Normalize, nodes := recent, guards := kept } : machine.Reference).append_row how row =
      .ok (.Pending, assembled)) :
    (readingState before how reader nodes guards).step = .ok (.Pending, assembled) := by
  simp [readingState, machine.Reference.step, core.mem.replace, machine.Reference.read_step, read, stored, bind_ok]

inductive ReadingRun (start : machine.Reference) : Nat → machine.Reference → Prop where
  | root : ReadingRun start 0 start
  | step {n before after} : ReadingRun start n before → before.step = .ok (.Pending, after) →
      ReadingRun start (n + 1) after

/-- Every reader credit is a Pending credit of the actual protected
reference dispatcher at the same reading state. -/
theorem ReadRun.reference {before : machine.Reference} {how : machine.ReadFor}
    {first last : readback.Readback} {nodes recent : alloc.vec.Vec Node} {guards kept : alloc.vec.Vec Usize} {n : Nat}
    (run : ReadRun before.input first nodes guards n last recent kept) :
    ReadingRun (readingState before how first nodes guards) n (readingState before how last recent kept) := by
  induction run with
  | root => exact .root
  | step _ native ih => exact ih.step (step_reading_pending before how _ _ _ _ _ _ native)

end RwLogVerified.DirectReference
