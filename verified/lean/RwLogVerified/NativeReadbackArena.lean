import RwLogVerified.NativeCompilerStorage
import RwLogVerified.NativeMatcher

/-! An actual readback interner receipt preserves the old term prefix and
certifies the stored descriptor and its child handles. -/

namespace RwLogVerified.NativeReadbackArena

open Aeneas Aeneas.Std Result rwlog_native_graph RwLogAnswers
open NativeCompilerStorage (ChildrenAdmitted find)

abbrev Arena := arena.Arena
abbrev Node := rwlog_native_graph.rwlog_term.view.Node

private theorem check_corresponds (source : Slice Node) (id : Usize) (requested : Node) :
    rwlog_native_answers.rwlog_term.view.checks_interned source id requested =
    rwlog_term.view.checks_interned (NativeObservation.termNodes source) id (NativeObservation.termNode requested) := by
  simp only [rwlog_native_answers.rwlog_term.view.checks_interned, rwlog_term.view.checks_interned,
    Runtime.Term.slice_get_list, NativeObservation.termNodes, Slice.from_val, List.getElem?_map, bind_ok]
  cases read : source.val[id.val]? with
  | none => rfl
  | some actual => cases actual <;> cases requested <;> rfl

theorem checks_stored (source : Slice Node) (id : Usize) (requested : Node) :
    rwlog_native_answers.rwlog_term.view.checks_interned source id requested ⦃ accepted =>
      accepted = true ↔ Stored (NativeObservation.termNodes source) id (NativeObservation.termNode requested) ⦄ := by
  rw [check_corresponds]
  exact checks_interned_spec _ _ _

def Issued (arena : Arena) : Prop :=
  ∀ requested id, find arena.ids requested = some id → id.val < arena.nodes.val.length

structure Room (arena : Arena) : Prop where
  nodes : arena.nodes.val.length < Usize.max
  widths : arena.widths.val.length < Usize.max
  ids : arena.ids.entries.val.length < Usize.max

private theorem width_returns (widths : Slice (Option Usize)) (requested : Node) :
    ∃ result, interning.scope_width widths requested = .ok result := by
  cases requested with
  | Var _ | Sym _ => exact ⟨_, rfl⟩
  | App left right =>
    simp only [interning.scope_width, Runtime.Term.slice_get_list, bind_ok]
    cases widthL : widths.val[left.val]? with
    | none => exact ⟨_, rfl⟩
    | some value =>
      cases widthR : widths.val[right.val]? with
      | none => exact ⟨_, rfl⟩
      | some another =>
        cases value with
        | none => exact ⟨_, rfl⟩
        | some a =>
          cases another with
          | none => exact ⟨_, rfl⟩
          | some b =>
            by_cases smaller : a < b
            · exact ⟨some b, by simp [smaller]⟩
            · exact ⟨some a, by simp [smaller]⟩

structure Stable (before after : Arena) : Prop where
  nodes : PrefixAt (NativeObservation.termSlice before) (NativeObservation.termSlice after)
  issued : Issued after

private theorem native_intern (before : Arena) (requested : Node) (issued : Issued before) (room : Room before)
    (children : ChildrenAdmitted before.nodes requested) :
    arena.Arena.intern before requested ⦃ out => Stable before out.2 ⦄ := by
  cases found : find before.ids requested with
  | some id =>
    have earlier := issued requested id found
    have distinct : id ≠ before.nodes.len := by scalar_tac
    have reused := NativeGraph.intern_existing before requested id found distinct
    rw [reused, WP.spec_ok]
    exact ⟨PrefixAt.refl _, issued⟩
  | none =>
    obtain ⟨width, widthAt⟩ := width_returns before.widths.deref requested
    refine WP.spec_mono (NativeCompilerStorage.intern_fresh_node before requested width found room.nodes room.ids room.widths children widthAt) ?_
    rintro ⟨id, after⟩ ⟨fresh, appended, _, _, _, _, maps⟩
    change id.val = before.nodes.val.length at fresh
    change after.nodes.val = before.nodes.val ++ [requested] at appended
    refine ⟨PrefixAt.of_append [NativeObservation.termNode requested] ?_, ?_⟩
    · simp [NativeObservation.termSlice_values, appended]
    · intro node handle seen
      change find after.ids node = some handle at seen
      rw [maps] at seen
      change handle.val < after.nodes.val.length
      by_cases same : requested = node
      · simp only [same, ite_true, Option.some.injEq] at seen
        change id = handle at seen
        rw [← seen, fresh, appended]
        simp
      · simp only [same, ite_false] at seen
        have earlier := issued node handle seen
        simp [appended]
        omega

theorem intern_checked_exact (arena : Arena) (requested : Node) (issued : Issued arena) (room : Room arena)
    (children : ChildrenAdmitted arena.nodes requested) :
    rwlog_native_answers.intern_checked arena requested ⦃ out =>
      Stable arena out.2 ∧ match out.1 with
      | .Ok id => Stored (NativeObservation.termSlice out.2) id (NativeObservation.termNode requested)
      | .Err error => error = .Malformed ⦄ := by
  unfold rwlog_native_answers.intern_checked
  refine WP.spec_bind (native_intern arena requested issued room children) ?_
  rintro ⟨id, after⟩ stored
  simp only [rwlog_native_graph.arena.Arena.impl.nodes, bind_ok]
  refine WP.spec_bind (checks_stored after.nodes.deref id requested) ?_
  intro accepted proof
  cases accepted with
  | false => exact (WP.spec_ok _).mpr ⟨stored, rfl⟩
  | true => exact (WP.spec_ok _).mpr ⟨stored, proof.mp rfl⟩

end RwLogVerified.NativeReadbackArena
