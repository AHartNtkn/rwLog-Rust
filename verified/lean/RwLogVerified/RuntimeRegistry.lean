import RwlogAgenda.Funs
import Mathlib.Data.List.TakeDrop

namespace RwLogVerified.RuntimeRegistry

open Aeneas Aeneas.Std Result rwlog_agenda
open alloc.vec (Vec)

structure MapLaws {Key Index : Type} (operations : registry.DemandMap Index Key)
    (view : Index → Key → Option Usize) : Prop where
  find : ∀ index key, operations.find index key ⦃ result => result = view index key ⦄
  reserve : ∀ index, operations.reserve_one index ⦃ result => view result.2 = view index ⦄
  record : ∀ index key table, operations.record index key table ⦃ updated =>
    view updated key = some table ∧ ∀ prior, prior ≠ key → view updated prior = view index prior ⦄

structure EntryLaws {Key Table : Type} (operations : registry.TableEntry Table Key)
    (demandOf : Table → Key) : Prop where
  reserve : ∀ tables, operations.reserve_one tables ⦃ result => result.2.val = tables.val ⦄
  empty : ∀ key, operations.empty key ⦃ table => demandOf table = key ⦄

def At {Key : Type} (view : Key → Option Usize) (demands : List Key) : Prop :=
  ∀ key table, view key = some table ↔ demands[table.val]? = some key

private theorem append_at {Key : Type} {demands : List Key} {key prior : Key} {index : Nat} :
    (demands ++ [key])[index]? = some prior ↔
      demands[index]? = some prior ∨ (index = demands.length ∧ prior = key) := by
  by_cases earlier : index < demands.length
  · rw [List.getElem?_append_left earlier]
    exact ⟨Or.inl, fun matched => matched.elim id (fun equal => False.elim (by omega))⟩
  · have past := Nat.le_of_not_gt earlier
    have outside : demands[index]? = none := List.getElem?_eq_none_iff.mpr past
    rw [outside, List.getElem?_append_right past]
    cases offset : (index - demands.length) with
    | zero =>
      have same : index = demands.length := by omega
      simp [same, eq_comm]
    | succ n =>
      have other : index ≠ demands.length := by omega
      simp [other]

private theorem append_directory {Key : Type} {before after : Key → Option Usize} {demands : List Key}
    {key : Key} {table : Usize} (known : At before demands) (missing : before key = none)
    (assigned : after key = some table) (atEnd : table.val = demands.length)
    (retains : ∀ prior, prior ≠ key → after prior = before prior) :
    At after (demands ++ [key]) := by
  classical
  intro prior index
  rw [append_at]
  by_cases fresh : prior = key
  · subst prior
    have absent : demands[index.val]? ≠ some key := by
      intro present
      have found := (known key index).mpr present
      rw [missing] at found
      cases found
    rw [assigned]
    simp only [absent, false_or, and_true, Option.some.injEq]
    exact ⟨fun same => same ▸ atEnd, fun i => UScalar.val_eq_imp _ _ (atEnd.trans i.symm)⟩
  · rw [retains prior fresh, known prior index]
    simp [fresh]

def ResolvedAt {Key Table Index : Type} (view : Index → Key → Option Usize)
    (demandOf : Table → Key) (key : Key) (tables : Vec Table) (ids : Index)
    (activations : Usize) (ticket : U64) (out : Option registry.Resolved × Vec Table × Index) : Prop :=
  At (view out.2.2) (out.2.1.val.map demandOf) ∧
  match out.1 with
  | none => out.2.1.val = tables.val ∧ view out.2.2 = view ids
  | some (.Known table) => view ids key = some table ∧
      out.2.1.val = tables.val ∧ view out.2.2 = view ids
  | some (.Opened table owed) =>
    view ids key = none ∧ view out.2.2 key = some table ∧ table.val = tables.val.length ∧
      owed.val = activations.val + 1 ∧ ticket.val < U64.max ∧
      ∃ new, demandOf new = key ∧ out.2.1.val = tables.val ++ [new]

/-- The native demand allocator preserves the bijection between descriptors
and physical table IDs. A fresh allocation keeps every prior table and
reserves exactly one activation with an available ticket. -/
theorem demand_spec {Key Table Index : Type} (copy : core.marker.Copy Key)
    (entries : registry.TableEntry Table Key) (demandOf : Table → Key) (entry : EntryLaws entries demandOf)
    (directory : registry.DemandMap Index Key) (view : Index → Key → Option Usize)
    (maps : MapLaws directory view) (key : Key) (tables : Vec Table) (ids : Index)
    (activations : Usize) (ticket : U64) (known : At (view ids) (tables.val.map demandOf)) :
    registry.demand copy entries directory key tables ids activations ticket ⦃ out =>
      ResolvedAt view demandOf key tables ids activations ticket out ⦄ := by
  unfold registry.demand
  refine WP.spec_bind (maps.find ids key) ?_
  intro found exactRead
  cases found with
  | some table => exact (WP.spec_ok _).mpr ⟨known, exactRead.symm, rfl, rfl⟩
  | none =>
    simp only [lift, Std.bind_ok]
    have checked := Usize.checked_add_bv_spec activations 1#usize
    cases increment : activations.checked_add 1#usize with
    | none => exact (WP.spec_ok _).mpr ⟨known, rfl, rfl⟩
    | some owed =>
      rw [increment] at checked
      have one : owed.val = activations.val + 1 := by scalar_tac
      simp only
      split
      · exact (WP.spec_ok _).mpr ⟨known, rfl, rfl⟩
      · rename_i availableTicket
        have ticketBound : ticket.val < U64.max := by
          have inequivalent : ticket.val ≠ core.num.U64.MAX.val :=
            fun equal => availableTicket (UScalar.val_eq_imp _ _ equal)
          have maximum : core.num.U64.MAX.val = U64.max := by rw [U64.max_eq]; decide
          rw [maximum] at inequivalent
          exact Nat.lt_of_le_of_ne (U64.max_eq ▸ U64.le_max ticket) inequivalent
        split
        · exact (WP.spec_ok _).mpr ⟨known, rfl, rfl⟩
        · rename_i availableTable
          have room : tables.val.length < Usize.max := by
            have unequal : tables.len.val ≠ core.num.Usize.MAX.val :=
              fun equal => availableTable (UScalar.val_eq_imp _ _ equal)
            scalar_tac
          refine WP.spec_bind (entry.reserve tables) ?_
          rintro ⟨tablesReserved, reservedTables⟩ retainedTables
          change reservedTables.val = tables.val at retainedTables
          change (if tablesReserved = true then _ else _) ⦃ out =>
            ResolvedAt view demandOf key tables ids activations ticket out ⦄
          split
          · refine WP.spec_bind (maps.reserve ids) ?_
            rintro ⟨mapReserved, reservedIds⟩ retainedIds
            change view reservedIds = view ids at retainedIds
            change (if mapReserved = true then _ else _) ⦃ out =>
              ResolvedAt view demandOf key tables ids activations ticket out ⦄
            split
            · step with entry.empty key as ⟨new, descriptor⟩
              step with maps.record reservedIds key tables.len as ⟨updated, issued, older⟩
              have spare : reservedTables.val.length < Usize.max := by rwa [retainedTables]
              step with Vec.push_spec reservedTables new spare as ⟨after, appended⟩
              have afterTables : after.val = tables.val ++ [new] := appended.trans (by rw [retainedTables])
              have newRegistry : At (view updated) (after.val.map demandOf) := by
                rw [afterTables, List.map_append, List.map_singleton, descriptor]
                exact append_directory known exactRead.symm issued (by simp) (by simpa [retainedIds] using older)
              exact ⟨newRegistry, exactRead.symm, issued, Vec.len_val _, one, ticketBound,
                new, descriptor, afterTables⟩
            · exact (WP.spec_ok _).mpr
                ⟨by simpa [retainedTables, retainedIds] using known, retainedTables, retainedIds⟩
          · exact (WP.spec_ok _).mpr ⟨by simpa [retainedTables] using known, retainedTables, rfl⟩

end RwLogVerified.RuntimeRegistry
