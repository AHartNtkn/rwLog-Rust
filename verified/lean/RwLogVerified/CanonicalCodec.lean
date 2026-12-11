import RwLogVerified.CanonicalMap.Join
import RwLogVerified.CanonicalSet.Edit
import RwLogVerified.CanonicalSet.Merge
import RwLogVerified.CanonicalSet.Query
import RwLogVerified.Memo

/-! # Typed dispatch for the checked canonical source codecs -/

open Aeneas Aeneas.Std Result rwlog_core RwLog RwLog.Optimized
open GroundCanonicalMaps (Map KeySet mapCodec setCodec)
open CanonicalMapJoin (GroundMap)

namespace RwLogVerified.CanonicalCodec

open CanonicalMap (RankedAt RankedSymbols Budget LookupCheck UnionCheck JoinCheck residual_same)

abbrev NativeResult (α : Type) := core.result.Result α canonical_map.Error
abbrev Call (α : Type) := Result (NativeResult α × store.Store)

def tagged {α : Type} (tag : α → canonical_codec.Answer) :
    NativeResult α → NativeResult canonical_codec.Answer
  | .Ok value => .Ok (tag value)
  | .Err error => .Err error

def route {α : Type} (tag : α → canonical_codec.Answer) (call : Call α) :
    Call canonical_codec.Answer := do
  let (out, next) ← call
  let branch ← core.result.Result.Insts.CoreOpsTry.branch out
  match branch with
  | .Continue value => ok (.Ok (tag value), next)
  | .Break residual =>
    let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      canonical_codec.Answer (core.convert.FromSame canonical_map.Error) residual
    ok (error, next)

theorem route_eq_tagged {α : Type} (tag : α → canonical_codec.Answer) (call : Call α) :
    route tag call = (do
      let (out, next) ← call
      ok (tagged tag out, next)) := by
  unfold route
  apply congrArg (Std.bind call)
  funext packed
  rcases packed with ⟨out, next⟩
  cases out <;>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, tagged]

def RoutedAt {α : Type} (tag : α → canonical_codec.Answer)
    (post : NativeResult α → store.Store → Prop) (answer : NativeResult canonical_codec.Answer)
    (next : store.Store) : Prop :=
  ∃ out, answer = tagged tag out ∧ post out next

private theorem route_spec {α : Type} (tag : α → canonical_codec.Answer) (call : Call α)
    (post : NativeResult α → store.Store → Prop) (h : call ⦃ out next => post out next ⦄) :
    route tag call ⦃ answer next => RoutedAt tag post answer next ⦄ := by
  unfold route
  step with h as ⟨out, next, hout⟩
  cases out <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok] <;>
    exact ⟨_, rfl, hout⟩

def mapDispatch (arena : store.Store) (ranks : Slice U32) (limits : canonical_map.Limits)
    (symbols : canonical_map.Symbols) : canonical_codec.MapOperation → Call canonical_codec.Answer
  | .Lookup term key => route .MapValue (canonical_map.lookup arena term key ranks symbols limits)
  | .Update term key value => route .EncodedMap (canonical_map.update arena term key value ranks symbols limits)
  | .Delete term key => route .EncodedMap (canonical_map.delete arena term key ranks symbols limits)
  | .Union left right => route .EncodedMap (canonical_map.union arena left right ranks symbols limits)
  | .Intersection left right => route .EncodedMap (canonical_map.intersection arena left right ranks symbols limits)
  | .Join left right capacity => route .EncodedMap (canonical_map.join arena left right ranks symbols limits capacity)

def setDispatch (arena : store.Store) (ranks : Slice U32) (limits : canonical_map.Limits)
    (symbols : canonical_set.Symbols) : canonical_codec.SetOperation → Call canonical_codec.Answer
  | .Contains term key => route .SetMember (canonical_set.contains arena term key ranks symbols limits)
  | .Disjoint left right => route .SetsDisjoint (canonical_set.disjoint arena left right ranks symbols limits)
  | .Insert term key => route .EncodedSet (canonical_set.insert arena term key ranks symbols limits)
  | .Delete term key => route .EncodedSet (canonical_set.delete arena term key ranks symbols limits)
  | .Union left right => route .EncodedSet (canonical_set.union arena left right ranks symbols limits)
  | .Intersection left right => route .EncodedSet (canonical_set.intersection arena left right ranks symbols limits)

/-- Dispatch preserves the underlying result and arena on arbitrary requests,
including requests whose selected codec refuses the input. -/
theorem execute_dispatch (arena : store.Store) (ranks : Slice U32) (limits : canonical_map.Limits)
    (request : canonical_codec.Request) :
    canonical_codec.execute arena ranks limits request =
      match request with
      | .Map symbols operation => mapDispatch arena ranks limits symbols operation
      | .Set symbols operation => setDispatch arena ranks limits symbols operation := by
  cases request with
  | Map symbols operation =>
    cases operation <;>
      simp only [canonical_codec.execute, canonical_codec.execute_map, mapDispatch, route] <;>
      exact congrArg (Std.bind _) (funext fun ⟨out, _⟩ => by
        cases out <;> simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok])
  | Set symbols operation =>
    cases operation <;>
      simp only [canonical_codec.execute, canonical_codec.execute_set, setDispatch, route] <;>
      exact congrArg (Std.bind _) (funext fun ⟨out, _⟩ => by
        cases out <;> simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok])

inductive Expected where
  | mapValue (value : Option GTerm)
  | encodedMap (model : GroundMap)
  | joinedMap (model : GroundMap) (capacity : Usize)
  | setMember (member : Bool)
  | setsDisjoint (disjoint : Bool)
  | encodedSet (model : KeySet)
  | editedSet (model : KeySet)

abbrev MapAt (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (term : store.TermId) (model : GroundMap) : Prop :=
  RankedAt nm ranks nodes term.val (mapCodec.encode model)

abbrev SetAt (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (term : store.TermId) (model : KeySet) : Prop :=
  RankedAt nm ranks nodes term.val (setCodec.encode model)

inductive MapOperationAt (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node) :
    canonical_codec.MapOperation → Expected → Prop where
  | lookup {term key : store.TermId} {model : GroundMap} {wanted : GTerm} :
      MapAt nm ranks nodes term model → RankedAt nm ranks nodes key.val wanted →
      MapOperationAt nm ranks nodes (.Lookup term key) (.mapValue (model.lookup wanted))
  | update {term key value : store.TermId} {model : GroundMap} {wanted replacement : GTerm} :
      MapAt nm ranks nodes term model → RankedAt nm ranks nodes key.val wanted →
      RankedAt nm ranks nodes value.val replacement →
      MapOperationAt nm ranks nodes (.Update term key value) (.encodedMap (model.update wanted replacement))
  | delete {term key : store.TermId} {model : GroundMap} {wanted : GTerm} :
      MapAt nm ranks nodes term model → RankedAt nm ranks nodes key.val wanted →
      MapOperationAt nm ranks nodes (.Delete term key) (.encodedMap (model.delete wanted))
  | union {left right : store.TermId} {lmodel rmodel : GroundMap} :
      MapAt nm ranks nodes left lmodel → MapAt nm ranks nodes right rmodel →
      MapOperationAt nm ranks nodes (.Union left right) (.encodedMap (lmodel.union rmodel))
  | intersection {left right : store.TermId} {lmodel rmodel : GroundMap} :
      MapAt nm ranks nodes left lmodel → MapAt nm ranks nodes right rmodel →
      MapOperationAt nm ranks nodes (.Intersection left right) (.encodedMap (lmodel.intersection rmodel))
  | join {left right : store.TermId} {lmodel rmodel : GroundMap} {capacity : Usize} :
      MapAt nm ranks nodes left lmodel → MapAt nm ranks nodes right rmodel →
      MapOperationAt nm ranks nodes (.Join left right capacity) (.joinedMap (CanonicalMapJoin.join lmodel rmodel) capacity)

inductive SetOperationAt (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node) :
    canonical_codec.SetOperation → Expected → Prop where
  | contains {term key : store.TermId} {model : KeySet} {wanted : GTerm} :
      SetAt nm ranks nodes term model → RankedAt nm ranks nodes key.val wanted →
      SetOperationAt nm ranks nodes (.Contains term key) (.setMember (model.contains wanted))
  | disjoint {left right : store.TermId} {lmodel rmodel : KeySet} :
      SetAt nm ranks nodes left lmodel → SetAt nm ranks nodes right rmodel →
      SetOperationAt nm ranks nodes (.Disjoint left right) (.setsDisjoint (lmodel.disjoint rmodel))
  | insert {term key : store.TermId} {model : KeySet} {wanted : GTerm} :
      SetAt nm ranks nodes term model → RankedAt nm ranks nodes key.val wanted →
      SetOperationAt nm ranks nodes (.Insert term key) (.editedSet (model.insert wanted))
  | delete {term key : store.TermId} {model : KeySet} {wanted : GTerm} :
      SetAt nm ranks nodes term model → RankedAt nm ranks nodes key.val wanted →
      SetOperationAt nm ranks nodes (.Delete term key) (.editedSet (model.delete wanted))
  | union {left right : store.TermId} {lmodel rmodel : KeySet} :
      SetAt nm ranks nodes left lmodel → SetAt nm ranks nodes right rmodel →
      SetOperationAt nm ranks nodes (.Union left right) (.encodedSet (lmodel.union rmodel))
  | intersection {left right : store.TermId} {lmodel rmodel : KeySet} :
      SetAt nm ranks nodes left lmodel → SetAt nm ranks nodes right rmodel →
      SetOperationAt nm ranks nodes (.Intersection left right) (.encodedSet (lmodel.intersection rmodel))

inductive RequestAt (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node) :
    canonical_codec.Request → Expected → Prop where
  | map {symbols : canonical_map.Symbols} {operation : canonical_codec.MapOperation} {expected : Expected} :
      CanonicalMap.SymbolsAt nm symbols → CanonicalMap.TagRanks ranks symbols →
      MapOperationAt nm ranks nodes operation expected →
      RequestAt nm ranks nodes (.Map symbols operation) expected
  | set {symbols : canonical_set.Symbols} {operation : canonical_codec.SetOperation} {expected : Expected} :
      CanonicalSet.SymbolsAt nm symbols → CanonicalSet.TagRanks ranks symbols →
      SetOperationAt nm ranks nodes operation expected →
      RequestAt nm ranks nodes (.Set symbols operation) expected

def LookupAt (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store) (limits : canonical_map.Limits)
    (wanted : Option GTerm) (result : NativeResult (Option store.TermId)) (next : store.Store) : Prop :=
  (∃ fuel, Budget arena next limits.ticks fuel) ∧ LookupCheck nm ranks next.nodes.val wanted result

/-- Each result carries its original operation's exact specification and
resource bounds under the corresponding source codec. -/
def OutcomeAt (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (limits : canonical_map.Limits) (expected : Expected) :
    NativeResult canonical_codec.Answer → store.Store → Prop :=
  match expected with
  | .mapValue value => RoutedAt .MapValue (LookupAt nm ranks arena limits value)
  | .encodedMap model => RoutedAt .EncodedMap (fun result next =>
      UnionCheck nm ranks arena next limits.ticks (mapCodec.encode model) result)
  | .joinedMap model capacity => RoutedAt .EncodedMap (fun result next =>
      JoinCheck nm ranks arena next limits capacity model result)
  | .setMember member => RoutedAt .SetMember (fun result next =>
      CanonicalSet.AnswerAt arena next limits member result)
  | .setsDisjoint disjoint => RoutedAt .SetsDisjoint (fun result next =>
      CanonicalSet.AnswerAt arena next limits disjoint result)
  | .encodedSet model => RoutedAt .EncodedSet (fun result next =>
      UnionCheck nm ranks arena next limits.ticks (setCodec.encode model) result)
  | .editedSet model => RoutedAt .EncodedSet (fun result next =>
      CanonicalSet.EditCheck nm ranks arena next limits model result)

theorem execute_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (limits : canonical_map.Limits) (request : canonical_codec.Request) (expected : Expected)
    (hi : Inv arena) (hnames : RankedSymbols nm ranks)
    (h : RequestAt nm ranks arena.nodes.val request expected) :
    canonical_codec.execute arena ranks limits request ⦃ answer next =>
      OutcomeAt nm ranks arena limits expected answer next ⦄ := by
  rw [execute_dispatch]
  cases h with
  | map hsy htags operation =>
    cases operation with
    | lookup hmap hkey =>
      exact route_spec _ _ _ (CanonicalMap.lookup_spec nm ranks arena _ _ _ limits _ _
        hnames hsy htags hi hmap hkey)
    | update hmap hkey hvalue =>
      exact route_spec _ _ _ (CanonicalMap.update_spec nm ranks arena _ _ _ _ limits _ _ _
        hnames hsy htags hi hmap hkey hvalue)
    | delete hmap hkey =>
      exact route_spec _ _ _ (CanonicalMap.delete_spec nm ranks arena _ _ _ limits _ _
        hnames hsy htags hi hmap hkey)
    | union hleft hright =>
      exact route_spec _ _ _ (CanonicalMap.union_spec nm ranks arena _ _ _ limits _ _
        hnames hsy htags hi hleft hright)
    | intersection hleft hright =>
      exact route_spec _ _ _ (CanonicalMap.intersection_spec nm ranks arena _ _ _ limits _ _
        hnames hsy htags hi hleft hright)
    | join hleft hright =>
      exact route_spec _ _ _ (CanonicalMap.join_spec nm ranks arena _ _ _ limits _ _ _
        hnames hsy htags hi hleft hright)
  | set hsy htags operation =>
    cases operation with
    | contains hset hkey =>
      exact route_spec _ _ _ (CanonicalSet.contains_spec nm arena _ _ ranks _ limits _ _
        hnames hsy htags hi hset hkey)
    | disjoint hleft hright =>
      exact route_spec _ _ _ (CanonicalSet.disjoint_spec nm arena _ _ ranks _ limits _ _
        hnames hsy htags hi hleft hright)
    | insert hset hkey =>
      exact route_spec _ _ _ (CanonicalSet.insert_spec nm ranks arena _ _ _ limits _ _
        hnames hsy htags hi hset hkey)
    | delete hset hkey =>
      exact route_spec _ _ _ (CanonicalSet.delete_spec nm ranks arena _ _ _ limits _ _
        hnames hsy htags hi hset hkey)
    | union hleft hright =>
      exact route_spec _ _ _ (CanonicalSet.union_spec nm ranks arena _ _ _ limits _ _
        hnames hsy htags hi hleft hright)
    | intersection hleft hright =>
      exact route_spec _ _ _ (CanonicalSet.intersection_spec nm ranks arena _ _ _ limits _ _
        hnames hsy htags hi hleft hright)

structure StoreEffects (arena next : store.Store) (limits : canonical_map.Limits)
    (answer : NativeResult canonical_codec.Answer) : Prop where
  inv : Inv next
  arenaExtends : Extends arena next
  ticks : next.ticks.val ≤ arena.ticks.val + limits.ticks.val
  refused : ∀ error, answer = .Err error → error = .CapacityLimit ∧ next.nodes.val = arena.nodes.val

private theorem read_effects {α : Type} {arena next : store.Store} {limits : canonical_map.Limits}
    (tag : α → canonical_codec.Answer) (out : NativeResult α) (hi : Inv next)
    (hnodes : next.nodes.val = arena.nodes.val) (hticks : next.ticks.val ≤ arena.ticks.val + limits.ticks.val)
    (herror : ∀ error, out = .Err error → error = .CapacityLimit) :
    StoreEffects arena next limits (tagged tag out) := by
  refine ⟨hi, Extends.of_eq hnodes, hticks, ?_⟩
  intro error he
  cases out with
  | Ok _ => cases he
  | Err e =>
    have he' : e = error := core.result.Result.Err.inj he
    exact ⟨he' ▸ herror e rfl, hnodes⟩

private theorem encoded_effects {nm : Option Nat → Sym} {ranks : Slice U32} {arena next : store.Store}
    {limits : canonical_map.Limits} {expected : GTerm}
    (tag : store.TermId → canonical_codec.Answer) (out : NativeResult store.TermId)
    (h : UnionCheck nm ranks arena next limits.ticks expected out) :
    StoreEffects arena next limits (tagged tag out) := by
  cases out with
  | Ok _ =>
    have hp := h.2.2.1
    obtain ⟨rest, he⟩ := hp
    exact ⟨h.1, ⟨rest, he.symm⟩, h.2.1, fun _ hf => by cases hf⟩
  | Err _ =>
    apply read_effects tag _ h.1 h.2.2.2 h.2.1
    intro error herror
    exact (core.result.Result.Err.inj herror) ▸ h.2.2.1

theorem OutcomeAt.effects {nm : Option Nat → Sym} {ranks : Slice U32} {arena next : store.Store}
    {limits : canonical_map.Limits} {expected : Expected} {answer : NativeResult canonical_codec.Answer}
    (h : OutcomeAt nm ranks arena limits expected answer next) : StoreEffects arena next limits answer := by
  cases expected with
  | mapValue _ =>
    obtain ⟨out, rfl, ⟨f, hb⟩, hexact⟩ := h
    have ht : next.ticks.val ≤ arena.ticks.val + limits.ticks.val := by have := hb.ticks; omega
    apply read_effects _ _ hb.inv hb.nodes ht
    intro error he
    rw [he] at hexact
    exact hexact
  | setMember _ | setsDisjoint _ =>
    obtain ⟨out, rfl, hi, hn, ht, hexact⟩ := h
    apply read_effects _ _ hi hn ht
    intro error he
    rw [he] at hexact
    exact hexact
  | encodedMap _ | encodedSet _ =>
    obtain ⟨out, rfl, hproof⟩ := h
    exact encoded_effects _ _ hproof
  | joinedMap _ _ | editedSet _ =>
    obtain ⟨out, rfl, hproof⟩ := h
    exact encoded_effects _ _ hproof.1

/-- Execute the operation in the original source snapshot and return its
program and memo with either the exact observation or capacity refusal. -/
theorem execute_codec_spec {nm : Option Nat → Sym} {names : Nat → Name} {P : Program}
    (self : eval.Unfolding) (ranks : Slice U32) (limits : canonical_map.Limits)
    (request : canonical_codec.Request) (expected : Expected) (hu : UnfoldingAt nm names P self)
    (hnames : RankedSymbols nm ranks) (h : RequestAt nm ranks self.arena.nodes.val request expected) :
    eval.Unfolding.execute_codec self ranks limits request ⦃ answer next =>
      UnfoldingAt nm names P next ∧ next.definitions = self.definitions ∧ next.memo = self.memo ∧
      OutcomeAt nm ranks self.arena limits expected answer next.arena ⦄ := by
  unfold eval.Unfolding.execute_codec
  step with execute_spec nm ranks self.arena limits request expected hu.arena hnames h
    as ⟨out, next, hout⟩
  have he := hout.effects
  exact ⟨⟨he.inv, hu.definitions.extends he.arenaExtends, hu.memo.extends he.arenaExtends⟩, hout⟩

end RwLogVerified.CanonicalCodec
