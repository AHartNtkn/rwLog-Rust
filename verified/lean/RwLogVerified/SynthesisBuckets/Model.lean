import RwLogVerified.SynthesisIndex.Entry
import RwlogCore.Funs

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.SynthesisBuckets

open RwLog.Optimized.Synthesis (Atom Syntax Provenance Table)
abbrev Bucket := RwLog.Optimized.Synthesis.Bucket
abbrev RawBucket := synthesis_buckets.Bucket
abbrev Node := synthesis_index.Node
abbrev Error := synthesis_buckets.Error

def Span (values : List U128) (start width : Nat) : Prop :=
  start + width ≤ values.length

def signature (values : List U128) (start width : Nat) : List Nat :=
  ((values.drop start).take width).map (fun x => x.val)

theorem signature_eq_iff (values : List U128) (left right width : Nat)
    (hl : Span values left width) (hr : Span values right width) :
    signature values left width = signature values right width ↔
      ∀ i < width, values[left + i]? = values[right + i]? := by
  have at_coordinate (start : Nat) (i : Nat) :
      (signature values start width)[i]? =
        if i < width then values[start + i]?.map (fun x => x.val) else none := by
    simp [signature, List.getElem?_take, List.getElem?_drop]
  constructor
  · intro h i hi
    have he := congrArg (fun xs : List Nat => xs[i]?) h
    rw [at_coordinate, at_coordinate, ite_eq_left hi, ite_eq_left hi] at he
    have hL : left + i < values.length := by unfold Span at hl; omega
    have hR : right + i < values.length := by unfold Span at hr; omega
    rw [List.getElem?_eq_getElem hL, List.getElem?_eq_getElem hR] at he ⊢
    exact congrArg some (UScalar.eq_of_val_eq (Option.some.inj he))
  · intro h
    apply List.ext_getElem?
    intro i
    rw [at_coordinate, at_coordinate]
    by_cases hi : i < width
    · rw [h i hi]
    · simp [hi]

inductive PackedAt (slots : Nat) (nodes : List Node) : Nat → Provenance slots → Prop where
  | atom {root : Nat} {raw : synthesis_index.Atom} {a : Atom slots} :
      nodes[root]? = some (.Atom raw) → SynthesisIndex.atom slots raw = .ok a →
      PackedAt slots nodes root (.atom a)
  | sum {root : Nat} {left right : Usize} {a b : Provenance slots} :
      nodes[root]? = some (.Sum left right) →
      PackedAt slots nodes left.val a → PackedAt slots nodes right.val b →
      PackedAt slots nodes root (.union a b)
  | product {root : Nat} {left right : Usize} {a b : Provenance slots} :
      nodes[root]? = some (.Product left right) →
      PackedAt slots nodes left.val a → PackedAt slots nodes right.val b →
      PackedAt slots nodes root (.add a b)

theorem PackedAt.in_range {slots : Nat} {nodes : List Node} {i : Nat} {prog : Provenance slots}
    (h : PackedAt slots nodes i prog) : i < nodes.length := by
  cases h <;> exact (List.getElem?_eq_some_iff.1 (by assumption)).1

private theorem get_append {α : Type} {nodes : List α} {i : Nat} {a : α}
    (h : nodes[i]? = some a) (more : List α) : (nodes ++ more)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]
  exact h

theorem PackedAt.extend {slots : Nat} {nodes : List Node} {i : Nat} {prog : Provenance slots}
    (h : PackedAt slots nodes i prog) (more : List Node) : PackedAt slots (nodes ++ more) i prog := by
  induction h with
  | atom hnode ha => exact .atom (get_append hnode _) ha
  | sum hnode _ _ ihl ihr => exact .sum (get_append hnode _) ihl ihr
  | product hnode _ _ ihl ihr => exact .product (get_append hnode _) ihl ihr

theorem PackedAt.provenance_at {slots : Nat} {nodes : List Node} {i : Nat} {prog : Provenance slots}
    (h : PackedAt slots nodes i prog) {rows : List SynthesisIndex.Row}
    (hr : rows.map synthesis_index.Row.node = nodes) :
    SynthesisIndex.ProvenanceAt slots rows i prog := by
  have row_at {j : Nat} {node : Node} (hp : nodes[j]? = some node) :
      ∃ row, rows[j]? = some row ∧ row.node = node := by
    rw [← hr, List.getElem?_map] at hp
    cases hx : rows[j]? with
    | none => simp [hx] at hp
    | some row => exact ⟨row, rfl, Option.some.inj (by simpa [hx] using hp)⟩
  induction h with
  | atom hn ha =>
    obtain ⟨r, hp, hm⟩ := row_at hn
    exact .atom hp hm ha
  | sum hn _ _ ihl ihr =>
    obtain ⟨r, hp, hm⟩ := row_at hn
    exact .sum hp hm ihl ihr
  | product hn _ _ ihl ihr =>
    obtain ⟨r, hp, hm⟩ := row_at hn
    exact .product hp hm ihl ihr

structure BucketAt {slots : Nat} (nodes : List Node) (values : List U128) (width : Nat)
    (raw : RawBucket) (bucket : Bucket slots) : Prop where
  span : Span values raw.start.val width
  key : bucket.results = signature values raw.start.val width
  programs : PackedAt slots nodes raw.root.val bucket.programs

abbrev TableAt {slots : Nat} (nodes : List Node) (values : List U128) (width : Nat)
    (raw : List RawBucket) (table : Table slots) : Prop :=
  List.Forall₂ (BucketAt nodes values width) raw table

theorem BucketAt.extend {slots : Nat} {nodes : List Node} {values : List U128} {width : Nat}
    {raw : RawBucket} {bucket : Bucket slots} (h : BucketAt nodes values width raw bucket)
    (more : List Node) : BucketAt (nodes ++ more) values width raw bucket :=
  ⟨h.span, h.key, h.programs.extend more⟩

theorem TableAt.extend {slots : Nat} {nodes : List Node} {values : List U128} {width : Nat}
    {raw : List RawBucket} {table : Table slots} (h : TableAt nodes values width raw table)
    (more : List Node) : TableAt (nodes ++ more) values width raw table := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.extend more) ih

def mergeBucket {slots : Nat} (new old : Bucket slots) : Bucket slots :=
  ⟨old.results, .union new.programs old.programs⟩

def insertBucket {slots : Nat} (row : Bucket slots) : Table slots → Table slots
  | [] => [row]
  | old :: rest => if row.results = old.results then mergeBucket row old :: rest
    else old :: insertBucket row rest

def groupModel {slots : Nat} (table : Table slots) : Table slots :=
  table.foldr insertBucket []

private theorem realizes_cons {slots : Nat} (row : Bucket slots) (table : Table slots)
    (k : List Nat) (p : Syntax slots) :
    Table.Realizes (row :: table) k p ↔ row.Realizes k p ∨ table.Realizes k p := by
  simp only [Table.Realizes, List.mem_cons]
  exact ⟨fun ⟨row, hr, hp⟩ => hr.elim (fun he => Or.inl (he ▸ hp))
      (fun hm => Or.inr ⟨row, hm, hp⟩),
    fun h => h.elim (fun hp => ⟨_, Or.inl rfl, hp⟩) (fun ⟨r, hr, hp⟩ => ⟨r, Or.inr hr, hp⟩)⟩

private theorem merge_realizes {slots : Nat} (new old : Bucket slots) (h : new.results = old.results)
    (k : List Nat) (p : Syntax slots) :
    (mergeBucket new old).Realizes k p ↔ new.Realizes k p ∨ old.Realizes k p := by
  simp only [mergeBucket, RwLog.Optimized.Synthesis.Bucket.Realizes, Provenance.Contains, h]
  exact and_or_left

theorem realizes_insert {slots : Nat} (row : Bucket slots) (table : Table slots)
    (k : List Nat) (p : Syntax slots) :
    (insertBucket row table).Realizes k p ↔ row.Realizes k p ∨ table.Realizes k p := by
  induction table with
  | nil => exact realizes_cons row [] k p
  | cons old rest ih =>
    unfold insertBucket
    by_cases he : row.results = old.results
    · simp only [he, ite_true, realizes_cons, merge_realizes row old he, or_assoc]
    · rw [ite_eq_right he, realizes_cons, ih, realizes_cons]
      exact or_left_comm

theorem group_realizes {slots : Nat} (table : Table slots) (k : List Nat) (p : Syntax slots) :
    (groupModel table).Realizes k p ↔ (Table.group table).Realizes k p := by
  rw [Table.realizes_group]
  induction table with
  | nil => rfl
  | cons row table ih =>
    change (insertBucket row (groupModel table)).Realizes k p ↔ Table.Realizes (row :: table) k p
    rw [realizes_insert, ih, realizes_cons]

end RwLogVerified.SynthesisBuckets
