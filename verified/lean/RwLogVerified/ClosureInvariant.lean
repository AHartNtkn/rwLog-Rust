import RwLogVerified.ClosureTick
import RwLogVerified.ClosureInsert
import RwLogVerified.ClosureSound
import RwLogVerified.ClosureExact

/-! In a sweep with no insertions, the rules already visited hold in the
current store. Finishing such a sweep proves closure of the whole table. -/
namespace RwLogVerified.Closure

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver closure
open SourceCertificate (RawExpr RawProgram sourceRel)
open DirectReference (sourceProgram)
open Factor (Context InputAt)

def CheckedPrefix (input : machine.Input) (f : Facts) (k : Nat) :=
  ∀ i x y m : Usize, i.val < nodes input → x.val < width input → y.val < width input →
    m.val < width input → position (width input) i x y m < k →
    ∃ r, recordAt input i = some r ∧ Closure.admissible input r ∧ (fires f r x y m → f i x y)

structure Good (ctx : Context) (raw : RawProgram) (tape : source.SourceTape)
    (input : machine.Input) (s : Tables) : Prop where
  sound : Sound ctx raw tape (present (width input) s.store)
  «prefix» : s.changed = false → CheckedPrefix input (present (width input) s.store) s.next.val
  completed : s.closed = true → s.declined = false ∧ s.store.bits.val.length = capacity input ∧
    Fits input ∧ Closed input (present (width input) s.store)

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {input : machine.Input} {s t : Tables} {f : Facts}

private theorem empty_prefix : CheckedPrefix input f 0 := by
  intro _ _ _ _ _ _ _ _ impossible
  exact (Nat.not_lt_zero _ impossible).elim

private theorem append_rule {i x y m : Usize} {r : RelationalSource.Record}
    (checked : CheckedPrefix input f s.next.val)
    (loc : At input s i x y m) (read : recordAt input i = some r)
    (adm : Closure.admissible input r) (rule : fires f r x y m → f i x y) :
    CheckedPrefix input f (s.next.val + 1) := by
  intro p a b c node left right middle before
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before) with earlier | now
  · exact checked p a b c node left right middle earlier
  have eq := now.trans loc.pos
  have digit := congrArg (· % width input) eq
  simp only [position, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt middle,
    Nat.mod_eq_of_lt loc.middle] at digit
  obtain rfl := UScalar.eq_of_val_eq digit
  have keys := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt middle) (Nat.add_right_cancel eq)
  obtain ⟨rfl, rfl, rfl⟩ := key_injective left right loc.left loc.right keys
  exact ⟨r, read, adm, rule⟩

private theorem digit_lt {i n x w : Nat} (hi : i < n) (hx : x < w) : i*w + x < n*w := by
  apply lt_of_lt_of_le (Nat.add_lt_add_left hx (i*w))
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hi

private theorem full_closed (checked : CheckedPrefix input f (period input)) : Closed input f := by
  intro i node
  have check (x y m : Usize) (left : x.val < width input) (right : y.val < width input)
      (middle : m.val < width input) :=
    checked i x y m node left right middle (digit_lt (digit_lt (digit_lt node left) right) middle)
  have z : (0#usize).val < width input := Nat.zero_lt_succ _
  obtain ⟨r, read, adm, _⟩ := check _ _ _ z z z
  refine ⟨r, read, adm, ?_⟩
  intro x y m left right middle
  obtain ⟨r', read', _, rule⟩ := check x y m (Nat.lt_succ_of_le left) (Nat.lt_succ_of_le right)
    (Nat.lt_succ_of_le middle)
  obtain rfl := Option.some.inj (read.symm.trans read')
  exact rule

theorem init_good (init : closure.Tables.new = .ok s) : Good ctx raw tape input s := by
  simp only [closure.Tables.new, closure.Store.new, bind_ok] at init
  cases Result.ok_injective init
  refine ⟨?_, fun _ => empty_prefix, by simp⟩
  intro i e x y _ hit
  simp [present, alloc.vec.Vec.new] at hit

theorem tick_good (valid : InputAt ctx raw query tape input)
    (ok : Good ctx raw tape input s) (bounds : Bounds input s)
    (tick : Tick input s t) : Good ctx raw tape input t := by
  cases tick with
  | idle => exact ok
  | reject bad =>
    refine ⟨ok.sound, ok.prefix, ?_⟩
    intro done
    obtain ⟨_, _, fits, closed⟩ := ok.completed done
    apply (bad ⟨fits, ?_⟩).elim
    intro i node
    obtain ⟨r, read, adm, _⟩ := closed i node
    exact ⟨r, read, adm⟩
  | grow _ small active pushed =>
    have zero := (bounds.filling small).1
    refine ⟨?_, ?_, by simp [active.1]⟩
    · rintro i e x y typed ⟨left, right, hit⟩
      rw [pushed] at hit
      by_cases old : key (width input) i x y < s.store.bits.val.length
      · rw [List.getElem?_append_left old] at hit
        exact ok.sound typed ⟨left, right, hit⟩
      · rw [List.getElem?_append_right (Nat.le_of_not_lt old)] at hit
        have impossible := List.mem_of_getElem? hit
        simp at impossible
    · intro _
      simp only [zero]
      exact empty_prefix
  | @visit i x y m r store new t fits full _ loc read adm effect saved on advance =>
    rcases effect with ⟨rfl, rfl, rule⟩ | ⟨rfl, hit, _, _, added⟩
    · refine ⟨saved.symm ▸ ok.sound, ?_, ?_⟩
      · intro quiet
        rw [saved]
        rcases advance with ⟨_, next, changed, _⟩ | ⟨_, next, _, _⟩
        · rw [next]
          have clean : s.changed = false := by simpa [changed] using quiet
          exact append_rule (ok.prefix clean) loc read adm rule
        · rw [next]
          exact empty_prefix
      · intro done
        rcases advance with ⟨_, _, _, no⟩ | ⟨last, _, _, status⟩
        · simp [no] at done
        · have clean : s.changed = false := by simpa [status] using done
          have all := append_rule (ok.prefix clean) loc read adm rule
          rw [last] at all
          rw [saved]
          exact ⟨on, full, fits, full_closed all⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [saved]
        intro p e a b typed seen
        rcases (added p a b).mp seen with old | ⟨rfl, rfl, rfl⟩
        · exact ok.sound typed old
        · exact fires_sound valid ok.sound typed read adm hit
      · intro quiet
        rcases advance with ⟨_, _, changed, _⟩ | ⟨_, next, _, _⟩
        · simp [changed] at quiet
        · rw [next]
          exact empty_prefix
      · intro done
        rcases advance with ⟨_, _, _, status⟩ | ⟨_, _, _, status⟩ <;> simp [status] at done

theorem good_exact (valid : InputAt ctx raw query tape input)
    (ok : Good ctx raw tape input s) (done : s.closed = true) :
    relation ctx (present (width input) s.store) input.root = (sourceProgram raw).pairs (sourceRel query) :=
  closed_exact valid ok.sound (ok.completed done).2.2.2

end RwLogVerified.Closure
