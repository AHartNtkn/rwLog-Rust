import RwLogAnswers.ReadbackFlow
import RwLogAnswers.ReadbackStep
import RwLogAnswers.CapturedViews
import RwLogAnswers.MatchFinite

/-! Finite service for the native reifier stack. A retained Follow uses a
strictly smaller scoped view after every binding hop. -/

namespace RwLogAnswers.ReadbackFlow

open Aeneas Aeneas.Std Result rwlog_answers rwlog_term RwLog
open RwLogVerified.Runtime.Term RwLogAnswers.OccursBudget

noncomputable section

local instance : DecidableEq View := Classical.decEq _

def RootAt (nodes : Slice Node) (env : Slice (Option View)) (key : View) :
    readback.Root View → Prop
  | .Link next => Link nodes env key next
  | .Variable slot => Ready nodes env key (.Var slot)
  | .Symbol => ∃ code, Ready nodes env key (.Sym code)
  | .Application l r => HeadAt nodes env.val.length key (.App l r)

theorem RootAt.beforeAppend {original later : Slice Node} {env : Slice (Option View)}
    {symbol : Nat → Sym} {allowed : Finset View} {rank : View → Nat} {key : View}
    (capture : CapturedViews original env symbol allowed rank) (admitted : key ∈ allowed)
    (extension : PrefixAt original later) (head : readback.Root View)
    (checked : RootAt later env key head) : RootAt original env key head := by
  obtain ⟨term, _, decoded, _⟩ := capture.ranked key admitted
  obtain ⟨read, known⟩ := valid_head ⟨term, decoded⟩
  have originalAt (shape : Head) (actual : HeadAt later env.val.length key shape) :
      HeadAt original env.val.length key shape :=
    head_unique (HeadAt.stable extension known) actual ▸ known
  cases head with
  | Link next =>
    obtain ⟨index, reached, slot⟩ := checked
    exact ⟨index, originalAt _ reached, slot⟩
  | Variable index => exact ⟨originalAt _ checked.1, checked.2⟩
  | Symbol =>
    obtain ⟨code, actual⟩ := checked
    exact ⟨code, originalAt _ actual.1, actual.2⟩
  | Application l r => exact originalAt (.App l r) checked

def OriginFrame (nodes : Slice Node) (env : Slice (Option View)) : readback.Frame View → Prop
  | .Enter _ => True
  | .Follow original cursor => ∃ hops, RootPath nodes env original hops cursor
  | .Exit original cursor left right =>
      (∃ hops, RootPath nodes env original hops cursor) ∧ Ready nodes env cursor (.App left right)

def OriginStack (nodes : Slice Node) (env : Slice (Option View)) (stack : List (readback.Frame View)) : Prop :=
  ∀ frame ∈ stack, OriginFrame nodes env frame

theorem OriginStack.stable {prior next : Slice Node} {env : Slice (Option View)}
    {stack : List (readback.Frame View)} (current : OriginStack prior env stack)
    (extension : PrefixAt prior next) : OriginStack next env stack := by
  intro frame present
  have known := current frame present
  cases frame with
  | Enter => trivial
  | Follow original cursor =>
    obtain ⟨hops, path⟩ := known
    exact ⟨hops, RwLogAnswers.RootPath.stable extension path⟩
  | Exit original cursor left right =>
    obtain ⟨⟨hops, path⟩, ready⟩ := known
    exact ⟨⟨hops, RwLogAnswers.RootPath.stable extension path⟩, Readiness_stable extension ready⟩

/-- A readback step retains the original binding path when advancing to a
resolved view. It records the application head before visiting either child. -/
theorem Receipt.preserves_origins {S : Type}
    {memo : S → View → Option Usize} {observed : S → View → readback.Root View → Prop}
    {nodes : Slice Node} {env : Slice (Option View)} {old after : S}
    {previous next : List (readback.Frame View)}
    (received : Receipt memo observed old previous after next)
    (inspected : ∀ key root, observed old key root → RootAt nodes env key root)
    (origins : OriginStack nodes env previous) : OriginStack nodes env next := by
  have priorFrames {tail active : List (readback.Frame View)} (valid : OriginStack nodes env (tail ++ active)) :
      OriginStack nodes env tail :=
    fun frame present => valid frame (List.mem_append_left _ present)
  have extend {tail suffix : List (readback.Frame View)} (left : OriginStack nodes env tail)
      (right : OriginStack nodes env suffix) : OriginStack nodes env (tail ++ suffix) :=
    fun frame present => (List.mem_append.mp present).elim (left frame) (right frame)
  cases received with
  | cachedEnter known => exact priorFrames origins
  | @freshEnter tail key _ =>
    refine extend (priorFrames origins) ?_
    intro frame present
    obtain rfl := List.mem_singleton.mp present
    exact ⟨0, .root⟩
  | cachedFollow known saved => exact priorFrames origins
  | @link tail original cursor next missing observed =>
    have path := origins (.Follow original cursor) (by simp)
    obtain ⟨hops, trace⟩ := path
    refine extend (priorFrames origins) ?_
    intro frame present
    obtain rfl := List.mem_singleton.mp present
    exact ⟨hops + 1, .next trace (inspected cursor (.Link next) observed)⟩
  | leaf missing read saved => exact priorFrames origins
  | @fork tail original cursor left right missing observed =>
    have path := origins (.Follow original cursor) (by simp)
    refine extend (priorFrames origins) ?_
    intro frame present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl
    · exact ⟨path, inspected cursor (.Application left right) observed, trivial⟩
    · trivial
    · trivial
  | exit left right saved => exact priorFrames origins

def FrameScoped (allowed : Finset View) : readback.Frame View → Prop
  | .Enter v | .Follow _ v => v ∈ allowed
  | .Exit .. => True

def StackScoped (allowed : Finset View) (frames : List (readback.Frame View)) : Prop :=
  ∀ frame ∈ frames, FrameScoped allowed frame

def frameWeight (rank : View → Nat) : readback.Frame View → Nat
  | .Enter v => 4 * rank v + 1
  | .Follow _ v => 4 * rank v
  | .Exit .. => 1

def stackWeight (rank : View → Nat) (frames : List (readback.Frame View)) : Nat :=
  (frames.map (frameWeight rank)).sum

private theorem valid_rank_pos {nodes : Slice Node} {symbol : Nat → Sym} {env : Slice (Option View)}
    {v : View} {rank : Nat} (valid : ViewRank nodes symbol env v rank) : 0 < rank := by
  obtain ⟨t, out, raw, expanded⟩ := valid
  cases expanded <;> omega

private theorem app_rank_sum {nodes : Slice Node} {symbol : Nat → Sym} {env : Slice (Option View)}
    {v l r : View} {rank : Nat} (valid : ViewRank nodes symbol env v rank)
    (head : HeadAt nodes env.val.length v (.App l r)) :
    ∃ left right, ViewRank nodes symbol env l left ∧ ViewRank nodes symbol env r right ∧ rank = left + right + 1 := by
  obtain ⟨t, out, raw, expanded⟩ := valid
  cases raw with
  | var root => cases head_unique root head
  | sym root => cases head_unique root head
  | app root hl hr =>
    obtain ⟨rfl, rfl⟩ := view.Head.App.inj (head_unique root head)
    cases expanded with
    | app left right => exact ⟨_, _, ⟨_, _, hl, left⟩, ⟨_, _, hr, right⟩, rfl⟩

private theorem kept_scope {allowed : Finset View} {tail new old : List (readback.Frame View)}
    (held : StackScoped allowed (tail ++ old)) (received : StackScoped allowed new) :
    StackScoped allowed (tail ++ new) :=
  fun f atUpdated => (List.mem_append.mp atUpdated).elim
    (fun earlier => held f (List.mem_append_left _ earlier)) (received f)

theorem Receipt.decreases {S : Type} {memo : S → View → Option Usize} {observed : S → View → readback.Root View → Prop}
    {nodes : Slice Node} {env : Slice (Option View)} {symbol : Nat → Sym}
    {allowed : Finset View} {rank : View → Nat} (capture : CapturedViews nodes env symbol allowed rank)
    (inspected : ∀ state key head, key ∈ allowed → observed state key head → RootAt nodes env key head)
    {old after : S} {before next : List (readback.Frame View)}
    (receipt : Receipt memo observed old before after next) (valid : StackScoped allowed before) :
    StackScoped allowed next ∧ stackWeight rank next < stackWeight rank before := by
  have earlier {tail top : List (readback.Frame View)} (prior : StackScoped allowed (tail ++ top)) :
      StackScoped allowed tail :=
    fun f seen => prior f (List.mem_append_left _ seen)
  cases receipt with
  | cachedEnter known =>
    refine ⟨earlier valid, ?_⟩
    simp [stackWeight, frameWeight]
  | @freshEnter tail key known =>
    have admitted : key ∈ allowed := valid (.Enter key) (by simp)
    refine ⟨kept_scope valid ?_, ?_⟩
    · simpa [StackScoped, FrameScoped] using admitted
    · simp [stackWeight, frameWeight]
  | @cachedFollow tail key cursor after handle _ _ =>
    have admitted : cursor ∈ allowed := valid (.Follow key cursor) (by simp)
    have positive := valid_rank_pos (capture.ranked cursor admitted)
    refine ⟨earlier valid, ?_⟩
    simp [stackWeight, frameWeight]
    omega
  | @link tail key cursor next miss actual =>
    have admitted : cursor ∈ allowed := valid (.Follow key cursor) (by simp)
    have linked : Link nodes env cursor next := inspected old cursor (.Link next) admitted actual
    have nextAllowed := capture.hop cursor next admitted linked
    obtain ⟨lower, decreases, nextRank⟩ := (capture.ranked cursor admitted).hop_lt linked
    have declines : rank next < rank cursor := nextRank.unique (capture.ranked next nextAllowed) ▸ decreases
    refine ⟨kept_scope valid ?_, ?_⟩
    · simpa [StackScoped, FrameScoped] using nextAllowed
    · simp [stackWeight, frameWeight]
      omega
  | @leaf tail key cursor after handle _ _ _ =>
    have admitted : cursor ∈ allowed := valid (.Follow key cursor) (by simp)
    have positive := valid_rank_pos (capture.ranked cursor admitted)
    refine ⟨earlier valid, ?_⟩
    simp [stackWeight, frameWeight]
    omega
  | @fork tail key cursor left right miss actual =>
    have admitted : cursor ∈ allowed := valid (.Follow key cursor) (by simp)
    have host : HeadAt nodes env.val.length cursor (.App left right) :=
      inspected old cursor (.Application left right) admitted actual
    obtain ⟨leftAllowed, rightAllowed⟩ := capture.child cursor left right admitted host
    obtain ⟨a, b, hl, hr, weights⟩ := app_rank_sum (capture.ranked cursor admitted) host
    rw [hl.unique (capture.ranked left leftAllowed), hr.unique (capture.ranked right rightAllowed)] at weights
    refine ⟨kept_scope valid ?_, ?_⟩
    · intro f seen
      simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl | rfl
      · trivial
      · exact rightAllowed
      · exact leftAllowed
    · simp [stackWeight, frameWeight, weights]
      omega
  | exit left right stored =>
    refine ⟨earlier valid, ?_⟩
    simp [stackWeight, frameWeight]

/-- A suspended native readback retains scoped frames and strictly
reduces the work for its current root, including its first visit. -/
theorem pending_stack_decreases {S : Type} (copy : core.marker.Copy View)
    {store : readback.ReadStore S View} {memo : S → View → Option Usize}
    {observed : S → View → readback.Root View → Prop}
    (laws : StoreLaws store memo observed)
    {nodes : Slice Node} {env : Slice (Option View)} {symbol : Nat → Sym}
    {allowed : Finset View} {rank : View → Nat} (capture : CapturedViews nodes env symbol allowed rank)
    (inspected : ∀ state key head, key ∈ allowed → observed state key head → RootAt nodes env key head)
    {root : View} {pending next : alloc.vec.Vec (readback.Frame View)} {state after : S}
    (valid : StackScoped allowed (startupStack pending.val root))
    (ran : readback.service copy store pending state root = .ok (.Ok none, next, after)) :
    StackScoped allowed (startupStack next.val root) ∧
      stackWeight rank (startupStack next.val root) < stackWeight rank (startupStack pending.val root) := by
  have served := service_receipt copy laws pending state root
  rw [ran, WP.spec_ok] at served
  obtain ⟨receipt, nonempty⟩ := served
  have shape : startupStack next.val root = next.val := by
    cases frames : next.val
    · exact (nonempty frames).elim
    · rfl
  rw [shape]
  exact receipt.decreases capture inspected valid

inductive ServicePauses {S : Type} (copy : core.marker.Copy View) (store : readback.ReadStore S View)
    (root : View) (start : alloc.vec.Vec (readback.Frame View)) (initial : S) :
    Nat → alloc.vec.Vec (readback.Frame View) → S → Prop where
  | root : ServicePauses copy store root start initial 0 start initial
  | next {used : Nat} {prior after : alloc.vec.Vec (readback.Frame View)} {before current : S} :
      ServicePauses copy store root start initial used prior before →
      readback.service copy store prior before root = .ok (.Ok none, after, current) →
      ServicePauses copy store root start initial (used + 1) after current

structure ServiceCompletion {S : Type} (copy : core.marker.Copy View) (store : readback.ReadStore S View)
    (memo : S → View → Option Usize) (root : View) (start : alloc.vec.Vec (readback.Frame View)) (initial : S) : Prop where
  completed : ∃ (used : Nat) (before after : alloc.vec.Vec (readback.Frame View)) (held final : S)
    (result : core.result.Result (Option Usize) AnswerError),
    ServicePauses copy store root start initial used before held ∧
    readback.service copy store before held root = .ok (result, after, final) ∧
    match result with
    | .Ok (some handle) => ReturnedAt root (memo final) after.val (some handle)
    | .Ok none => False
    | .Err _ => True

/-- No successful Continue can repeat indefinitely. A returned capacity
or malformed error remains an error instead of being reported as a row. -/
theorem service_eventually_returns {S : Type} (copy : core.marker.Copy View)
    {store : readback.ReadStore S View} {memo : S → View → Option Usize}
    {observed : S → View → readback.Root View → Prop}
    (laws : StoreLaws store memo observed)
    {nodes : Slice Node} {env : Slice (Option View)} {symbol : Nat → Sym}
    {allowed : Finset View} {rank : View → Nat} (capture : CapturedViews nodes env symbol allowed rank)
    (inspected : ∀ state key head, key ∈ allowed → observed state key head → RootAt nodes env key head)
    (root : View) {start pending : alloc.vec.Vec (readback.Frame View)} {initial current : S} {used : Nat}
    (served : ServicePauses copy store root start initial used pending current)
    (valid : StackScoped allowed (startupStack pending.val root)) :
    ServiceCompletion copy store memo root start initial := by
  have native := service_receipt copy laws pending current root
  obtain ⟨⟨result, next, after⟩, ran, exactResult⟩ := result_exact native
  cases result with
  | Err error => exact ⟨used, pending, next, current, after, _, served, ran, trivial⟩
  | Ok output =>
    obtain ⟨_, returned⟩ := exactResult
    cases output with
    | some handle =>
      exact ⟨used, pending, next, current, after, _, served, ran, returned⟩
    | none =>
      obtain ⟨scopeAfter, less⟩ := pending_stack_decreases copy laws capture inspected valid ran
      exact service_eventually_returns copy laws capture inspected root (served.next ran) scopeAfter
termination_by stackWeight rank (startupStack pending.val root)
decreasing_by exact less

theorem ServicePauses.account {S : Type} {copy : core.marker.Copy View} {store : readback.ReadStore S View}
    {memo : S → View → Option Usize} {observed : S → View → readback.Root View → Prop}
    (laws : StoreLaws store memo observed)
    {nodes : Slice Node} {env : Slice (Option View)} {symbol : Nat → Sym}
    {allowed : Finset View} {rank : View → Nat} (capture : CapturedViews nodes env symbol allowed rank)
    (inspected : ∀ state key head, key ∈ allowed → observed state key head → RootAt nodes env key head)
    {root : View} {start pending : alloc.vec.Vec (readback.Frame View)} {initial current : S} {used : Nat}
    (served : ServicePauses copy store root start initial used pending current)
    (initialScope : StackScoped allowed (startupStack start.val root)) :
    StackScoped allowed (startupStack pending.val root) ∧
      used + stackWeight rank (startupStack pending.val root) ≤ stackWeight rank (startupStack start.val root) := by
  induction served with
  | root => exact ⟨initialScope, by simp⟩
  | @next used prior after before current earlier ran ih =>
    have checked := service_receipt copy laws prior before root
    rw [ran] at checked
    have posted := (WP.spec_ok _).mp checked
    have ⟨receipt, nonempty⟩ : Receipt memo observed before (startupStack prior.val root) current after.val ∧
        after.val ≠ [] := posted
    have nextAt : startupStack after.val root = after.val := by
      cases frames : after.val
      · exact (nonempty frames).elim
      · rfl
    obtain ⟨nextScoped, shrinks⟩ := receipt.decreases capture inspected ih.1
    have charged := ih.2
    rw [nextAt]
    exact ⟨nextScoped, by omega⟩

inductive RootSequence {S : Type} (copy : core.marker.Copy View) (store : readback.ReadStore S View)
    (memo : S → View → Option Usize) :
    List View → S → List Usize → S → Option AnswerError → Prop where
  | done (state : S) : RootSequence copy store memo [] state [] state none
  | emit {root : View} {rest : List View} {initial held next final : S} {used : Nat}
      {pending finished : alloc.vec.Vec (readback.Frame View)} {handle : Usize}
      {results : List Usize} {failure : Option AnswerError} :
      ServicePauses copy store root (alloc.vec.Vec.new _) initial used pending held →
      readback.service copy store pending held root = .ok (.Ok (some handle), finished, next) →
      ReturnedAt root (memo next) finished.val (some handle) →
      RootSequence copy store memo rest next results final failure →
      RootSequence copy store memo (root :: rest) initial (handle :: results) final failure
  | refuse {root : View} {rest : List View} {initial held after : S} {used : Nat}
      {pending finished : alloc.vec.Vec (readback.Frame View)} {error : AnswerError} :
      ServicePauses copy store root (alloc.vec.Vec.new _) initial used pending held →
      readback.service copy store pending held root = .ok (.Err error, finished, after) →
      RootSequence copy store memo (root :: rest) initial [] after (some error)

/-- The complete list of column and retained-constraint roots receives
finite native service in its original order. Each next root retains the
same native memo store returned by its predecessor. -/
theorem root_sequence_returns {S : Type} (copy : core.marker.Copy View)
    {store : readback.ReadStore S View} {memo : S → View → Option Usize}
    {observed : S → View → readback.Root View → Prop}
    (laws : StoreLaws store memo observed)
    {nodes : Slice Node} {env : Slice (Option View)} {symbol : Nat → Sym}
    {allowed : Finset View} {rank : View → Nat} (capture : CapturedViews nodes env symbol allowed rank)
    (arenas : S → Slice Node) (extensions : ∀ state, PrefixAt nodes (arenas state))
    (inspected : ∀ state key head, key ∈ allowed → observed state key head → RootAt (arenas state) env key head)
    (roots : List View) (included : ∀ root ∈ roots, root ∈ allowed) (initial : S) :
    ∃ results final failure, RootSequence copy store memo roots initial results final failure := by
  induction roots generalizing initial with
  | nil => exact ⟨[], initial, none, .done _⟩
  | cons root rest ih =>
    have source : root ∈ allowed := included root (List.mem_cons_self ..)
    have given : StackScoped allowed (startupStack (alloc.vec.Vec.new (readback.Frame View)).val root) := by
      intro item seen
      change item ∈ [.Enter root] at seen
      obtain rfl := List.mem_singleton.mp seen
      exact source
    have checked := service_eventually_returns copy laws capture
      (fun state key shape member observation => RootAt.beforeAppend capture member (extensions state) shape
        (inspected state key shape member observation)) root (ServicePauses.root (store := store) (initial := initial)) given
    obtain ⟨used, pending, finished, held, after, result, served, ran, returned⟩ := checked.completed
    cases result with
    | Err error => exact ⟨[], after, some error, .refuse served ran⟩
    | Ok output =>
      cases output with
      | none => exact returned.elim
      | some handle =>
        obtain ⟨results, final, failure, remaining⟩ := ih (fun candidate elsewhere =>
          included candidate (List.mem_cons_of_mem _ elsewhere)) after
        exact ⟨handle :: results, final, failure, .emit served ran returned remaining⟩

theorem RootSequence.length {S : Type} {copy : core.marker.Copy View}
    {store : readback.ReadStore S View} {memo : S → View → Option Usize}
    {roots : List View} {initial final : S} {results : List Usize} {failure : Option AnswerError}
    (completed : RootSequence copy store memo roots initial results final failure) (finished : failure = none) :
    results.length = roots.length := by
  induction completed with
  | done => rfl
  | emit _ _ _ _ ih => exact congrArg (· + 1) (ih finished)
  | refuse _ _ => cases finished

end

end RwLogAnswers.ReadbackFlow
