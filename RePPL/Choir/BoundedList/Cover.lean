import RePPL.Choir.BoundedList.Bound

/-! The occurrence rules include what the deterministic evaluator does.

`evalOp`, `evalOps` and `evalRegion` run on a store of plain entries. A tagged
store erases to it, and a live draw's marker erases to an undefined level. An
origin is clean when no draw marker lies inside it, and a store is tidy when
each level holds a marker or a clean value. From a tidy store the checker
describes, every prefix of an accepted block that the evaluator finishes is a
finished tagged run with the evaluator's own store. Nothing is assumed of what
follows the prefix.

The measure layer, where a draw is live, is a separate result.
-/

set_option autoImplicit false

namespace RePPL.Choir.BoundedList.Reach

open RePPL.Ch RePPL.Choir.BoundedList.Analysis

/-! ### The type of an evaluator answer -/

/-- An evaluator answer, when there is one, has this type. -/
def Typed (ty : Ty) (answer : Option Entry) : Prop :=
  ∀ entry, answer = some entry → entry.ty = ty

theorem typed_none {ty : Ty} : Typed ty none := fun _ found => by cases found

theorem typed_some {ty : Ty} {entry : Entry} (typed : entry.ty = ty) : Typed ty (some entry) :=
  fun _ found => by cases found; exact typed

theorem typed_map {α : Type} {ty : Ty} {source : Option α} {wrap : α → Entry}
    (typed : ∀ value, (wrap value).ty = ty) : Typed ty (source.map wrap) := by
  intro entry found
  simp only [Option.map_eq_some_iff] at found
  obtain ⟨value, -, rfl⟩ := found
  exact typed value

theorem typed_bind {α : Type} {ty : Ty} {source : Option α} {next : α → Option Entry}
    (typed : ∀ value, Typed ty (next value)) : Typed ty (source.bind next) := by
  intro entry found
  simp only [Option.bind_eq_some_iff] at found
  obtain ⟨value, -, later⟩ := found
  exact typed value entry later

theorem typed_else {ty : Ty} {first second : Option Entry} (onFirst : Typed ty first)
    (onSecond : Typed ty second) : Typed ty (first <|> second) := by
  cases first with
  | none => exact fun entry found => onSecond entry found
  | some value => exact fun entry found => onFirst entry found

theorem reduce_typed (op : Reduction) (found : Option Entry) (ty : Ty) :
    Typed ty (reduceEntry op found ty) := by
  unfold reduceEntry
  split <;> first | exact typed_some rfl | exact typed_none

-- The evaluator's last equation says that an operation no earlier row matches
-- has no answer. Its premises are the rows, so it splits a proof by them
-- without the match's splitter, which does not elaborate in the default budget.
set_option maxHeartbeats 3200000 in
/-- The evaluator's result has the operation's declared type. -/
@[trust_claim] theorem evalOp_typed {store : Store} {next : Nat} {op : Op} {entry : Entry}
    (ran : evalOp store next op = some entry) : entry.ty = op.result := by
  refine Classical.byContradiction fun bad => ?_
  have missed : evalOp store next op = none := by
    apply evalOp_unmatched
    all_goals
      intros
      subst_vars
      refine bad ((?_ : Typed _ _) entry ran)
      simp only [evalOp, evalIndexArith, Option.bind_eq_bind, Option.pure_def]
      repeat' first
        | exact typed_none
        | exact typed_some rfl
        | exact typed_map fun _ => rfl
        | exact reduce_typed _ _ _
        | refine typed_bind fun _ => ?_
        | refine typed_else ?_ ?_
        | split
  rw [missed] at ran
  cases ran

set_option maxHeartbeats 1600000 in
/-- The deterministic evaluator has no answer at a code operation. -/
theorem evalOp_code {store : Store} {next : Nat} {op : Op}
    (code : op.mnemonic = .codeCase ∨ op.mnemonic = .vmap ∨ op.mnemonic = .loop ∨
      op.mnemonic = .uniform ∨ op.mnemonic = .categorical ∨ op.mnemonic = .listIterate) :
    evalOp store next op = none := by
  apply evalOp_unmatched
  all_goals
    intros
    subst_vars
    simp [Op.mnemonic] at code

theorem read_some {entry : Entry} {ty : Ty} {value : Value ty}
    (found : entry.read ty = some value) : entry = ⟨ty, value⟩ := by
  cases entry with
  | mk actual stored =>
      unfold Entry.read at found
      split at found
      · rename_i same
        dsimp only at same
        subst same
        cases found
        rfl
      · cases found

/-! ### Stores the evaluator's store determines -/

/-- An origin with no live draw inside it. A closure is clean when the store
it captured holds, at each level, a draw's marker or a clean value. -/
inductive Clean : Origin → Prop where
  | data : Clean .data
  | pair {left right : Origin} (onLeft : Clean left) (onRight : Clean right) :
      Clean (.pair left right)
  | arm {payload : Origin} (inside : Clean payload) : Clean (.arm payload)
  | lanes {shape : Shape} {lane : Shape.Index shape → Origin}
      (each : ∀ index, Clean (lane index)) : Clean (.lanes shape lane)
  | closure {level : Nat} {region : Region} {captured : TaggedStore}
      (snapshot : ∀ probe entry origin, captured probe = some (entry, origin) →
        origin ≠ .draw → Clean origin) : Clean (.closure level region captured)

/-- Every level holds a draw's marker or a clean value. -/
def Tidy (store : TaggedStore) : Prop :=
  ∀ probe entry origin, store probe = some (entry, origin) → origin ≠ .draw → Clean origin

theorem Clean.live {origin : Origin} (clean : Clean origin) : origin ≠ .draw := by
  intro same
  subst same
  cases clean

theorem Clean.left {origin : Origin} (clean : Clean origin) : Clean origin.left := by
  cases clean <;> first | assumption | exact .data

theorem Clean.right {origin : Origin} (clean : Clean origin) : Clean origin.right := by
  cases clean <;> first | assumption | exact .data

theorem Clean.payload {origin : Origin} (clean : Clean origin) : Clean origin.payload := by
  cases clean <;> first | assumption | exact .data

theorem Clean.lane {origin : Origin} (clean : Clean origin) (shape : Shape)
    (index : Shape.Index shape) : Clean (origin.lane shape index) := by
  cases clean with
  | lanes each =>
      simp only [Origin.lane]
      split
      · exact each _
      · exact .data
  | _ => exact .data

theorem Tidy.empty : Tidy (fun _ => none) := fun _ _ _ found => by cases found

/-- Binding a level keeps a store tidy when the value is clean. A draw's
marker asks nothing. -/
theorem Tidy.put {store : TaggedStore} {entry : Entry} {origin : Origin} (tidy : Tidy store)
    (clean : origin ≠ .draw → Clean origin) (level : Nat) :
    Tidy (store.set level (entry, origin)) := by
  intro probe found other inStore live
  by_cases same : probe = level
  · simp only [TaggedStore.set, same, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at inStore
    obtain ⟨-, rfl⟩ := inStore
    exact clean live
  · simp only [TaggedStore.set, same, ↓reduceIte] at inStore
    exact tidy probe found other inStore live

/-- The evaluator's store after a value that is no draw's marker is bound. -/
theorem erase_set (store : TaggedStore) (level : Nat) (entry : Entry) {origin : Origin}
    (live : origin ≠ .draw) :
    (store.set level (entry, origin)).erase = store.erase.set level entry := by
  funext probe
  by_cases same : probe = level
  · cases origin <;> first
      | exact absurd rfl live
      | simp [TaggedStore.erase, TaggedStore.set, Store.set, same]
  · simp [TaggedStore.erase, TaggedStore.set, Store.set, same]

/-- What the evaluator sees at a level of a tidy store is a clean value the
tagged store holds there. -/
theorem Tidy.seen {store : TaggedStore} {level : Nat} {entry : Entry} (tidy : Tidy store)
    (found : store.erase level = some entry) :
    ∃ origin, store level = some (entry, origin) ∧ store.visible level = some (entry, origin) ∧
      Clean origin := by
  obtain ⟨origin, inStore⟩ := erase_some found
  have live : origin ≠ .draw := by
    rintro rfl
    simp [TaggedStore.erase, inStore] at found
  refine ⟨origin, inStore, ?_, tidy level entry origin inStore live⟩
  cases origin <;> first | exact absurd rfl live | simp [TaggedStore.visible, inStore]

theorem Tidy.read {store : TaggedStore} {level : Nat} {ty : Ty} {value : Value ty}
    (tidy : Tidy store) (found : store.erase.read level ty = some value) :
    ∃ origin, store level = some (⟨ty, value⟩, origin) ∧
      store.visible level = some (⟨ty, value⟩, origin) ∧ Clean origin := by
  unfold Store.read at found
  split at found
  · cases found
  · rename_i entry inStore
    obtain ⟨origin, tagged, seen, clean⟩ := tidy.seen inStore
    obtain rfl := read_some (entry := entry) found
    exact ⟨origin, tagged, seen, clean⟩

theorem Tidy.origin {store : TaggedStore} {level : Nat} {entry : Entry} (tidy : Tidy store)
    (found : store.erase level = some entry) : Clean (store.origin level) := by
  obtain ⟨origin, inStore, -, clean⟩ := tidy.seen found
  simpa only [TaggedStore.origin, inStore] using clean

theorem Tidy.fetched {store : TaggedStore} {level : Nat} {ty : Ty} {value : Value ty}
    (tidy : Tidy store) (found : store.erase.read level ty = some value) :
    Clean (store.origin level) := by
  obtain ⟨origin, inStore, -, clean⟩ := tidy.read found
  simpa only [TaggedStore.origin, inStore] using clean

/-- A region the evaluator runs at a clean argument runs its body from the
tagged store that binds the argument. -/
theorem evalRegion_erase (store : TaggedStore) (next : Nat) (region : Region) (entry : Entry)
    {origin : Origin} (live : origin ≠ .draw) :
    evalRegion store.erase next region entry =
      (evalOps (store.set next (entry, origin)).erase (next + 1) region.body).bind fun final =>
        final region.result := by
  rw [evalRegion, erase_set store next entry live]

/-! ### What the induction on the fuel carries -/

/-- A region's answer is what a finished tagged run of its body yields, at a
clean origin. -/
abbrev Yields (store : TaggedStore) (next : Nat) (body : Region) (answer : Entry) : Prop :=
  ∃ finished origin, CompleteBlock store next body.body finished ∧
    finished body.result = some (answer, origin) ∧ Clean origin

def OpCovered (fuel : Nat) : Prop :=
  ∀ (capacity : Nat) (environment : Environment) (store : TaggedStore) (next : Nat) (op : Op)
    (summary : Summary) (entry : Entry),
    operation fuel capacity environment next op = some summary → EnvRelated environment store →
    Tidy store → evalOp store.erase next op = some entry →
    ∃ origin, CompleteOp store next op (entry, origin) ∧ Clean origin

def BlockCovered (fuel : Nat) : Prop :=
  ∀ (capacity : Nat) (environment : Environment) (store : TaggedStore) (next : Nat)
    (ops : List Op) (final : Environment) (middle : Store),
    operations fuel capacity environment next ops = some final → EnvRelated environment store →
    Tidy store → evalOps store.erase next ops = some middle →
    ∃ finished, CompleteBlock store next ops finished ∧ finished.erase = middle ∧ Tidy finished

def RegionCovered (fuel : Nat) : Prop :=
  ∀ (capacity : Nat) (environment : Environment) (store : TaggedStore) (next : Nat)
    (body : Region) (argument summary : Summary) (entry : Entry) (origin : Origin)
    (answer : Entry),
    region fuel capacity environment next body argument = some summary →
    EnvRelated environment store → Covers argument (entry, origin) →
    body.argument.isSome = true → Tidy store → Clean origin →
    evalRegion store.erase next body entry = some answer →
    Yields (store.set next (entry, origin)) (next + 1) body answer

def ApplyCovered (fuel : Nat) : Prop :=
  ∀ (capacity : Nat) (function argument summary : Summary) (callee : Entry) (level : Nat)
    (body : Region) (captured : TaggedStore) (entry : Entry) (origin : Origin) (answer : Entry),
    Analysis.apply fuel capacity function argument = some summary →
    Covers function (callee, .closure level body captured) → Covers argument (entry, origin) →
    Tidy captured → Clean origin →
    evalRegion captured.erase (level + 1) body entry = some answer →
    Yields (captured.set (level + 1) (entry, origin)) (level + 2) body answer

def FoldCovered (fuel : Nat) : Prop :=
  ∀ (capacity length : Nat) (function initial summary : Summary) (level : Nat) (region : Region)
    (captured : TaggedStore) (element result : Ty)
    (stepValue : Value (.arrow element (.arrow result result))) (list : List (Value element))
    (start answer : Value result) (origin : Origin),
    fold fuel capacity length function initial = some summary →
    Covers function
      (⟨.arrow element (.arrow result result), stepValue⟩, .closure level region captured) →
    elementCarried element = true → list.length ≤ length →
    Covers initial (⟨result, start⟩, origin) → Tidy captured → Clean origin →
    list.foldrM (fun head rest => (stepValue head).bind fun stepped => stepped rest) start =
      some answer →
    ∃ final, Folded (.closure level region captured) element list (⟨result, start⟩, origin)
      (⟨result, answer⟩, final) ∧ Clean final

/-! ### One operation of each kind -/

theorem atomic_covered {store : TaggedStore} {next : Nat} {op : Op} {entry : Entry}
    (flat : op.regions = []) (direct : op.mnemonic ≠ .app ∧ op.mnemonic ≠ .listFold)
    (ran : evalOp store.erase next op = some entry) (clean : Clean (flow store op)) :
    ∃ origin, CompleteOp store next op (entry, origin) ∧ Clean origin :=
  ⟨_, .atomic flat direct ran (evalOp_typed ran), clean⟩

set_option maxHeartbeats 1600000 in
/-- A region-free operation the checker accepts finishes by the rule for its
kind, at a clean origin. -/
theorem flat_covered {environment : Environment} {store : TaggedStore} {next : Nat} {op : Op}
    {summary : Summary} {entry : Entry} (tidy : Tidy store)
    (flat : direct environment next op = some summary)
    (ran : evalOp store.erase next op = some entry) :
    ∃ origin, CompleteOp store next op (entry, origin) ∧ Clean origin := by
  have inverted := ran
  unfold direct at flat
  split at flat
  · exact atomic_covered rfl (by simp [Op.mnemonic]) ran .data
  · exact atomic_covered rfl (by simp [Op.mnemonic]) ran .data
  · exact atomic_covered rfl (by simp [Op.mnemonic]) ran .data
  · simp only [evalOp, Option.map_eq_some_iff] at inverted
    obtain ⟨_, read, -⟩ := inverted
    exact atomic_covered rfl (by simp [Op.mnemonic]) ran (.arm (tidy.fetched read))
  · simp only [evalOp, Option.map_eq_some_iff] at inverted
    obtain ⟨_, read, -⟩ := inverted
    exact atomic_covered rfl (by simp [Op.mnemonic]) ran (.arm (tidy.fetched read))
  · cases flat
  · cases flat
  · refine atomic_covered rfl (by simp [Op.mnemonic]) ran ?_
    simp only [evalOp, Option.bind_eq_some_iff] at inverted
    obtain ⟨found, seen, projected⟩ := inverted
    obtain ⟨origin, inStore, -, clean⟩ := tidy.seen seen
    split at projected
    · simp only [flow, inStore]
      split
      · exact clean.lane _ _
      · exact .data
    · cases projected
  · simp only [evalOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at inverted
    obtain ⟨_, readHead, _, readRest, -⟩ := inverted
    exact atomic_covered rfl (by simp [Op.mnemonic]) ran
      (.pair (tidy.fetched readHead) (tidy.fetched readRest))
  · cases flat
  · simp only [evalOp, Option.bind_eq_some_iff] at inverted
    obtain ⟨_, found, -⟩ := inverted
    exact atomic_covered rfl (by simp [Op.mnemonic]) ran (tidy.origin found).left
  · simp only [evalOp, Option.bind_eq_some_iff] at inverted
    obtain ⟨_, found, -⟩ := inverted
    exact atomic_covered rfl (by simp [Op.mnemonic]) ran (tidy.origin found).right
  · simp only [evalOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at inverted
    obtain ⟨flag, readFlag, _, read, -⟩ := inverted
    cases flag <;>
      exact atomic_covered rfl (by simp [Op.mnemonic]) ran
        (by simpa only [flow, readFlag] using tidy.fetched read)
  · simp only [evalOp, Option.map_eq_some_iff] at inverted
    obtain ⟨_, read, -⟩ := inverted
    exact atomic_covered rfl (by simp [Op.mnemonic]) ran (tidy.fetched read)
  · simp only [evalOp] at ran
    split at ran
    · rename_i bound
      cases ran
      exact ⟨_, .lam bound, .closure tidy⟩
    · cases ran
  · rename_i notNil notCons notView notInl notInr strayInl strayInr notIndex notPair strayPair
      notFirst notSecond notSelect notRet notLam
    split at flat
    · rename_i flag
      have pieces := flag
      simp only [headOperation, Bool.and_eq_true, List.isEmpty_iff] at pieces
      refine atomic_covered pieces.1.1.2 ⟨?_, ?_⟩ ran ?_
      · intro same
        simp [headOperation, same] at flag
      · intro same
        simp [headOperation, same] at flag
      · unfold flow
        split <;> first
          | exact .data
          | (exfalso
             first
               | (apply strayPair; rfl) | (apply notFirst; rfl) | (apply notSecond; rfl)
               | (apply strayInl; rfl) | (apply strayInr; rfl) | (apply notRet; rfl)
               | (apply notSelect; rfl) | (apply notIndex; rfl))
    · cases flat

set_option maxHeartbeats 800000 in
/-- What the evaluator's two reads at a call find in the tagged store, and the
checker's call for them. -/
theorem app_read {fuel capacity next function argument : Nat} {environment : Environment}
    {store : TaggedStore} {result domain codomain : Ty} {attributes : List (String × Attr)}
    {summary : Summary} {apply : Value (.arrow domain codomain)} {value : Value domain}
    (checked : operation (fuel + 1) capacity environment next
      (.mk .app [function, argument] result attributes []) = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store)
    (callee : store.erase function = some ⟨.arrow domain codomain, apply⟩)
    (operand : store.erase.read argument domain = some value) :
    ∃ (level : Nat) (region : Region) (captured : TaggedStore) (origin : Origin)
      (onFunction onArgument : Summary),
      store function = some (⟨.arrow domain codomain, apply⟩, .closure level region captured) ∧
      store.visible argument = some (⟨domain, value⟩, origin) ∧
      apply = lamValue captured.erase level region domain codomain ∧
      Analysis.apply fuel capacity onFunction onArgument = some summary ∧
      Covers onFunction (⟨.arrow domain codomain, apply⟩, .closure level region captured) ∧
      Covers onArgument (⟨domain, value⟩, origin) ∧ Tidy captured ∧ Clean origin := by
  simp only [operation, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at checked
  obtain ⟨onFunction, inFunction, onArgument, inArgument, answer, applied, kept⟩ := checked
  obtain ⟨rfl, -⟩ := kept_fits kept
  obtain ⟨functionOrigin, inStore, -, functionClean⟩ := tidy.seen callee
  obtain ⟨origin, inOperand, seen, clean⟩ := tidy.read operand
  have covered := related _ _ _ inFunction inStore
  have again := covered
  cases covered with
  | closure bound snapshot =>
      cases functionClean with
      | closure capturedTidy =>
          exact ⟨_, _, _, origin, _, onArgument, inStore, seen, rfl, applied, again,
            related _ _ _ inArgument inOperand, capturedTidy, clean⟩
  | _ => simp [Analysis.apply] at applied

set_option maxHeartbeats 800000 in
theorem app_covered {fuel capacity next function argument : Nat} {environment : Environment}
    {store : TaggedStore} {result : Ty} {attributes : List (String × Attr)} {summary : Summary}
    {entry : Entry} (onApply : ApplyCovered fuel) (related : EnvRelated environment store)
    (tidy : Tidy store)
    (checked : operation (fuel + 1) capacity environment next
      (.mk .app [function, argument] result attributes []) = some summary)
    (ran : evalOp store.erase next (.mk .app [function, argument] result attributes []) =
      some entry) :
    ∃ origin, CompleteOp store next (.mk .app [function, argument] result attributes [])
      (entry, origin) ∧ Clean origin := by
  simp only [evalOp, Option.bind_eq_some_iff] at ran
  obtain ⟨⟨ty, stored⟩, callee, rest⟩ := ran
  cases ty with
  | arrow domain codomain =>
      dsimp only at rest
      split at rest
      · rename_i same
        subst same
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at rest
        obtain ⟨value, operand, answer, called, rfl⟩ := rest
        obtain ⟨level, region, captured, origin, onFunction, onArgument, inStore, seen, rfl,
          applied, coveredFunction, coveredArgument, capturedTidy, clean⟩ :=
          app_read checked related tidy callee operand
        simp only [lamValue, Option.bind_eq_some_iff] at called
        obtain ⟨inner, ranRegion, readInner⟩ := called
        obtain rfl := read_some readInner
        obtain ⟨finished, final, body, yielded, done⟩ := onApply capacity onFunction onArgument
          summary _ level region captured _ origin _ applied coveredFunction coveredArgument
          capturedTidy clean ranRegion
        exact ⟨final, .app inStore seen body yielded rfl, done⟩
      · cases rest
  | _ => cases rest

set_option maxHeartbeats 800000 in
theorem case_covered {fuel capacity next scrutinee : Nat} {environment : Environment}
    {store : TaggedStore} {result : Ty} {attributes : List (String × Attr)}
    {onLeft onRight : Region} {summary : Summary} {entry : Entry}
    (onRegion : RegionCovered fuel) (related : EnvRelated environment store) (tidy : Tidy store)
    (checked : operation (fuel + 1) capacity environment next
      (.mk .valueCase [scrutinee] result attributes [onLeft, onRight]) = some summary)
    (ran : evalOp store.erase next
      (.mk .valueCase [scrutinee] result attributes [onLeft, onRight]) = some entry) :
    ∃ origin, CompleteOp store next
      (.mk .valueCase [scrutinee] result attributes [onLeft, onRight]) (entry, origin) ∧
      Clean origin := by
  obtain ⟨first, second, left, right, inEnvironment, -, armedLeft, armedRight, -⟩ :=
    case_checked (.inl rfl) checked
  cases boundLeft : onLeft.argument with
  | none => simp [evalOp, boundLeft] at ran
  | some domain =>
      cases boundRight : onRight.argument with
      | none => simp [evalOp, boundLeft, boundRight] at ran
      | some other =>
          simp only [evalOp, boundLeft, boundRight, Option.bind_eq_some_iff] at ran
          obtain ⟨value, read, rest⟩ := ran
          obtain ⟨origin, inStore, -, clean⟩ := tidy.read read
          cases related _ _ _ inEnvironment inStore with
          | inl active =>
              simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at rest
              obtain ⟨inner, ranRegion, answer, readInner, rfl⟩ := rest
              obtain rfl := read_some readInner
              obtain ⟨finished, final, body, yielded, done⟩ := onRegion capacity environment
                store (next + 1) onLeft first left _ origin.payload _
                (armedLeft (present active)) related active (by simp [boundLeft]) tidy
                clean.payload ranRegion
              exact ⟨final, .left (.inl rfl) boundLeft inStore body yielded rfl, done⟩
          | inr active =>
              simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at rest
              obtain ⟨inner, ranRegion, answer, readInner, rfl⟩ := rest
              obtain rfl := read_some readInner
              obtain ⟨finished, final, body, yielded, done⟩ := onRegion capacity environment
                store (next + 1 + onLeft.levels) onRight second right _ origin.payload _
                (armedRight (present active)) related active (by simp [boundRight]) tidy
                clean.payload ranRegion
              exact ⟨final, .right (.inl rfl) boundRight inStore body yielded rfl, done⟩

set_option maxHeartbeats 800000 in
theorem tabulate_covered {fuel capacity next : Nat} {environment : Environment}
    {store : TaggedStore} {shape : Shape} {element : Ty} {attributes : List (String × Attr)}
    {body : Region} {summary : Summary} {entry : Entry} (onRegion : RegionCovered fuel)
    (related : EnvRelated environment store) (tidy : Tidy store)
    (checked : operation (fuel + 1) capacity environment next
      (.mk .tabulate [] (.tensor shape element) attributes [body]) = some summary)
    (ran : evalOp store.erase next (.mk .tabulate [] (.tensor shape element) attributes [body]) =
      some entry) :
    ∃ origin, CompleteOp store next (.mk .tabulate [] (.tensor shape element) attributes [body])
      (entry, origin) ∧ Clean origin := by
  simp only [operation, Option.bind_eq_bind, Option.pure_def, Option.bind_some] at checked
  obtain ⟨item, -, -, onBody⟩ := lanes_checked checked
  simp only [evalOp] at ran
  split at ran
  · rename_i bound
    simp only [Option.map_eq_some_iff] at ran
    obtain ⟨table, built, rfl⟩ := ran
    have lane : ∀ index, ∃ pair : TaggedStore × Origin,
        CompleteBlock (store.set (next + 1) (⟨.index shape, index⟩, .data)) (next + 2) body.body
          pair.1 ∧
        pair.1 body.result = some (⟨element, table index⟩, pair.2) ∧ Clean pair.2 := by
      intro index
      have ranLane := Shape.product_eq_some shape built index
      simp only [Option.bind_eq_some_iff] at ranLane
      obtain ⟨inner, ranRegion, readInner⟩ := ranLane
      obtain rfl := read_some readInner
      obtain ⟨finished, final, done, yielded, clean⟩ := onRegion capacity environment store
        (next + 1) body .plain item ⟨.index shape, index⟩ .data _ (onBody index) related
        (.plain rfl) (by simp [bound]) tidy .data ranRegion
      exact ⟨(finished, final), done, yielded, clean⟩
    obtain ⟨choice, chosen⟩ := Classical.axiomOfChoice lane
    exact ⟨_, .tabulate bound (fun index => (chosen index).1) (fun index => (chosen index).2.1),
      .lanes fun index => (chosen index).2.2⟩
  · cases ran

/-! ### Folds -/

/-- A fold over the back, then one over the front, is a fold over the
append. -/
theorem folded_join {step : Origin} {element : Ty} {start middle answer : Tagged} :
    (front back : List (Value element)) → Folded step element back start middle →
    Folded step element front middle answer → Folded step element (front ++ back) start answer
  | [], _, onBack, onFront => by
      cases onFront
      exact onBack
  | head :: front, back, onBack, onFront => by
      cases onFront with
      | visit suffix headCall partialCall tailCall yielded =>
          exact .visit (folded_join front back onBack suffix) headCall partialCall tailCall
            yielded

theorem fold_none {step : Origin} {element result : Ty} {list : List (Value element)}
    {visit : Value element → Value result → Option (Value result)} {start answer : Value result}
    {origin : Origin} (short : list.length ≤ 0) (clean : Clean origin)
    (ran : list.foldrM visit start = some answer) :
    ∃ final, Folded step element list (⟨result, start⟩, origin) (⟨result, answer⟩, final) ∧
      Clean final := by
  cases list with
  | nil =>
      simp only [List.foldrM_nil, Option.pure_def, Option.some.injEq] at ran
      subst ran
      exact ⟨origin, .empty, clean⟩
  | cons head tail =>
      simp only [List.length_cons] at short
      omega

set_option maxHeartbeats 800000 in
/-- One visit the evaluator finishes is the fold rule's two calls, and the
checker's answer for the visit describes its result. -/
theorem visit_covered {fuel capacity level : Nat} {function initial headSummary inner : Summary}
    {answer : Summary} {region : Region} {captured : TaggedStore} {element result : Ty}
    {stepValue : Value (.arrow element (.arrow result result))} (onApply : ApplyCovered fuel)
    (onFunction : Covers function
      (⟨.arrow element (.arrow result result), stepValue⟩, .closure level region captured))
    (carried : elementCarried element = true) (profiled : profile 0 element = some headSummary)
    (headApplied : Analysis.apply fuel capacity function headSummary = some inner)
    (tailApplied : Analysis.apply fuel capacity inner initial = some answer)
    (tidy : Tidy captured) {head : Value element} {accumulator next : Value result}
    {origin : Origin} {stepped : Value (.arrow result result)}
    (onAccumulator : Covers initial (⟨result, accumulator⟩, origin)) (clean : Clean origin)
    (headRan : stepValue head = some stepped) (tailRan : stepped accumulator = some next) :
    ∃ final, Folded (.closure level region captured) element [head]
      (⟨result, accumulator⟩, origin) (⟨result, next⟩, final) ∧ Clean final ∧
      Covers answer (⟨result, next⟩, final) := by
  have onHead := profile_covers 0 element headSummary profiled head .data
    (carried_within 0 element carried head)
  have outer := (sound fuel).2.2.2.1 capacity function headSummary inner _ level region captured
    (⟨element, head⟩, .data) headApplied onFunction onHead
  have again := onFunction
  cases onFunction with
  | plain flat => simp [elementCarried] at flat
  | closure bound snapshot =>
      simp only [lamValue, Option.bind_eq_some_iff] at headRan
      obtain ⟨curried, ranRegion, readCurried⟩ := headRan
      obtain rfl := read_some readCurried
      obtain ⟨first, between, headCall, partialCall, betweenClean⟩ := onApply capacity _
        headSummary inner _ level region captured _ .data _ headApplied again onHead tidy .data
        ranRegion
      have onStepped := outer.1 first _ headCall partialCall
      have onceMore := onStepped
      cases onStepped with
      | closure innerBound innerSnapshot =>
          cases betweenClean with
          | closure innerTidy =>
              simp only [lamValue, Option.bind_eq_some_iff] at tailRan
              obtain ⟨last, ranInner, readLast⟩ := tailRan
              obtain rfl := read_some readLast
              obtain ⟨second, final, tailCall, yielded, done⟩ := onApply capacity _ initial
                answer _ _ _ _ _ origin _ tailApplied onceMore onAccumulator innerTidy clean
                ranInner
              exact ⟨final, .visit .empty headCall partialCall tailCall yielded, done,
                ((sound fuel).2.2.2.1 capacity _ initial answer _ _ _ _ _ tailApplied
                  onceMore onAccumulator).1 second _ tailCall yielded⟩
      | _ => simp [Analysis.apply] at tailApplied

set_option maxHeartbeats 800000 in
theorem fold_cover {fuel : Nat} (onApply : ApplyCovered fuel) (onFold : FoldCovered fuel) :
    FoldCovered (fuel + 1) := by
  intro capacity length function initial summary level region captured element result stepValue
    list start answer origin checked onFunction carried short onStart tidy clean ran
  cases length with
  | zero => exact fold_none short clean ran
  | succ length =>
      rcases snoc_cases list with rfl | ⟨front, last, rfl⟩
      · exact fold_none (Nat.le_refl 0) clean ran
      · have again := onFunction
        cases onFunction with
        | plain flat => simp [elementCarried] at flat
        | closure bound snapshot =>
            simp only [fold, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
            obtain ⟨headSummary, profiled, inner, headApplied, visited, tailApplied, joined,
              unified, rest⟩ := checked
            simp only [List.foldrM_append, List.foldrM_cons, List.foldrM_nil, pure_bind,
              Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
            obtain ⟨middle, ⟨stepped, headRan, tailRan⟩, others⟩ := ran
            obtain ⟨between, single, betweenClean, onMiddle⟩ := visit_covered onApply again
              carried profiled headApplied tailApplied tidy onStart clean headRan tailRan
            obtain ⟨final, folded, done⟩ := onFold capacity length _ joined summary level region
              captured element result _ front middle answer between rest again carried
              (by simp only [List.length_append, List.length_cons, List.length_nil] at short
                  omega)
              (join_right onMiddle unified) tidy betweenClean others
            exact ⟨final, folded_join front [last] single folded, done⟩

set_option maxHeartbeats 800000 in
theorem fold_covered {fuel capacity next step initial values : Nat} {environment : Environment}
    {store : TaggedStore} {result : Ty} {attributes : List (String × Attr)} {summary : Summary}
    {entry : Entry} (onFold : FoldCovered fuel) (related : EnvRelated environment store)
    (tidy : Tidy store)
    (checked : operation (fuel + 1) capacity environment next
      (.mk .listFold [step, initial, values] result attributes []) = some summary)
    (ran : evalOp store.erase next (.mk .listFold [step, initial, values] result attributes []) =
      some entry) :
    ∃ origin, CompleteOp store next (.mk .listFold [step, initial, values] result attributes [])
      (entry, origin) ∧ Clean origin := by
  simp only [evalOp, Option.bind_eq_some_iff] at ran
  obtain ⟨found, source, rest⟩ := ran
  obtain ⟨valuesOrigin, inValues, -, -⟩ := tidy.seen source
  cases onValues : environment values with
  | none => simp [operation, onValues] at checked
  | some described =>
      cases described with
      | list length =>
          simp only [operation, onValues, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
            Option.bind_eq_some_iff] at checked
          obtain ⟨onStart, inInitial, function, inStep, answer, folded, kept⟩ := checked
          obtain ⟨rfl, -⟩ := kept_fits kept
          cases related _ _ _ onValues inValues with
          | list carried bounded =>
              simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
                Option.some.injEq] at rest
              obtain ⟨stepValue, readStep, start, readStart, last, visited, rfl⟩ := rest
              obtain ⟨stepOrigin, inStore, -, stepClean⟩ := tidy.read readStep
              obtain ⟨origin, inSeed, seen, clean⟩ := tidy.read readStart
              have onFunction := related _ _ _ inStep inStore
              have again := onFunction
              cases onFunction with
              | plain flat => simp [elementCarried] at flat
              | closure bound snapshot =>
                  cases stepClean with
                  | closure capturedTidy =>
                      obtain ⟨final, run, done⟩ := onFold capacity length _ onStart _ _ _ _ _
                        result _ _ start last origin folded again carried bounded
                        (related _ _ _ inInitial inSeed) capturedTidy clean visited
                      exact ⟨final, .fold inValues inStore seen run rfl, done⟩
      | _ => simp [operation, onValues] at checked

/-! ### The induction on the fuel -/

set_option maxHeartbeats 400000 in
theorem op_cover {fuel : Nat} (onRegion : RegionCovered fuel) (onApply : ApplyCovered fuel)
    (onFold : FoldCovered fuel) : OpCovered (fuel + 1) := by
  intro capacity environment store next op summary entry checked related tidy ran
  have original := checked
  unfold operation at checked
  split at checked
  · exact app_covered onApply related tidy original ran
  · exact case_covered onRegion related tidy original ran
  · cases (evalOp_code (.inl rfl)).symm.trans ran
  · exact tabulate_covered onRegion related tidy original ran
  · cases (evalOp_code (.inr (.inl rfl))).symm.trans ran
  · exact fold_covered onFold related tidy original ran
  · cases (evalOp_code (.inr (.inr (.inr (.inr (.inr rfl)))))).symm.trans ran
  · cases (evalOp_code (.inr (.inr (.inl rfl)))).symm.trans ran
  · cases (evalOp_code (.inr (.inr (.inr (.inl rfl))))).symm.trans ran
  · cases (evalOp_code (.inr (.inr (.inr (.inr (.inl rfl)))))).symm.trans ran
  · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at checked
    obtain ⟨answer, flat, -⟩ := checked
    exact flat_covered tidy flat ran

theorem block_none {store : TaggedStore} {next : Nat} {middle : Store}
    (ran : evalOps store.erase next [] = some middle) (tidy : Tidy store) :
    ∃ finished, CompleteBlock store next [] finished ∧ finished.erase = middle ∧
      Tidy finished := by
  simp only [evalOps, Option.some.injEq] at ran
  exact ⟨store, .nil, ran, tidy⟩

theorem block_cover {fuel : Nat} (onOp : OpCovered fuel) (onBlock : BlockCovered fuel) :
    BlockCovered (fuel + 1) := by
  intro capacity environment store next ops final middle checked related tidy ran
  cases ops with
  | nil => exact block_none ran tidy
  | cons op rest =>
      simp only [operations, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
      obtain ⟨answer, onFirst, onRest⟩ := checked
      simp only [evalOps, Option.bind_eq_some_iff] at ran
      obtain ⟨entry, ranFirst, ranRest⟩ := ran
      obtain ⟨origin, step, clean⟩ := onOp capacity environment store next op answer entry
        onFirst related tidy ranFirst
      have covered := ((sound fuel).1 capacity environment store next op answer onFirst
        related).1 _ step
      rw [← erase_set store next entry clean.live] at ranRest
      obtain ⟨finished, others, same, done⟩ := onBlock capacity _ _ _ rest final middle onRest
        (related.set covered next) (tidy.put (fun _ => clean) next) ranRest
      exact ⟨finished, .cons step others, same, done⟩

theorem region_cover {fuel : Nat} (onBlock : BlockCovered fuel) : RegionCovered (fuel + 1) := by
  intro capacity environment store next body argument summary entry origin answer checked related
    covered bound tidy clean ran
  cases fit : fits capacity argument with
  | false => simp [region, fit] at checked
  | true =>
      simp only [region, fit, bound, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
      obtain ⟨final, onBody, -⟩ := checked
      rw [evalRegion_erase store next body entry clean.live] at ran
      simp only [Option.bind_eq_some_iff] at ran
      obtain ⟨last, ranBody, found⟩ := ran
      obtain ⟨finished, done, rfl, finishedTidy⟩ := onBlock capacity _ _ _ _ final last onBody
        (related.set covered next) (tidy.put (fun _ => clean) next) ranBody
      obtain ⟨yieldedOrigin, inFinal, -, yieldedClean⟩ := finishedTidy.seen found
      exact ⟨finished, yieldedOrigin, done, inFinal, yieldedClean⟩

theorem apply_cover {fuel : Nat} (onRegion : RegionCovered fuel) : ApplyCovered (fuel + 1) := by
  intro capacity function argument summary callee level body captured entry origin answer checked
    onFunction onArgument tidy clean ran
  cases onFunction with
  | closure bound snapshot =>
      simp only [Analysis.apply] at checked
      exact onRegion capacity _ captured (level + 1) body argument summary entry origin answer
        checked snapshot onArgument (by simp [bound]) tidy clean ran
  | _ => simp [Analysis.apply] at checked

/-- Where the checker accepts and the evaluator answers, the answer is a
finished tagged run. -/
theorem covered : (fuel : Nat) →
    OpCovered fuel ∧ BlockCovered fuel ∧ RegionCovered fuel ∧ ApplyCovered fuel ∧
      FoldCovered fuel
  | 0 => by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro capacity environment store next op summary entry checked
        simp [operation] at checked
      · intro capacity environment store next ops final middle checked related tidy ran
        cases ops with
        | nil => exact block_none ran tidy
        | cons op rest => simp [operations] at checked
      · intro capacity environment store next body argument summary entry origin answer checked
        simp [region] at checked
      · intro capacity function argument summary callee level body captured entry origin answer
          checked onFunction
        cases onFunction <;> simp [Analysis.apply] at checked
      · intro capacity length function initial summary level region captured element result
          stepValue list start answer origin checked onFunction carried short onStart tidy clean
          ran
        cases length with
        | zero => exact fold_none short clean ran
        | succ length => simp [fold] at checked
  | fuel + 1 =>
      have ⟨onOp, onBlock, onRegion, onApply, onFold⟩ := covered fuel
      ⟨op_cover onRegion onApply onFold, block_cover onOp onBlock, region_cover onBlock,
        apply_cover onRegion, fold_cover onApply onFold⟩

/-! ### Prefixes -/

/-- The checker's success on a block is its success on a prefix, then on the
rest from the environment the prefix leaves. -/
theorem operations_split {capacity : Nat} {rest : List Op} {final : Environment} :
    (before : List Op) → (fuel : Nat) → (environment : Environment) → (next : Nat) →
    operations fuel capacity environment next (before ++ rest) = some final →
    ∃ depth between, operations fuel capacity environment next before = some between ∧
      operations depth capacity between (next + Op.levelsOf before) rest = some final
  | [], fuel, environment, next, checked =>
      ⟨fuel, environment, by cases fuel <;> simp [operations],
        by simpa only [List.nil_append, Op.levelsOf, Nat.add_zero] using checked⟩
  | op :: others, 0, _, _, checked => by simp [operations] at checked
  | op :: others, fuel + 1, environment, next, checked => by
      simp only [List.cons_append, operations, Option.bind_eq_bind, Option.bind_eq_some_iff]
        at checked
      obtain ⟨answer, onFirst, onRest⟩ := checked
      obtain ⟨depth, between, onOthers, later⟩ := operations_split others fuel _ _ onRest
      exact ⟨depth, between,
        by simp only [operations, Option.bind_eq_bind, onFirst, Option.bind_some, onOthers],
        by simpa only [Op.levelsOf, Nat.add_assoc] using later⟩

/-- A prefix of an accepted block that the evaluator finishes is a finished
tagged run with the evaluator's store, whatever follows it. -/
@[trust_claim] theorem prefix_covered {fuel capacity next : Nat} {environment final : Environment}
    {store : TaggedStore} {before rest : List Op} {middle : Store}
    (checked : operations fuel capacity environment next (before ++ rest) = some final)
    (related : EnvRelated environment store) (tidy : Tidy store)
    (ran : evalOps store.erase next before = some middle) :
    ∃ tagged, CompleteBlock store next before tagged ∧ tagged.erase = middle ∧ Tidy tagged := by
  obtain ⟨-, between, onBefore, -⟩ := operations_split before fuel environment next checked
  exact (covered fuel).2.1 capacity environment store next before between middle onBefore related
    tidy ran

end RePPL.Choir.BoundedList.Reach
