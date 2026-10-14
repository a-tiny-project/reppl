import RePPL.Choir.BoundedList.Rows

/-! The blocks a module's measure run starts.

The measure layer starts five kinds of block `Enter` does not: the arm of a
code case, a lane of a `vmap`, a loop's attempt, a step of a forward fold, and
the rest of a block after a uniform draw. Each starts from a store whose later levels are unbound, so a
draw inside it can mark a level. A module's entry block starts the same way,
and a module that returns a function owes its caller that function's body. No
lemma here asks that the block it opens finishes.
-/

set_option autoImplicit false

namespace RePPL.Choir.BoundedList.Reach

open RePPL.Ch RePPL.Choir.BoundedList.Analysis

/-! ### Regions -/

/-- The checker accepted this block from an environment describing a tidy
store whose later levels are unbound: what a measure run starts from. -/
def Opened (capacity : Nat) (store : TaggedStore) (next : Nat) (body : List Op) : Prop :=
  Entered capacity store next body ∧ Fresh store next

/-- The arm a code case runs is the arm the stored tag selects. -/
@[trust_claim] theorem code_reached {fuel capacity next scrutinee : Nat}
    {environment : Environment} {store : TaggedStore} {result domain other : Ty}
    {attributes : List (String × Attr)} {onLeft onRight : Region} {summary : Summary}
    {value : Value (.sum domain other)}
    (checked : operation fuel capacity environment next
      (.mk .codeCase [scrutinee] result attributes [onLeft, onRight]) = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store) (fresh : Fresh store next)
    (boundLeft : onLeft.argument = some domain) (boundRight : onRight.argument = some other)
    (read : store.erase.read scrutinee (.sum domain other) = some value) :
    ∃ origin, store scrutinee = some (⟨.sum domain other, value⟩, origin) ∧ Clean origin ∧
      match value with
      | .inl payload => Opened capacity
          (store.set (next + 1) (⟨domain, payload⟩, origin.payload)) (next + 2) onLeft.body
      | .inr payload => Opened capacity
          (store.set (next + 1 + onLeft.levels) (⟨other, payload⟩, origin.payload))
          (next + 1 + onLeft.levels + 1) onRight.body := by
  cases fuel with
  | zero => simp [operation] at checked
  | succ fuel =>
      obtain ⟨first, second, left, right, inEnvironment, -, armedLeft, armedRight, -⟩ :=
        case_checked (.inr rfl) checked
      obtain ⟨origin, inStore, -, clean⟩ := tidy.read read
      refine ⟨origin, inStore, clean, ?_⟩
      cases related _ _ _ inEnvironment inStore with
      | inl active =>
          exact And.intro
            (region_entered (armedLeft (present active)) related active (by simp [boundLeft])
              tidy clean.payload)
            ((fresh.mono (by omega)).set (by omega))
      | inr active =>
          exact And.intro
            (region_entered (armedRight (present active)) related active (by simp [boundRight])
              tidy clean.payload)
            ((fresh.mono (by omega)).set (by omega))

/-- Each lane of a `vmap` is entered at its own element. No other lane is
asked to succeed. -/
@[trust_claim] theorem map_reached {fuel capacity next values : Nat} {environment : Environment}
    {store : TaggedStore} {shape : Shape} {element argument : Ty}
    {attributes : List (String × Attr)} {body : Region} {summary : Summary}
    {source : Value (.tensor shape argument)}
    (checked : operation fuel capacity environment next
      (.mk .vmap [values] (.tensor shape element) attributes [body]) = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store) (fresh : Fresh store next)
    (bound : body.argument = some argument)
    (read : store.erase.read values (.tensor shape argument) = some source)
    (index : Shape.Index shape) :
    ∃ origin, store values = some (⟨.tensor shape argument, source⟩, origin) ∧
      Clean origin ∧
      Opened capacity (store.set (next + 1) (⟨argument, source index⟩, origin.lane shape index))
        (next + 2) body.body := by
  cases fuel with
  | zero => simp [operation] at checked
  | succ fuel =>
      obtain ⟨origin, item, lanes, inStore, clean, each⟩ :=
        map_checked checked related tidy read
      exact ⟨origin, inStore, clean, And.intro
        (region_entered (each index).1 related (each index).2 (by simp [bound]) tidy
          (clean.lane shape index))
        ((fresh.mono (by omega)).set (by omega))⟩

/-- A loop's attempt runs from the loop's own store, whatever it yields. -/
@[trust_claim] theorem loop_reached {fuel capacity next yielded : Nat}
    {environment : Environment} {store : TaggedStore} {result : Ty}
    {attributes : List (String × Attr)} {body : List Op} {summary : Summary}
    (checked : operation fuel capacity environment next
      (.mk .loop [] result attributes [.mk none body yielded]) = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store) (fresh : Fresh store next) :
    Opened capacity store (next + 1) body := by
  cases fuel with
  | zero => simp [operation] at checked
  | succ fuel =>
      simp only [operation, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff]
        at checked
      obtain ⟨final, onBody, -⟩ := checked
      exact And.intro ⟨fuel, environment, final, onBody, related, tidy⟩
        (fresh.mono (Nat.le_succ next))

/-- The checker ran the region at each step a finished prefix reaches, from
an argument whose state describes the one that prefix ends in. -/
theorem iterate_walk {capacity next : Nat} {environment : Environment} {store : TaggedStore}
    {body : Region} {element state : Ty} (related : EnvRelated environment store)
    (bound : body.argument = some (.product element state))
    (carried : elementCarried element = true) :
    (front : List (Value element)) → ∀ {fuel length : Nat} {current summary : Summary}
      {start now : Value state × Origin},
    iterate fuel capacity environment next body element length current = some summary →
    front.length < length → Covers current (⟨state, start.1⟩, start.2) →
    Iterated store next body element state front start now →
    ∃ depth headSummary later answer,
      region depth capacity environment next body (.pair headSummary later) = some answer ∧
      profile 0 element = some headSummary ∧ Covers later (⟨state, now.1⟩, now.2)
  | _, _, 0, _, _, _, _, _, short, _, _ => by omega
  | _, 0, _ + 1, _, _, _, _, checked, _, _, _ => by simp [iterate] at checked
  | front, fuel + 1, length + 1, current, summary, start, now, checked, short, covered,
      visited => by
      simp only [iterate, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
      obtain ⟨headSummary, profiled, stepSummary, ranBody, joined, unified, rest⟩ := checked
      cases front with
      | nil =>
          cases visited
          exact ⟨fuel, headSummary, current, stepSummary, ranBody, profiled, covered⟩
      | cons head tail =>
          cases visited with
          | visit done yielded others =>
              have argument : Covers (.pair headSummary current)
                  (⟨.product element state, (head, start.1)⟩, .pair .data start.2) :=
                .pair (profile_covers 0 element headSummary profiled head .data
                  (carried_within 0 element carried head)) covered
              have reached := ((sound fuel).2.2.1 capacity environment store next body _
                stepSummary _ ranBody related argument (by simp [bound])).1 _ _ done yielded
              exact iterate_walk related bound carried tail rest (by simpa using short)
                (join_right reached unified) others

/-- Each step of a `list_iterate` is entered at its element beside the state
the steps before it end in, from a clean origin. No later step is asked to
succeed. -/
@[trust_claim] theorem iterate_reached {fuel capacity next initial values : Nat}
    {environment : Environment} {store : TaggedStore} {element state : Ty}
    {attributes : List (String × Attr)} {body : Region} {summary : Summary}
    {front back : List (Value element)} {head : Value element} {start : Value state}
    {now : Value state × Origin}
    (checked : operation fuel capacity environment next
      (.mk .listIterate [initial, values] state attributes [body]) = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store) (fresh : Fresh store next)
    (bound : body.argument = some (.product element state))
    (read : store.erase.read values (.list element) = some (front ++ head :: back))
    (seed : store.erase.read initial state = some start)
    (visited : Iterated store (next + 1) body element state front
      (start, store.origin initial) now) (clean : Clean now.2) :
    Opened capacity (store.set (next + 1)
      (⟨.product element state, (head, now.1)⟩, .pair .data now.2)) (next + 2) body.body := by
  cases fuel with
  | zero => simp [operation] at checked
  | succ fuel =>
      obtain ⟨length, current, answer, inValues, inInitial, iterated, -⟩ :=
        iterate_checked bound checked
      obtain ⟨valuesOrigin, inStore, -, -⟩ := tidy.read read
      obtain ⟨origin, seedStore, -, -⟩ := tidy.read seed
      have named : store.origin initial = origin := by simp [TaggedStore.origin, seedStore]
      rw [named] at visited
      cases related _ _ _ inValues inStore with
      | list carried bounded =>
          obtain ⟨depth, headSummary, later, stepSummary, ranBody, profiled, covered⟩ :=
            iterate_walk related bound carried front iterated
              (by simp only [List.length_append, List.length_cons] at bounded; omega)
              (related _ _ _ inInitial seedStore) visited
          exact And.intro
            (region_entered ranBody related (.pair (profile_covers 0 element headSummary profiled
              head .data (carried_within 0 element carried head)) covered) (by simp [bound]) tidy
              (.pair .data clean))
            ((fresh.mono (by omega)).set (by omega))

/-- The rest of a block after a uniform draw runs from the store that marks
the draw's level, which the evaluator reads exactly as it read the store
before, and the marker is live below the next level. -/
@[trust_claim] theorem draw_reached {capacity next : Nat} {store : TaggedStore}
    {attributes : List (String × Attr)} {rest : List Op}
    (opened : Opened capacity store next (.mk .uniform [] .unitInterval attributes [] :: rest)) :
    Opened capacity (store.set next (⟨.unit, ()⟩, .draw)) (next + 1) rest ∧
      (store.set next (⟨.unit, ()⟩, .draw)).erase = store.erase ∧
      (store.set next (⟨.unit, ()⟩, .draw)) next = some (⟨.unit, ()⟩, .draw) ∧
      next < next + 1 := by
  obtain ⟨⟨fuel, environment, final, checked, related, tidy⟩, fresh⟩ := opened
  cases fuel with
  | zero => simp [operations] at checked
  | succ fuel =>
      simp only [operations, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
      obtain ⟨answer, onFirst, onRest⟩ := checked
      cases uniform_checked onFirst
      have levels : next + (Op.mk .uniform [] .unitInterval attributes []).levels = next + 1 := by
        simp [Op.levels, Region.levelsOf]
      rw [levels] at onRest
      exact ⟨And.intro
          ⟨fuel, _, final, onRest, related.set (.plain rfl) next,
            tidy.put (fun live => absurd rfl live) next⟩
          ((fresh.mono (Nat.le_succ next)).set (Nat.lt_succ_self next)),
        erase_mark _ (fresh next (Nat.le_refl next)), by simp [TaggedStore.set],
        Nat.lt_succ_self next⟩

/-! ### A module -/

/-- A closed module's entry block is opened from the empty store. -/
@[trust_claim] theorem closed_opened {fuel capacity : Nat} {declared : Option Nat}
    {source : Module} {result : Summary}
    (checked : Analysis.module fuel capacity declared source = some result)
    (bound : source.entry.argument = none) :
    Opened capacity (fun _ => none) 1 source.entry.body :=
  And.intro (closed_entered checked bound) fun _ _ => rfl

/-- An open module's entry block is opened from the store that binds its
argument, when the argument's lists are within the declared bound. -/
@[trust_claim] theorem opened_opened {fuel capacity : Nat} {declared : Option Nat}
    {source : Module} {result : Summary} {argument : Entry}
    (checked : Analysis.module fuel capacity declared source = some result)
    (bound : source.entry.argument = some argument.ty)
    (within : ∀ limit, declared = some limit → Within limit argument.ty argument.value) :
    Opened capacity (TaggedStore.set (fun _ => none) 1 (argument, .data)) 2 source.entry.body :=
  And.intro (opened_entered checked bound within)
    (Fresh.set (fun _ _ => rfl) (Nat.lt_succ_self 1))

/-- Every value a closed module's measure carries is yielded by a finished
tagged run of its entry block. -/
@[trust_claim] theorem module_rows {fuel capacity : Nat} {declared : Option Nat}
    {source : Module} {summary : Summary} {result : Ty} {table : Finite.Table (Value result)}
    {answer : Value result}
    (checked : Analysis.module fuel capacity declared source = some summary)
    (bound : source.entry.argument = none) (ran : runModule result source = some table)
    (row : Supported table answer) :
    ∃ finished origin, CompleteBlock (fun _ => none) 1 source.entry.body finished ∧
      finished source.entry.result = some (⟨result, answer⟩, origin) ∧ Clean origin := by
  obtain ⟨⟨depth, environment, final, onBody, related, tidy⟩, fresh⟩ :=
    closed_opened checked bound
  simp only [runModule, bound] at ran
  exact block_yields (rows depth depth (Nat.le_refl depth)).1 onBody related tidy fresh ran row

/-- Every value an open module's measure carries at an argument within the
declared bound is yielded by a finished tagged run of its entry block. -/
@[trust_claim] theorem module_rows_at {fuel capacity : Nat} {declared : Option Nat}
    {source : Module} {summary : Summary} {result : Ty} {argument : Entry}
    {table : Finite.Table (Value result)} {answer : Value result}
    (checked : Analysis.module fuel capacity declared source = some summary)
    (bound : source.entry.argument = some argument.ty)
    (within : ∀ limit, declared = some limit → Within limit argument.ty argument.value)
    (ran : runModuleAt result source argument = some table) (row : Supported table answer) :
    ∃ finished origin,
      CompleteBlock (TaggedStore.set (fun _ => none) 1 (argument, .data)) 2 source.entry.body
        finished ∧
      finished source.entry.result = some (⟨result, answer⟩, origin) ∧ Clean origin := by
  obtain ⟨⟨depth, environment, final, onBody, related, tidy⟩, fresh⟩ :=
    opened_opened checked bound within
  simp only [runModuleAt, bound] at ran
  have erased : (TaggedStore.set (fun _ => none) 1 (argument, .data)).erase =
      Store.empty.set 1 argument := erase_set (fun _ => none) 1 argument Clean.data.live
  rw [runRegion, ← erased] at ran
  exact block_yields (rows depth depth (Nat.le_refl depth)).1 onBody related tidy fresh ran row

/-- What the caller of a function a closed module returns is owed at one store
its entry block ends in: the function there is the closure a `lam` of that run
made, with the region and the store it captured, and that region's body is
entered at the argument. The body is asked nothing. -/
def Returned (capacity : Nat) (source : Module) {domain codomain : Ty}
    (function : Value (.arrow domain codomain)) (value : Value domain) (finished : TaggedStore) :
    Prop :=
  ∃ (level : Nat) (region : Region) (captured : TaggedStore),
    finished source.entry.result =
      some (⟨.arrow domain codomain, function⟩, .closure level region captured) ∧
    function = lamValue captured.erase level region domain codomain ∧
    Entered capacity (captured.set (level + 1) (⟨domain, value⟩, .data)) (level + 2) region.body

set_option maxHeartbeats 400000 in
/-- A finished tidy run of a closed module's entry block that yields a function
owes its caller that function's body, at any argument within the declared
bound. -/
theorem returned {fuel capacity : Nat} {declared : Option Nat} {source : Module}
    {result : Summary} {domain codomain : Ty} {finished : TaggedStore}
    {function : Value (.arrow domain codomain)} {value : Value domain}
    (checked : Analysis.module fuel capacity declared source = some result)
    (bound : source.entry.argument = none) (arrow : source.result = .arrow domain codomain)
    (done : CompleteBlock (fun _ => none) 1 source.entry.body finished) (tidied : Tidy finished)
    (yielded : finished.erase source.entry.result = some ⟨.arrow domain codomain, function⟩)
    (within : ∀ limit, declared = some limit → Within limit domain value) :
    Returned capacity source function value finished := by
  cases declared with
  | none => simp [Analysis.module, bound, arrow] at checked
  | some limit =>
      by_cases over : limit > capacity
      · simp [Analysis.module, bound, arrow, over] at checked
      · cases profiled : profile limit domain with
        | none => simp [Analysis.module, bound, arrow, over, profiled] at checked
        | some described =>
            simp only [Analysis.module, bound, arrow, over, profiled, ↓reduceIte,
              Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff]
              at checked
            obtain ⟨final, onBody, answer, inFinal, applied⟩ := checked
            obtain ⟨origin, inStore, -, clean⟩ := tidied.seen yielded
            have onFunction := (operations_preserve onBody EnvRelated.empty).1 finished done _ _
              _ inFinal inStore
            have again := onFunction
            cases onFunction with
            | plain flat => simp [elementCarried] at flat
            | closure regionBound snapshot =>
                cases clean with
                | closure capturedTidy =>
                    exact ⟨_, _, _, inStore, rfl, apply_entered applied again
                      (profile_covers limit domain described profiled value .data
                        (within limit rfl))
                      capturedTidy .data⟩

/-- A closed module that returns a function, run deterministically: the store
its entry block ends in is the erasure of a finished tagged run that owes the
caller the returned function's body. -/
@[trust_claim] theorem applied_entered {fuel capacity : Nat} {declared : Option Nat}
    {source : Module} {result : Summary} {domain codomain : Ty} {last : Store}
    {function : Value (.arrow domain codomain)} {value : Value domain}
    (checked : Analysis.module fuel capacity declared source = some result)
    (bound : source.entry.argument = none) (arrow : source.result = .arrow domain codomain)
    (ran : evalOps Store.empty 1 source.entry.body = some last)
    (yielded : last source.entry.result = some ⟨.arrow domain codomain, function⟩)
    (within : ∀ limit, declared = some limit → Within limit domain value) :
    ∃ finished, CompleteBlock (fun _ => none) 1 source.entry.body finished ∧
      finished.erase = last ∧ Returned capacity source function value finished := by
  obtain ⟨depth, environment, final, onBody, related, tidy⟩ := closed_entered checked bound
  obtain ⟨finished, done, rfl, tidied⟩ := (covered depth).2.1 capacity environment _ 1 _ final
    last onBody related tidy ran
  exact ⟨finished, done, rfl, returned checked bound arrow done tidied yielded within⟩

/-- The same at every store the entry block's measure carries. -/
@[trust_claim] theorem applied_rows {fuel capacity : Nat} {declared : Option Nat}
    {source : Module} {result : Summary} {domain codomain : Ty} {measure : Finite.Table Store}
    {last : Store} {function : Value (.arrow domain codomain)} {value : Value domain}
    (checked : Analysis.module fuel capacity declared source = some result)
    (bound : source.entry.argument = none) (arrow : source.result = .arrow domain codomain)
    (ran : runOps Store.empty 1 source.entry.body = some measure) (row : Supported measure last)
    (yielded : last source.entry.result = some ⟨.arrow domain codomain, function⟩)
    (within : ∀ limit, declared = some limit → Within limit domain value) :
    ∃ finished, CompleteBlock (fun _ => none) 1 source.entry.body finished ∧
      finished.erase = last ∧ Returned capacity source function value finished := by
  obtain ⟨⟨depth, environment, final, onBody, related, tidy⟩, fresh⟩ :=
    closed_opened checked bound
  obtain ⟨finished, done, rfl, tidied⟩ := (rows depth depth (Nat.le_refl depth)).1 capacity
    environment _ 1 _ final measure last onBody related tidy fresh ran row
  exact ⟨finished, done, rfl, returned checked bound arrow done tidied yielded within⟩

end RePPL.Choir.BoundedList.Reach
