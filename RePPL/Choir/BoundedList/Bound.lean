import RePPL.Choir.BoundedList.Transfer

/-! A module the list checker accepts builds no list past the capacity.

The checker's five functions call one another on smaller fuel, so one
induction on the fuel carries a statement for each. The statements speak of the
occurrence rules alone. That those rules include every step of the evaluator is
a separate claim.
-/

set_option autoImplicit false

namespace RePPL.Choir.BoundedList.Reach

open RePPL.Ch RePPL.Choir.BoundedList.Analysis

/-! ### The induction on the fuel -/

set_option maxHeartbeats 400000 in
theorem op_step {fuel : Nat} (onBlock : BlockSound fuel) (onRegion : RegionSound fuel)
    (onApply : ApplySound fuel) (onFold : FoldSound fuel) (onIterate : IterateSound fuel) :
    OpSound (fuel + 1) := by
  intro capacity environment store next op summary checked related
  have original := checked
  unfold operation at checked
  split at checked
  · exact app_kept onApply related original
  · exact case_kept onRegion related (.inl rfl) original
  · exact case_kept onRegion related (.inr rfl) original
  · exact tabulate_kept onRegion related original
  · exact vmap_kept onRegion related original
  · exact fold_kept onFold related original
  · exact iterate_kept onIterate related original
  · exact loop_kept onBlock related original
  · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some] at checked
    obtain ⟨same, fit⟩ := kept_fits checked
    subst same
    refine ⟨fun _ step => plain_covers rfl step, fun _ occurs => ?_⟩
    cases occurs with
    | result finished => exact covers_within (plain_covers rfl finished) fit
  · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some] at checked
    obtain ⟨same, fit⟩ := kept_fits checked
    subst same
    refine ⟨fun _ step => plain_covers rfl step, fun _ occurs => ?_⟩
    cases occurs with
    | result finished => exact covers_within (plain_covers rfl finished) fit
  · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at checked
    obtain ⟨answer, flat, kept⟩ := checked
    obtain ⟨same, fit⟩ := kept_fits kept
    subst same
    exact flat_kept related fit flat

theorem block_empty {fuel capacity next : Nat} {environment final : Environment}
    {store : TaggedStore} (checked : operations fuel capacity environment next [] = some final)
    (related : EnvRelated environment store) :
    (∀ finished, CompleteBlock store next [] finished → EnvRelated final finished) ∧
      ∀ tagged, OccursBlock store next [] tagged → Bounded capacity tagged := by
  cases fuel <;>
    (simp only [operations, Option.some.injEq] at checked
     subst checked
     exact ⟨fun finished done => by cases done; exact related, fun tagged occurs => by
       cases occurs⟩)

/-- The checker binds `plain` at a uniform draw. -/
theorem uniform_checked {fuel capacity next : Nat} {environment : Environment}
    {attributes : List (String × Attr)} {summary : Summary}
    (checked : operation fuel capacity environment next
      (.mk .uniform [] .unitInterval attributes []) = some summary) : summary = .plain := by
  cases fuel with
  | zero => simp [operation] at checked
  | succ fuel =>
      simp [operation, fits] at checked
      subst checked
      rfl

theorem block_step {fuel : Nat} (onOp : OpSound fuel) (onBlock : BlockSound fuel) :
    BlockSound (fuel + 1) := by
  intro capacity environment store next ops final checked related
  cases ops with
  | nil => exact block_empty checked related
  | cons op rest =>
      simp only [operations, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
      obtain ⟨answer, onFirst, onRest⟩ := checked
      have first := onOp capacity environment store next op answer onFirst related
      have drawn : ∀ {attributes : List (String × Attr)},
          op = .mk .uniform [] .unitInterval attributes [] →
          EnvRelated (environment.set next answer) (store.set next (⟨.unit, ()⟩, .draw)) ∧
            next + op.levels = next + 1 := by
        intro attributes same
        subst same
        cases uniform_checked onFirst
        exact ⟨related.set (.plain rfl) next, by simp [Op.levels, Region.levelsOf]⟩
      refine ⟨fun finished done => ?_, fun tagged occurs => ?_⟩
      · cases done with
        | cons step others =>
            exact (onBlock _ _ _ _ _ _ onRest (related.set (first.1 _ step) next)).1 _ others
        | draw others =>
            obtain ⟨marked, levels⟩ := drawn rfl
            rw [levels] at onRest
            exact (onBlock _ _ _ _ _ _ onRest marked).1 _ others
      · cases occurs with
        | here inner => exact first.2 _ inner
        | later step inner =>
            exact (onBlock _ _ _ _ _ _ onRest (related.set (first.1 _ step) next)).2 _ inner
        | draw inner =>
            obtain ⟨marked, levels⟩ := drawn rfl
            rw [levels] at onRest
            exact (onBlock _ _ _ _ _ _ onRest marked).2 _ inner

theorem region_step {fuel : Nat} (onBlock : BlockSound fuel) : RegionSound (fuel + 1) := by
  intro capacity environment store next body argument summary value checked related covered bound
  cases fit : fits capacity argument with
  | false => simp [region, fit] at checked
  | true =>
      simp only [region, fit, bound, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
      obtain ⟨final, onBody, yielded⟩ := checked
      have inner := onBlock capacity _ _ _ _ final onBody (related.set covered next)
      exact ⟨fun finished tagged done found => inner.1 finished done _ _ _ yielded found,
        inner.2⟩

theorem apply_step {fuel : Nat} (onRegion : RegionSound fuel) : ApplySound (fuel + 1) := by
  intro capacity function argument summary entry level body captured value checked onFunction
    onArgument
  cases onFunction with
  | closure bound snapshot =>
      simp only [Analysis.apply] at checked
      exact onRegion capacity _ captured (level + 1) body argument summary value checked snapshot
        onArgument (by simp [bound])
  | _ => simp [Analysis.apply] at checked

/-- One visit, by the checker's two calls for it. -/
theorem visit_step {fuel capacity level : Nat} {function initial headSummary inner : Summary}
    {answer : Summary} {region : Region} {captured : TaggedStore} {element range : Ty}
    {stepValue : Value (.arrow element range)} (onApply : ApplySound fuel)
    (onFunction : Covers function
      (⟨.arrow element range, stepValue⟩, .closure level region captured))
    (carried : elementCarried element = true) (profiled : profile 0 element = some headSummary)
    (headApplied : Analysis.apply fuel capacity function headSummary = some inner)
    (tailApplied : Analysis.apply fuel capacity inner initial = some answer)
    (head : Value element) {accumulator : Tagged} (onAccumulator : Covers initial accumulator) :
    Visit capacity level region captured element head accumulator ∧
      ∀ first curried innerLevel innerRegion (innerCaptured : TaggedStore) second result,
        CompleteBlock (captured.set (level + 1) (⟨element, head⟩, .data)) (level + 2)
          region.body first →
        first region.result = some (curried, .closure innerLevel innerRegion innerCaptured) →
        CompleteBlock (innerCaptured.set (innerLevel + 1) accumulator) (innerLevel + 2)
          innerRegion.body second →
        second innerRegion.result = some result → Covers answer result := by
  have outer := onApply capacity function headSummary inner _ level region captured
    (⟨element, head⟩, .data) headApplied onFunction
    (profile_covers 0 element headSummary profiled head .data
      (carried_within 0 element carried head))
  have tail := fun first curried innerLevel innerRegion innerCaptured
      (done : CompleteBlock (captured.set (level + 1) (⟨element, head⟩, .data)) (level + 2)
        region.body first)
      (found : first region.result =
        some (curried, .closure innerLevel innerRegion innerCaptured)) =>
    onApply capacity inner initial answer curried innerLevel innerRegion innerCaptured
      accumulator tailApplied (outer.1 first _ done found) onAccumulator
  exact ⟨⟨outer.2, fun first curried innerLevel innerRegion innerCaptured tagged done found =>
      (tail first curried innerLevel innerRegion innerCaptured done found).2 tagged⟩,
    fun first curried innerLevel innerRegion innerCaptured second result done found =>
      (tail first curried innerLevel innerRegion innerCaptured done found).1 second result⟩

theorem fold_empty {fuel capacity level : Nat} {function initial summary : Summary}
    {region : Region} {captured : TaggedStore} {element : Ty} {list : List (Value element)}
    {start : Tagged} (checked : fold fuel capacity 0 function initial = some summary)
    (short : list.length ≤ 0) (onStart : Covers initial start) :
    Folds capacity level region captured element list start summary := by
  have same : summary = initial := by
    cases fuel <;> (simp [fold] at checked; subst checked; rfl)
  subst same
  cases list with
  | nil =>
      refine ⟨fun answer folded => ?_, fun front head back accumulator split => ?_⟩
      · cases folded
        exact onStart
      · simp at split
  | cons head tail =>
      simp only [List.length_cons] at short
      omega

set_option maxHeartbeats 400000 in
theorem fold_step {fuel : Nat} (onApply : ApplySound fuel) (onFold : FoldSound fuel) :
    FoldSound (fuel + 1) := by
  intro capacity length function initial summary level region captured element range stepValue
    list start checked onFunction carried short onStart
  cases length with
  | zero => exact fold_empty checked short onStart
  | succ length =>
      have again := onFunction
      cases onFunction with
      | plain flat => simp [elementCarried] at flat
      | closure bound snapshot =>
          simp only [fold, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
          obtain ⟨headSummary, profiled, inner, headApplied, answerSummary, tailApplied, joined,
            unified, rest⟩ := checked
          have visit := fun (head : Value element) (accumulator : Tagged)
              (onAccumulator : Covers initial accumulator) =>
            visit_step onApply again carried profiled headApplied tailApplied head onAccumulator
          have advance : ∀ last middle,
              Folded (.closure level region captured) element [last] start middle →
              Covers joined middle := by
            intro last middle single
            cases single with
            | visit suffix headCall partialCall tailCall yielded =>
                cases suffix
                exact join_right ((visit last start onStart).2 _ _ _ _ _ _ _ headCall partialCall
                  tailCall yielded) unified
          refine ⟨fun answer folded => ?_, fun front head back accumulator split suffix => ?_⟩
          · rcases snoc_cases list with empty | ⟨front, last, snoc⟩
            · subst empty
              exact (onFold capacity length _ joined summary level region captured _ _ _ [] start
                rest again carried (Nat.zero_le _) (join_left onStart unified)).1 answer folded
            · subst snoc
              obtain ⟨middle, single, others⟩ := folded_append front [last] folded
              have smaller : front.length ≤ length := by
                simp only [List.length_append, List.length_cons, List.length_nil] at short
                omega
              exact (onFold capacity length _ joined summary level region captured _ _ _ front
                middle rest again carried smaller (advance last middle single)).1 answer others
          · subst split
            rcases snoc_cases back with empty | ⟨before, last, snoc⟩
            · subst empty
              cases suffix
              exact (visit head start onStart).1
            · subst snoc
              obtain ⟨middle, single, others⟩ := folded_append before [last] suffix
              have smaller : (front ++ head :: before).length ≤ length := by
                simp only [List.length_append, List.length_cons, List.length_nil] at short ⊢
                omega
              exact (onFold capacity length _ joined summary level region captured _ _ _
                (front ++ head :: before) middle rest again carried smaller
                (advance last middle single)).2 front head before accumulator rfl others

theorem iterate_empty {fuel capacity next : Nat} {environment : Environment}
    {store : TaggedStore} {body : Region} {element state : Ty} {current summary : Summary}
    {list : List (Value element)} {start : Value state × Origin}
    (checked : iterate fuel capacity environment next body element 0 current = some summary)
    (short : list.length ≤ 0) (onStart : Covers current (⟨state, start.1⟩, start.2)) :
    Iterates capacity store next body element state list start summary := by
  have same : summary = current := by
    cases fuel <;> (simp [iterate] at checked; subst checked; rfl)
  subst same
  cases list with
  | nil =>
      exact ⟨fun answer run => by cases run; exact onStart,
        fun front head back current tagged split => by simp at split⟩
  | cons head tail =>
      simp only [List.length_cons] at short
      omega

set_option maxHeartbeats 400000 in
/-- One element: the body runs at the element beside a covered state, and the
rest of the list from the joined state. The fold is forward, so the rest is the
checker's own recursive call. -/
theorem iterate_step {fuel : Nat} (onRegion : RegionSound fuel) (onIterate : IterateSound fuel) :
    IterateSound (fuel + 1) := by
  intro capacity environment store next body element state length current summary list start
    checked related bound carried short onStart
  cases length with
  | zero => exact iterate_empty checked short onStart
  | succ length =>
      simp only [iterate, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
      obtain ⟨headSummary, profiled, answer, ranBody, joined, unified, rest⟩ := checked
      have step := fun (head : Value element) (now : Value state × Origin)
          (onNow : Covers current (⟨state, now.1⟩, now.2)) =>
        onRegion capacity environment store next body (.pair headSummary current) answer
          (⟨.product element state, (head, now.1)⟩, .pair .data now.2) ranBody related
          (.pair (profile_covers 0 element headSummary profiled head .data
            (carried_within 0 element carried head)) onNow) (by simp [bound])
      have later := fun (tail : List (Value element)) (smaller : tail.length ≤ length)
          (now : Value state × Origin) (onNow : Covers joined (⟨state, now.1⟩, now.2)) =>
        onIterate capacity environment store next body element state length joined summary
          tail now rest related bound carried smaller onNow
      cases list with
      | nil =>
          have empty := later [] (Nat.zero_le _) start (join_left onStart unified)
          exact ⟨fun final run => by cases run; exact empty.1 _ .empty,
            fun front head back current tagged split => by simp at split⟩
      | cons head tail =>
          have smaller : tail.length ≤ length := by
            simp only [List.length_cons] at short
            omega
          have first := step head start onStart
          refine ⟨fun final run => ?_, fun front item back now tagged split visited occurs => ?_⟩
          · cases run with
            | visit ran yielded others =>
                exact (later tail smaller ⟨_, _⟩ (join_right (first.1 _ _ ran yielded) unified)).1 _
                  others
          · cases front with
            | nil =>
                simp only [List.nil_append, List.cons.injEq] at split
                obtain ⟨rfl, rfl⟩ := split
                cases visited
                exact first.2 _ occurs
            | cons visitedHead others =>
                simp only [List.cons_append, List.cons.injEq] at split
                obtain ⟨rfl, rfl⟩ := split
                cases visited with
                | visit ran yielded rest =>
                    exact (later _ smaller ⟨_, _⟩ (join_right (first.1 _ _ ran yielded) unified)).2
                      others item back now tagged rfl rest occurs

/-- Each checker function's success means what its statement says. -/
theorem sound : (fuel : Nat) →
    OpSound fuel ∧ BlockSound fuel ∧ RegionSound fuel ∧ ApplySound fuel ∧ FoldSound fuel ∧
      IterateSound fuel
  | 0 => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro capacity environment store next op summary checked
        simp [operation] at checked
      · intro capacity environment store next ops final checked related
        cases ops with
        | nil => exact block_empty checked related
        | cons op rest => simp [operations] at checked
      · intro capacity environment store next body argument summary value checked
        simp [region] at checked
      · intro capacity function argument summary entry level body captured value checked
          onFunction
        cases onFunction <;> simp [Analysis.apply] at checked
      · intro capacity length function initial summary level region captured element range
          stepValue list start checked onFunction carried short onStart
        cases length with
        | zero => exact fold_empty checked short onStart
        | succ length => simp [fold] at checked
      · intro capacity environment store next body element state length current summary list
          start checked related bound carried short onStart
        cases length with
        | zero => exact iterate_empty checked short onStart
        | succ length => simp [iterate] at checked
  | fuel + 1 =>
      have ⟨onOp, onBlock, onRegion, onApply, onFold, onIterate⟩ := sound fuel
      ⟨op_step onBlock onRegion onApply onFold onIterate, block_step onOp onBlock,
        region_step onBlock, apply_step onRegion, fold_step onApply onFold,
        iterate_step onRegion onIterate⟩

/-- A block the checker accepts keeps the environment a description of the
store, and produces no list past the capacity, whether or not it finishes. -/
@[trust_claim] theorem operations_preserve {fuel capacity next : Nat}
    {environment final : Environment} {store : TaggedStore} {ops : List Op}
    (checked : operations fuel capacity environment next ops = some final)
    (related : EnvRelated environment store) :
    (∀ finished, CompleteBlock store next ops finished → EnvRelated final finished) ∧
      ∀ tagged, OccursBlock store next ops tagged →
        Within capacity tagged.1.ty tagged.1.value :=
  (sound fuel).2.1 capacity environment store next ops final checked related

/-! ### A module's entry -/

/-- The type of the argument a module takes: its entry block's argument, or
the domain of the function a closed module returns. -/
def argumentType (source : Module) : Option Ty :=
  match source.entry.argument, source.result with
  | some ty, _ => some ty
  | none, .arrow ty _ => some ty
  | none, _ => none

/-- What a module produces at one argument. An open entry binds the argument
at level one. A closed entry runs from the empty store, and when it returns a
function, that function is called at the argument. -/
inductive EntryOccurs (source : Module) (argument : Entry) : Tagged → Prop where
  | opened {ty : Ty} {tagged : Tagged} (bound : source.entry.argument = some ty)
      (inner : OccursBlock (TaggedStore.set (fun _ => none) 1 (argument, .data)) 2
        source.entry.body tagged) : EntryOccurs source argument tagged
  | closed {tagged : Tagged} (bound : source.entry.argument = none)
      (inner : OccursBlock (fun _ => none) 1 source.entry.body tagged) :
      EntryOccurs source argument tagged
  | applied {domain range : Ty} {final captured : TaggedStore} {level : Nat} {region : Region}
      {callee : Entry} {tagged : Tagged} (bound : source.entry.argument = none)
      (arrow : source.result = .arrow domain range)
      (body : CompleteBlock (fun _ => none) 1 source.entry.body final)
      (yielded : final source.entry.result = some (callee, .closure level region captured))
      (inner : OccursBlock (captured.set (level + 1) (argument, .data)) (level + 2) region.body
        tagged) : EntryOccurs source argument tagged

set_option maxHeartbeats 400000 in
/-- A module the checker accepts produces no list past the capacity. Where its
entry takes an argument, the argument has that type and its own lists are
within the declared bound. An entry that takes none asks nothing of it. -/
@[trust_claim] theorem module_reached_bound {fuel capacity : Nat} {declared : Option Nat}
    {source : Module} {result : Summary} {argument : Entry} {tagged : Tagged}
    (checked : Analysis.module fuel capacity declared source = some result)
    (initial : ∀ ty bound, argumentType source = some ty → declared = some bound →
      argument.ty = ty ∧ Within bound argument.ty argument.value)
    (occurs : EntryOccurs source argument tagged) :
    Within capacity tagged.1.ty tagged.1.value := by
  obtain ⟨-, onBlock, -, onApply, -⟩ := sound fuel
  cases occurs with
  | closed bound inner =>
      simp only [Analysis.module, bound, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
        Option.bind_eq_some_iff] at checked
      obtain ⟨final, onBody, -⟩ := checked
      exact (onBlock capacity _ _ 1 _ final onBody EnvRelated.empty).2 tagged inner
  | opened bound inner =>
      cases declared with
      | none => simp [Analysis.module, bound] at checked
      | some limit =>
          cases known : argumentType source with
          | none => simp [argumentType, bound] at known
          | some ty =>
          obtain ⟨typed, within⟩ := initial ty limit known rfl
          subst typed
          simp only [argumentType, bound, Option.some.injEq] at known
          subst known
          by_cases over : limit > capacity
          · simp [Analysis.module, bound, over] at checked
          · cases profiled : profile limit argument.ty with
            | none => simp [Analysis.module, bound, over, profiled] at checked
            | some summary =>
                simp only [Analysis.module, bound, over, profiled, ↓reduceIte,
                  Option.bind_eq_bind, Option.pure_def, Option.bind_some,
                  Option.bind_eq_some_iff] at checked
                obtain ⟨final, onBody, -⟩ := checked
                have covered : Covers summary (argument, .data) :=
                  profile_covers limit _ summary profiled argument.value .data within
                exact (onBlock capacity _ _ 2 _ final onBody
                  (EnvRelated.empty.set covered 1)).2 tagged inner
  | applied bound arrow body yielded inner =>
      cases declared with
      | none => simp [Analysis.module, bound, arrow] at checked
      | some limit =>
          cases known : argumentType source with
          | none => simp [argumentType, bound, arrow] at known
          | some ty =>
          obtain ⟨typed, within⟩ := initial ty limit known rfl
          subst typed
          simp only [argumentType, bound, arrow, Option.some.injEq] at known
          subst known
          by_cases over : limit > capacity
          · simp [Analysis.module, bound, arrow, over] at checked
          · cases profiled : profile limit argument.ty with
            | none => simp [Analysis.module, bound, arrow, over, profiled] at checked
            | some summary =>
                simp only [Analysis.module, bound, arrow, over, profiled, ↓reduceIte,
                  Option.bind_eq_bind, Option.pure_def, Option.bind_some,
                  Option.bind_eq_some_iff] at checked
                obtain ⟨final, onBody, answer, inFinal, applied⟩ := checked
                have onClosure := (onBlock capacity _ _ 1 _ final onBody EnvRelated.empty).1 _
                  body _ _ _ inFinal yielded
                exact (onApply capacity answer summary result _ _ _ _
                  (argument, .data) applied onClosure (profile_covers limit _ summary profiled
                    argument.value .data within)).2 tagged inner

end RePPL.Choir.BoundedList.Reach
