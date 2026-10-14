import RePPL.Choir.BoundedList.Cover

/-! Each region the deterministic evaluator enters is the one an occurrence
rule enters.

A call, a branch, a lane and a fold visit each start a body from a store. The
lemmas here take the checker's success on the operation and the evaluator's
own reads, and give that body's tagged store together with the checker's
success on the body from an environment describing it. Prefix coverage then
applies inside the body. No lemma asks that the body, the operation or the
enclosing block finishes.
-/

set_option autoImplicit false

namespace RePPL.Choir.BoundedList.Reach

open RePPL.Ch RePPL.Choir.BoundedList.Analysis

/-- The checker accepted this block from an environment that describes the
store, and the store is tidy. -/
def Entered (capacity : Nat) (store : TaggedStore) (next : Nat) (body : List Op) : Prop :=
  ∃ fuel environment final, operations fuel capacity environment next body = some final ∧
    EnvRelated environment store ∧ Tidy store

/-- Inside an entered block, a prefix the evaluator finishes is a finished
tagged run, and the operation it reaches is one the checker accepted from an
environment describing the store the prefix leaves. -/
@[trust_claim] theorem Entered.reach {capacity next : Nat} {store : TaggedStore}
    {before rest : List Op} {op : Op} {middle : Store}
    (entered : Entered capacity store next (before ++ op :: rest))
    (ran : evalOps store.erase next before = some middle) :
    ∃ tagged depth environment summary, CompleteBlock store next before tagged ∧
      tagged.erase = middle ∧ Tidy tagged ∧ EnvRelated environment tagged ∧
      operation depth capacity environment (next + Op.levelsOf before) op = some summary := by
  obtain ⟨fuel, environment, final, checked, related, tidy⟩ := entered
  obtain ⟨depth, between, onBefore, later⟩ := operations_split before fuel environment next checked
  obtain ⟨tagged, done, same, tidied⟩ := (covered fuel).2.1 _ _ _ _ _ _ _ onBefore related tidy ran
  cases depth with
  | zero => simp [operations] at later
  | succ depth =>
      simp only [operations, Option.bind_eq_bind, Option.bind_eq_some_iff] at later
      obtain ⟨summary, onOp, -⟩ := later
      exact ⟨tagged, depth, between, summary, done, same, tidied,
        (operations_preserve onBefore related).1 tagged done, onOp⟩

theorem region_entered {fuel capacity next : Nat} {environment : Environment}
    {store : TaggedStore} {body : Region} {argument summary : Summary} {entry : Entry}
    {origin : Origin} (checked : region fuel capacity environment next body argument = some summary)
    (related : EnvRelated environment store) (covered : Covers argument (entry, origin))
    (bound : body.argument.isSome = true) (tidy : Tidy store) (clean : Clean origin) :
    Entered capacity (store.set next (entry, origin)) (next + 1) body.body := by
  cases fuel with
  | zero => simp [region] at checked
  | succ fuel =>
      cases fit : fits capacity argument with
      | false => simp [region, fit] at checked
      | true =>
          simp only [region, fit, bound, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
          obtain ⟨final, onBody, -⟩ := checked
          exact ⟨fuel, _, final, onBody, related.set covered next, tidy.put (fun _ => clean) next⟩

theorem apply_entered {fuel capacity level : Nat} {function argument summary : Summary}
    {callee entry : Entry} {body : Region} {captured : TaggedStore} {origin : Origin}
    (checked : Analysis.apply fuel capacity function argument = some summary)
    (onFunction : Covers function (callee, .closure level body captured))
    (onArgument : Covers argument (entry, origin)) (tidy : Tidy captured) (clean : Clean origin) :
    Entered capacity (captured.set (level + 1) (entry, origin)) (level + 2) body.body := by
  cases onFunction with
  | closure bound snapshot =>
      cases fuel with
      | zero => simp [Analysis.apply] at checked
      | succ fuel =>
          simp only [Analysis.apply] at checked
          exact region_entered checked snapshot onArgument (by simp [bound]) tidy clean
  | _ => cases fuel <;> simp [Analysis.apply] at checked

/-- A stored function a `lam` made runs its region's body from the tagged
store that binds the argument. -/
theorem lam_runs (captured : TaggedStore) (level : Nat) (region : Region) {domain codomain : Ty}
    (value : Value domain) {origin : Origin} (live : origin ≠ .draw) :
    lamValue captured.erase level region domain codomain value =
      (evalOps (captured.set (level + 1) (⟨domain, value⟩, origin)).erase (level + 2)
        region.body).bind fun final => (final region.result).bind fun entry =>
          entry.read codomain := by
  have body := evalRegion_erase captured (level + 1) region ⟨domain, value⟩ live
  simp only [lamValue, body, Option.bind_assoc]

set_option maxHeartbeats 800000 in
/-- The body a call runs is the body the call rule enters, whether or not it
finishes. -/
@[trust_claim] theorem app_reached {fuel capacity next function argument : Nat}
    {environment : Environment} {store : TaggedStore} {result domain codomain : Ty}
    {attributes : List (String × Attr)} {summary : Summary}
    {apply : Value (.arrow domain codomain)} {value : Value domain}
    (checked : operation fuel capacity environment next
      (.mk .app [function, argument] result attributes []) = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store)
    (callee : store.erase function = some ⟨.arrow domain codomain, apply⟩)
    (operand : store.erase.read argument domain = some value) :
    ∃ (level : Nat) (region : Region) (captured : TaggedStore) (origin : Origin),
      store function = some (⟨.arrow domain codomain, apply⟩, .closure level region captured) ∧
      store.visible argument = some (⟨domain, value⟩, origin) ∧
      apply value = ((evalOps (captured.set (level + 1) (⟨domain, value⟩, origin)).erase
        (level + 2) region.body).bind fun final => (final region.result).bind fun entry =>
          entry.read codomain) ∧
      Entered capacity (captured.set (level + 1) (⟨domain, value⟩, origin)) (level + 2)
        region.body := by
  cases fuel with
  | zero => simp [operation] at checked
  | succ fuel =>
      obtain ⟨level, region, captured, origin, onFunction, onArgument, inStore, seen, rfl,
        applied, coveredFunction, coveredArgument, capturedTidy, clean⟩ :=
        app_read checked related tidy callee operand
      exact ⟨level, region, captured, origin, inStore, seen,
        lam_runs captured level region value clean.live,
        apply_entered applied coveredFunction coveredArgument capturedTidy clean⟩

/-- The arm a value case runs is the arm the stored tag selects, at the
evaluator's level. -/
@[trust_claim] theorem case_reached {fuel capacity next scrutinee : Nat}
    {environment : Environment} {store : TaggedStore} {result domain other : Ty}
    {attributes : List (String × Attr)} {onLeft onRight : Region} {summary : Summary}
    {value : Value (.sum domain other)}
    (checked : operation fuel capacity environment next
      (.mk .valueCase [scrutinee] result attributes [onLeft, onRight]) = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store)
    (boundLeft : onLeft.argument = some domain) (boundRight : onRight.argument = some other)
    (read : store.erase.read scrutinee (.sum domain other) = some value) :
    ∃ origin, store scrutinee = some (⟨.sum domain other, value⟩, origin) ∧ Clean origin ∧
      match value with
      | .inl payload => Entered capacity
          (store.set (next + 1) (⟨domain, payload⟩, origin.payload)) (next + 2) onLeft.body
      | .inr payload => Entered capacity
          (store.set (next + 1 + onLeft.levels) (⟨other, payload⟩, origin.payload))
          (next + 1 + onLeft.levels + 1) onRight.body := by
  cases fuel with
  | zero => simp [operation] at checked
  | succ fuel =>
      obtain ⟨first, second, left, right, inEnvironment, -, armedLeft, armedRight, -⟩ :=
        case_checked (.inl rfl) checked
      obtain ⟨origin, inStore, -, clean⟩ := tidy.read read
      refine ⟨origin, inStore, clean, ?_⟩
      cases related _ _ _ inEnvironment inStore with
      | inl active =>
          exact region_entered (armedLeft (present active)) related active (by simp [boundLeft])
            tidy clean.payload
      | inr active =>
          exact region_entered (armedRight (present active)) related active
            (by simp [boundRight]) tidy clean.payload

set_option maxHeartbeats 800000 in
/-- Each lane of a tabulation is entered at its own index. No other lane is
asked to succeed. -/
@[trust_claim] theorem lane_reached {fuel capacity next : Nat} {environment : Environment}
    {store : TaggedStore} {shape : Shape} {element : Ty} {attributes : List (String × Attr)}
    {body : Region} {summary : Summary}
    (checked : operation fuel capacity environment next
      (.mk .tabulate [] (.tensor shape element) attributes [body]) = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store)
    (bound : body.argument = some (.index shape)) (index : Shape.Index shape) :
    Entered capacity (store.set (next + 1) (⟨.index shape, index⟩, .data)) (next + 2)
      body.body := by
  cases fuel with
  | zero => simp [operation] at checked
  | succ fuel =>
      simp only [operation, Option.bind_eq_bind, Option.pure_def, Option.bind_some] at checked
      obtain ⟨item, -, -, onBody⟩ := lanes_checked checked
      exact region_entered (onBody index) related (.plain rfl) (by simp [bound]) tidy .data

/-! ### Folds -/

set_option maxHeartbeats 800000 in
/-- The suffix a fold has visited is a tagged fold, and the checker made its
two calls for the next visit at a summary describing the accumulator. -/
theorem fold_split : (fuel capacity length : Nat) → (function initial summary : Summary) →
    (level : Nat) → (region : Region) → (captured : TaggedStore) → (element result : Ty) →
    (stepValue : Value (.arrow element (.arrow result result))) →
    (front back : List (Value element)) → (head : Value element) →
    (start accumulator : Value result) → (origin : Origin) →
    fold fuel capacity length function initial = some summary →
    Covers function
      (⟨.arrow element (.arrow result result), stepValue⟩, .closure level region captured) →
    elementCarried element = true → (front ++ head :: back).length ≤ length →
    Covers initial (⟨result, start⟩, origin) → Tidy captured → Clean origin →
    back.foldrM (fun head rest => (stepValue head).bind fun stepped => stepped rest) start =
      some accumulator →
    ∃ depth headSummary inner reached answer final,
      Folded (.closure level region captured) element back (⟨result, start⟩, origin)
        (⟨result, accumulator⟩, final) ∧ Clean final ∧ profile 0 element = some headSummary ∧
      Analysis.apply depth capacity function headSummary = some inner ∧
      Analysis.apply depth capacity inner reached = some answer ∧
      Covers reached (⟨result, accumulator⟩, final)
  | _, _, 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, short, _, _, _, _ => by
      simp only [List.length_append, List.length_cons] at short
      omega
  | 0, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, checked, _, _, _, _, _, _, _ => by
      simp [fold] at checked
  | fuel + 1, capacity, length + 1, function, initial, summary, level, region, captured, element,
      result, stepValue, front, back, head, start, accumulator, origin, checked, onFunction,
      carried, short, onStart, tidy, clean, ran => by
      have again := onFunction
      cases onFunction with
      | plain flat => simp [elementCarried] at flat
      | closure bound snapshot =>
          simp only [fold, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
          obtain ⟨headSummary, profiled, inner, headApplied, visited, tailApplied, joined,
            unified, rest⟩ := checked
          rcases snoc_cases back with rfl | ⟨before, last, rfl⟩
          · simp only [List.foldrM_nil, Option.pure_def, Option.some.injEq] at ran
            subst ran
            exact ⟨fuel, headSummary, inner, initial, visited, origin, .empty, clean, profiled,
              headApplied, tailApplied, onStart⟩
          · simp only [List.foldrM_append, List.foldrM_cons, List.foldrM_nil, pure_bind,
              Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
            obtain ⟨middle, ⟨stepped, headRan, tailRan⟩, others⟩ := ran
            obtain ⟨between, single, betweenClean, onMiddle⟩ := visit_covered
              (covered fuel).2.2.2.1 again carried profiled headApplied tailApplied tidy onStart
              clean headRan tailRan
            obtain ⟨depth, nextHead, nextInner, reached, answer, final, folded, done, known,
              first, second, described⟩ := fold_split fuel capacity length _ joined summary level
              region captured element result _ front before head middle accumulator between rest
              again carried
              (by simp only [List.length_append, List.length_cons, List.length_nil] at short ⊢
                  omega)
              (join_right onMiddle unified) tidy betweenClean others
            exact ⟨depth, nextHead, nextInner, reached, answer, final,
              folded_join before [last] single folded, done, known, first, second, described⟩

set_option maxHeartbeats 800000 in
/-- At every split of a fold's list whose back the evaluator has folded, the
step's body is entered at the head, and once that call returns, the returned
function's body is entered at the accumulator. The head's call need not
return, and the front is never run. -/
@[trust_claim] theorem fold_reached {fuel capacity next step initial values : Nat}
    {environment : Environment} {store : TaggedStore} {result element : Ty}
    {attributes : List (String × Attr)} {summary : Summary}
    {front back : List (Value element)} {head : Value element}
    {stepValue : Value (.arrow element (.arrow result result))} {start accumulator : Value result}
    (checked : operation fuel capacity environment next
      (.mk .listFold [step, initial, values] result attributes []) = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store)
    (source : store.erase values = some ⟨.list element, front ++ head :: back⟩)
    (stepper : store.erase.read step (.arrow element (.arrow result result)) = some stepValue)
    (seed : store.erase.read initial result = some start)
    (suffix : back.foldrM (fun head rest => (stepValue head).bind fun stepped => stepped rest)
      start = some accumulator) :
    ∃ (level : Nat) (region : Region) (captured : TaggedStore)
      (valuesOrigin startOrigin reached : Origin),
      store values = some (⟨.list element, front ++ head :: back⟩, valuesOrigin) ∧
      store step = some (⟨.arrow element (.arrow result result), stepValue⟩,
        .closure level region captured) ∧
      store.visible initial = some (⟨result, start⟩, startOrigin) ∧
      Folded (.closure level region captured) element back (⟨result, start⟩, startOrigin)
        (⟨result, accumulator⟩, reached) ∧
      stepValue = lamValue captured.erase level region element (.arrow result result) ∧
      Entered capacity (captured.set (level + 1) (⟨element, head⟩, .data)) (level + 2)
        region.body ∧
      ∀ stepped, stepValue head = some stepped →
        ∃ (first : TaggedStore) (innerLevel : Nat) (innerRegion : Region)
          (innerCaptured : TaggedStore),
          CompleteBlock (captured.set (level + 1) (⟨element, head⟩, .data)) (level + 2)
            region.body first ∧
          first region.result = some (⟨.arrow result result, stepped⟩,
            .closure innerLevel innerRegion innerCaptured) ∧
          stepped = lamValue innerCaptured.erase innerLevel innerRegion result result ∧
          Clean reached ∧
          Entered capacity (innerCaptured.set (innerLevel + 1) (⟨result, accumulator⟩, reached))
            (innerLevel + 2) innerRegion.body := by
  cases fuel with
  | zero => simp [operation] at checked
  | succ fuel =>
  obtain ⟨valuesOrigin, inValues, -, -⟩ := tidy.seen source
  obtain ⟨stepOrigin, inStore, -, stepClean⟩ := tidy.read stepper
  obtain ⟨startOrigin, inSeed, seen, clean⟩ := tidy.read seed
  cases onValues : environment values with
  | none => simp [operation, onValues] at checked
  | some described =>
      cases described with
      | list length =>
          simp only [operation, onValues, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
            Option.bind_eq_some_iff] at checked
          obtain ⟨onStart, inInitial, function, inStep, answer, folded, -⟩ := checked
          cases related _ _ _ onValues inValues with
          | list carried bounded =>
              have onFunction := related _ _ _ inStep inStore
              have again := onFunction
              cases onFunction with
              | plain flat => simp [elementCarried] at flat
              | closure bound snapshot =>
                  cases stepClean with
                  | closure capturedTidy =>
                      obtain ⟨depth, headSummary, inner, onReached, visited, reached, run, done,
                        profiled, headApplied, tailApplied, onAccumulator⟩ := fold_split fuel
                        capacity length _ onStart answer _ _ _ element result _ front back head
                        start accumulator startOrigin folded again carried bounded
                        (related _ _ _ inInitial inSeed) capturedTidy clean suffix
                      have onHead := profile_covers 0 element headSummary profiled head .data
                        (carried_within 0 element carried head)
                      refine ⟨_, _, _, valuesOrigin, startOrigin, reached, inValues, inStore,
                        seen, run, rfl, apply_entered headApplied again onHead capturedTidy .data,
                        fun stepped headRan => ?_⟩
                      simp only [lamValue, Option.bind_eq_some_iff] at headRan
                      obtain ⟨curried, ranRegion, readCurried⟩ := headRan
                      obtain rfl := read_some readCurried
                      obtain ⟨first, between, headCall, partialCall, betweenClean⟩ :=
                        (covered depth).2.2.2.1 capacity _ headSummary inner _ _ _ _ _ .data _
                          headApplied again onHead capturedTidy .data ranRegion
                      have onStepped := ((sound depth).2.2.2.1 capacity _ headSummary inner _ _ _
                        _ _ headApplied again onHead).1 first _ headCall partialCall
                      have onceMore := onStepped
                      cases onStepped with
                      | closure innerBound innerSnapshot =>
                          cases betweenClean with
                          | closure innerTidy =>
                              exact ⟨first, _, _, _, headCall, partialCall, rfl, done,
                                apply_entered tailApplied onceMore onAccumulator innerTidy done⟩
                      | _ => simp [Analysis.apply] at tailApplied
      | _ => simp [operation, onValues] at checked

/-! ### A module's entry -/

/-- A closed module's entry block is entered from the empty store. -/
@[trust_claim] theorem closed_entered {fuel capacity : Nat} {declared : Option Nat}
    {source : Module} {result : Summary}
    (checked : Analysis.module fuel capacity declared source = some result)
    (bound : source.entry.argument = none) :
    Entered capacity (fun _ => none) 1 source.entry.body := by
  simp only [Analysis.module, bound, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
    Option.bind_eq_some_iff] at checked
  obtain ⟨final, onBody, -⟩ := checked
  exact ⟨fuel, _, final, onBody, EnvRelated.empty, Tidy.empty⟩

set_option maxHeartbeats 400000 in
/-- An open module's entry block is entered from the store that binds its
argument, when the argument's lists are within the declared bound. -/
@[trust_claim] theorem opened_entered {fuel capacity : Nat} {declared : Option Nat}
    {source : Module} {result : Summary} {argument : Entry}
    (checked : Analysis.module fuel capacity declared source = some result)
    (bound : source.entry.argument = some argument.ty)
    (within : ∀ limit, declared = some limit → Within limit argument.ty argument.value) :
    Entered capacity (TaggedStore.set (fun _ => none) 1 (argument, .data)) 2
      source.entry.body := by
  cases declared with
  | none => simp [Analysis.module, bound] at checked
  | some limit =>
      by_cases over : limit > capacity
      · simp [Analysis.module, bound, over] at checked
      · cases profiled : profile limit argument.ty with
        | none => simp [Analysis.module, bound, over, profiled] at checked
        | some summary =>
            simp only [Analysis.module, bound, over, profiled, ↓reduceIte, Option.bind_eq_bind,
              Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at checked
            obtain ⟨final, onBody, -⟩ := checked
            exact ⟨fuel, _, final, onBody,
              EnvRelated.empty.set (profile_covers limit _ summary profiled argument.value .data
                (within limit rfl)) 1,
              Tidy.empty.put (fun _ => .data) 1⟩

end RePPL.Choir.BoundedList.Reach
