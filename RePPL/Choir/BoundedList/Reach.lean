import RePPL.Choir.BoundedList.Analysis

/-! What a module's execution produces, and the relation a list summary bears to it.

A stored function is extensional: two `lam` bodies can denote one function
while one of them builds a longer discarded list. A value therefore carries
an origin, which records the `lam` region that created a function and the
store it captured. Only the `lam` rule creates a closure origin, and a call
runs the region its origin names.

`OccursOp` and `OccursBlock` hold of every value an execution produces,
whether or not the enclosing operation, block or module finishes. A
categorical draw may take any lane, a loop attempt runs from the loop's own
store whatever its outcome, and a comparison against a live uniform draw takes
both answers. Each of these admits at least what the evaluator reaches.

This module defines the relations and their structural facts. It proves no
bound for a module: the preservation of `Covers` by the checker, and the
coverage of the evaluator by these rules, are separate results.
-/

set_option autoImplicit false

namespace RePPL.Choir.BoundedList.Reach

open RePPL.Ch RePPL.Choir.BoundedList.Analysis

/-- Where a value's functions came from. `draw` marks the level of a live
uniform draw, which no deterministic operation can read. -/
inductive Origin where
  | data
  | draw
  | pair (left right : Origin)
  | arm (payload : Origin)
  | lanes (shape : Shape) (lane : Shape.Index shape → Origin)
  | closure (level : Nat) (region : Region) (captured : Nat → Option (Entry × Origin))

namespace Origin

def left : Origin → Origin
  | .pair origin _ => origin
  | _ => .data

def right : Origin → Origin
  | .pair _ origin => origin
  | _ => .data

def payload : Origin → Origin
  | .arm origin => origin
  | _ => .data

def lane (origin : Origin) (shape : Shape) (index : Shape.Index shape) : Origin :=
  match origin with
  | .lanes actual table => if same : shape = actual then table (same ▸ index) else .data
  | _ => .data

end Origin

/-- A stored value with its origin. -/
abbrev Tagged : Type := Entry × Origin

abbrev TaggedStore : Type := Nat → Option Tagged

namespace TaggedStore

def set (store : TaggedStore) (level : Nat) (value : Tagged) : TaggedStore :=
  fun probe => if probe = level then some value else store probe

/-- The evaluator's store. A live draw's level is undefined there. -/
def erase (store : TaggedStore) : Store := fun level =>
  match store level with
  | some (_, .draw) => none
  | some (entry, _) => some entry
  | none => none

/-- An operand read. The placeholder at a live draw's level is no operand. -/
def visible (store : TaggedStore) (level : Nat) : Option Tagged :=
  match store level with
  | some (_, .draw) => none
  | found => found

def origin (store : TaggedStore) (level : Nat) : Origin :=
  match store level with
  | some (_, origin) => origin
  | none => .data

end TaggedStore

/-- The function the evaluator stores for a `lam` at `next`. -/
def lamValue (store : Store) (next : Nat) (region : Region) (argument result : Ty) :
    Value (.arrow argument result) :=
  fun value => (evalRegion store (next + 1) region ⟨argument, value⟩).bind fun entry =>
    entry.read result

/-- The origin a region-free operation's result inherits from its operands. -/
def flow (store : TaggedStore) : Op → Origin
  | .mk .pair [first, second] _ _ [] => .pair (store.origin first) (store.origin second)
  | .mk .first [child] _ _ [] => (store.origin child).left
  | .mk .second [child] _ _ [] => (store.origin child).right
  | .mk .inl [child] _ _ [] | .mk .inr [child] _ _ [] => .arm (store.origin child)
  | .mk .ret [child] _ _ [] => store.origin child
  | .mk .select [condition, onTrue, onFalse] _ _ [] =>
      match (store.erase.read condition .bool : Option Bool) with
      | some true => store.origin onTrue
      | _ => store.origin onFalse
  | .mk .tensorIndex [tensor, index] _ _ [] =>
      match store tensor with
      | some (⟨.tensor shape _, _⟩, origin) =>
          (match store.erase.read index (.index shape) with
            | some coordinate => origin.lane shape coordinate
            | none => .data)
      | _ => .data
  | _ => .data

/-- A summary describes a tagged value. A closure's summary names the same
region and level as its origin, and describes the store that origin captured.
No clause says that a call is safe. -/
inductive Covers : Summary → Tagged → Prop where
  | plain {entry : Entry} {origin : Origin} (carried : elementCarried entry.ty = true) :
      Covers .plain (entry, origin)
  | list {element : Ty} {values : List (Value element)} {bound : Nat} {origin : Origin}
      (carried : elementCarried element = true) (bounded : values.length ≤ bound) :
      Covers (.list bound) (⟨.list element, values⟩, origin)
  | pair {left right : Summary} {first second : Ty} {value : Value (.product first second)}
      {origin : Origin} (onLeft : Covers left (⟨first, value.1⟩, origin.left))
      (onRight : Covers right (⟨second, value.2⟩, origin.right)) :
      Covers (.pair left right) (⟨.product first second, value⟩, origin)
  | inl {left right : Summary} {first second : Ty} {value : Value first} {origin : Origin}
      (active : Covers left (⟨first, value⟩, origin.payload)) :
      Covers (.choice left right) (⟨.sum first second, Sum.inl value⟩, origin)
  | inr {left right : Summary} {first second : Ty} {value : Value second} {origin : Origin}
      (active : Covers right (⟨second, value⟩, origin.payload)) :
      Covers (.choice left right) (⟨.sum first second, Sum.inr value⟩, origin)
  | tensor {element : Summary} {shape : Shape} {ty : Ty} {table : Value (.tensor shape ty)}
      {origin : Origin}
      (each : ∀ index, Covers element (⟨ty, table index⟩, origin.lane shape index)) :
      Covers (.tensor element) (⟨.tensor shape ty, table⟩, origin)
  | closure {level : Nat} {argument result : Ty} {attributes : List (String × Attr)}
      {region : Region} {captured : Nat → Option Summary} {store : TaggedStore}
      (bound : region.argument = some argument)
      (snapshot : ∀ probe summary tagged, captured probe = some summary →
        store probe = some tagged → Covers summary tagged) :
      Covers (.closure level (.mk .lam [] (.arrow argument result) attributes [region]) captured)
        (⟨.arrow argument result, lamValue store.erase level region argument result⟩,
          .closure level region store)

/-- Every level both sides bind is described. -/
def EnvRelated (environment : Environment) (store : TaggedStore) : Prop :=
  ∀ probe summary tagged, environment probe = some summary → store probe = some tagged →
    Covers summary tagged

theorem EnvRelated.set {environment : Environment} {store : TaggedStore} {summary : Summary}
    {tagged : Tagged} (related : EnvRelated environment store) (covered : Covers summary tagged)
    (level : Nat) : EnvRelated (environment.set level summary) (store.set level tagged) := by
  intro probe found value inEnvironment inStore
  by_cases same : probe = level
  · simp only [Environment.set, TaggedStore.set, same, ↓reduceIte, Option.some.injEq]
      at inEnvironment inStore
    subst inEnvironment inStore
    exact covered
  · simp only [Environment.set, TaggedStore.set, same, ↓reduceIte] at inEnvironment inStore
    exact related probe found value inEnvironment inStore

/-- Every list a value holds has at most `capacity` elements. A function holds
none until it is called, and a call's products are occurrences of their own. -/
def Within (capacity : Nat) : (ty : Ty) → Value ty → Prop
  | .list element, values =>
      let items : List (Value element) := values
      items.length ≤ capacity ∧ ∀ value ∈ items, Within capacity element value
  | .product left right, value => Within capacity left value.1 ∧ Within capacity right value.2
  | .sum left right, value =>
      match value with
      | .inl value => Within capacity left value
      | .inr value => Within capacity right value
  | .tensor _ element, table => ∀ index, Within capacity element (table index)
  | _, _ => True

theorem carried_within (capacity : Nat) : (ty : Ty) → elementCarried ty = true →
    (value : Value ty) → Within capacity ty value
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .real, _, _ | .nnreal, _, _
  | .positive, _, _ | .unitInterval, _, _ | .index _, _, _ => trivial
  | .product left right, carried, value => by
      simp only [elementCarried, Bool.and_eq_true] at carried
      exact And.intro (carried_within capacity left carried.1 value.1)
        (carried_within capacity right carried.2 value.2)
  | .sum left right, carried, .inl value => by
      simp only [elementCarried, Bool.and_eq_true] at carried
      exact carried_within capacity left carried.1 value
  | .sum left right, carried, .inr value => by
      simp only [elementCarried, Bool.and_eq_true] at carried
      exact carried_within capacity right carried.2 value
  | .tensor _ element, carried, table => by
      intro index
      exact carried_within capacity element (by simpa only [elementCarried] using carried)
        (table index)
  | .list _, carried, _ | .arrow _ _, carried, _ | .thunk _ _, carried, _ => by
      simp only [elementCarried, Bool.false_eq_true] at carried

/-- A described value whose summary fits holds no list past the capacity. -/
@[trust_claim] theorem covers_within {capacity : Nat} {summary : Summary} {tagged : Tagged}
    (covered : Covers summary tagged) (fit : fits capacity summary = true) :
    Within capacity tagged.1.ty tagged.1.value := by
  induction covered with
  | plain carried => exact carried_within capacity _ carried _
  | list carried bounded =>
      simp only [fits, decide_eq_true_eq] at fit
      exact And.intro (Nat.le_trans bounded fit)
        (fun value _ => carried_within capacity _ carried value)
  | pair _ _ first second =>
      simp only [fits, Bool.and_eq_true] at fit
      exact And.intro (first fit.1) (second fit.2)
  | inl _ active =>
      simp only [fits, Bool.and_eq_true] at fit
      exact active fit.1
  | inr _ active =>
      simp only [fits, Bool.and_eq_true] at fit
      exact active fit.2
  | tensor _ each =>
      simp only [fits] at fit
      intro index
      exact each index fit
  | closure _ _ _ => trivial

/-- A declared argument within its bound is described by its profile, at any
origin: a profiled type holds no function. -/
@[trust_claim] theorem profile_covers (bound : Nat) : (ty : Ty) → (summary : Summary) →
    profile bound ty = some summary → (value : Value ty) → (origin : Origin) →
    Within bound ty value → Covers summary (⟨ty, value⟩, origin)
  | .list element, summary, profiled, values, origin, within => by
      simp only [profile] at profiled
      split at profiled
      · rename_i carried
        cases profiled
        exact .list carried within.1
      · cases profiled
  | .product left right, summary, profiled, value, origin, within => by
      simp only [profile, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at profiled
      obtain ⟨first, onLeft, second, onRight, rfl⟩ := profiled
      exact .pair (profile_covers bound left first onLeft value.1 _ within.1)
        (profile_covers bound right second onRight value.2 _ within.2)
  | .sum left right, summary, profiled, value, origin, within => by
      simp only [profile, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at profiled
      obtain ⟨first, onLeft, second, onRight, rfl⟩ := profiled
      cases value with
      | inl value => exact .inl (profile_covers bound left first onLeft value _ within)
      | inr value => exact .inr (profile_covers bound right second onRight value _ within)
  | .tensor shape element, summary, profiled, table, origin, within => by
      simp only [profile, Option.map_eq_some_iff] at profiled
      obtain ⟨inner, onElement, rfl⟩ := profiled
      exact .tensor fun index =>
        profile_covers bound element inner onElement (table index) _ (within index)
  | .arrow _ _, _, profiled, _, _, _ | .thunk _ _, _, profiled, _, _, _ => by
      simp only [profile, reduceCtorEq] at profiled
  | .unit, _, profiled, _, _, _ | .bool, _, profiled, _, _, _ | .atom, _, profiled, _, _, _
  | .nat, _, profiled, _, _, _ | .real, _, profiled, _, _, _ | .nnreal, _, profiled, _, _, _
  | .positive, _, profiled, _, _, _ | .unitInterval, _, profiled, _, _, _
  | .index _, _, profiled, _, _, _ => by
      simp only [profile, Option.some.injEq] at profiled
      subst profiled
      exact .plain rfl

/-- A join describes whatever its left side describes. -/
theorem join_left {left right joined : Summary} {tagged : Tagged} (covered : Covers left tagged)
    (unified : join left right = some joined) : Covers joined tagged := by
  induction covered generalizing right joined with
  | plain carried =>
      cases right <;> simp [join] at unified <;> (subst unified; exact .plain carried)
  | list carried bounded =>
      cases right <;> simp [join] at unified <;> (subst unified; exact .list carried (by omega))
  | pair onLeft onRight first second =>
      cases right with
      | absent => simp [join] at unified; subst unified; exact .pair onLeft onRight
      | pair otherLeft otherRight =>
          simp only [join, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at unified
          obtain ⟨_, joinedLeft, _, joinedRight, rfl⟩ := unified
          exact .pair (first joinedLeft) (second joinedRight)
      | _ => simp [join] at unified
  | inl payload active =>
      cases right with
      | absent => simp [join] at unified; subst unified; exact .inl payload
      | choice otherLeft otherRight =>
          simp only [join, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at unified
          obtain ⟨_, joinedLeft, _, _, rfl⟩ := unified
          exact .inl (active joinedLeft)
      | _ => simp [join] at unified
  | inr payload active =>
      cases right with
      | absent => simp [join] at unified; subst unified; exact .inr payload
      | choice otherLeft otherRight =>
          simp only [join, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at unified
          obtain ⟨_, _, _, joinedRight, rfl⟩ := unified
          exact .inr (active joinedRight)
      | _ => simp [join] at unified
  | tensor lanes each =>
      cases right with
      | absent => simp [join] at unified; subst unified; exact .tensor lanes
      | tensor other =>
          simp only [join, Option.map_eq_some_iff] at unified
          obtain ⟨_, joinedElement, rfl⟩ := unified
          exact .tensor fun index => each index joinedElement
      | _ => simp [join] at unified
  | closure bound snapshot _ =>
      cases right <;> simp [join] at unified
      subst unified
      exact .closure bound snapshot

/-- A join describes whatever its right side describes. -/
theorem join_right {left right joined : Summary} {tagged : Tagged} (covered : Covers right tagged)
    (unified : join left right = some joined) : Covers joined tagged := by
  induction covered generalizing left joined with
  | plain carried =>
      cases left <;> simp [join] at unified <;> (subst unified; exact .plain carried)
  | list carried bounded =>
      cases left <;> simp [join] at unified <;> (subst unified; exact .list carried (by omega))
  | pair onLeft onRight first second =>
      cases left with
      | absent => simp [join] at unified; subst unified; exact .pair onLeft onRight
      | pair otherLeft otherRight =>
          simp only [join, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at unified
          obtain ⟨_, joinedLeft, _, joinedRight, rfl⟩ := unified
          exact .pair (first joinedLeft) (second joinedRight)
      | _ => simp [join] at unified
  | inl payload active =>
      cases left with
      | absent => simp [join] at unified; subst unified; exact .inl payload
      | choice otherLeft otherRight =>
          simp only [join, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at unified
          obtain ⟨_, joinedLeft, _, _, rfl⟩ := unified
          exact .inl (active joinedLeft)
      | _ => simp [join] at unified
  | inr payload active =>
      cases left with
      | absent => simp [join] at unified; subst unified; exact .inr payload
      | choice otherLeft otherRight =>
          simp only [join, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
            Option.some.injEq] at unified
          obtain ⟨_, _, _, joinedRight, rfl⟩ := unified
          exact .inr (active joinedRight)
      | _ => simp [join] at unified
  | tensor lanes each =>
      cases left with
      | absent => simp [join] at unified; subst unified; exact .tensor lanes
      | tensor other =>
          simp only [join, Option.map_eq_some_iff] at unified
          obtain ⟨_, joinedElement, rfl⟩ := unified
          exact .tensor fun index => each index joinedElement
      | _ => simp [join] at unified
  | closure bound snapshot _ =>
      cases left <;> simp [join] at unified
      subst unified
      exact .closure bound snapshot

/-! ### Executions -/

mutual

/-- One operation finished with this result. -/
inductive CompleteOp : TaggedStore → Nat → Op → Tagged → Prop where
  | atomic {store : TaggedStore} {next : Nat} {op : Op} {entry : Entry}
      (flat : op.regions = []) (direct : op.mnemonic ≠ .app ∧ op.mnemonic ≠ .listFold)
      (ran : evalOp store.erase next op = some entry) (typed : entry.ty = op.result) :
      CompleteOp store next op (entry, flow store op)
  | compare {store : TaggedStore} {next left right : Nat} {attributes : List (String × Attr)}
      {marker : Entry} {threshold : Value .unitInterval} (answer : Bool)
      (live : store left = some (marker, .draw))
      (read : store.erase.read right .unitInterval = some threshold) :
      CompleteOp store next (.mk .intervalLt [left, right] .bool attributes [])
        (⟨.bool, answer⟩, .data)
  | categorical {store : TaggedStore} {next weights count : Nat}
      {attributes : List (String × Attr)} (lane : Shape.Index [count]) :
      CompleteOp store next (.mk .categorical [weights] (.index [count]) attributes [])
        (⟨.index [count], lane⟩, .data)
  | lam {store : TaggedStore} {next : Nat} {argument result : Ty}
      {attributes : List (String × Attr)} {region : Region}
      (bound : region.argument = some argument) :
      CompleteOp store next (.mk .lam [] (.arrow argument result) attributes [region])
        (⟨.arrow argument result, lamValue store.erase next region argument result⟩,
          .closure next region store)
  | app {store : TaggedStore} {next function argument level : Nat} {domain result : Ty}
      {attributes : List (String × Attr)} {apply : Value (.arrow domain result)}
      {region : Region} {captured final : TaggedStore} {value answer : Tagged}
      (callee : store function = some (⟨.arrow domain result, apply⟩,
        .closure level region captured))
      (operand : store.visible argument = some value)
      (body : CompleteBlock (captured.set (level + 1) value) (level + 2) region.body final)
      (yielded : final region.result = some answer) (typed : answer.1.ty = result) :
      CompleteOp store next (.mk .app [function, argument] result attributes []) answer
  | left {store final : TaggedStore} {next scrutinee : Nat} {mnemonic : Mnemonic}
      {first second result : Ty} {attributes : List (String × Attr)} {onLeft onRight : Region}
      {value : Value first} {origin : Origin} {answer : Tagged}
      (kind : mnemonic = .valueCase ∨ mnemonic = .codeCase)
      (bound : onLeft.argument = some first)
      (scrutinized : store scrutinee = some (⟨.sum first second, Sum.inl value⟩, origin))
      (body : CompleteBlock (store.set (next + 1) (⟨first, value⟩, origin.payload)) (next + 2)
        onLeft.body final)
      (yielded : final onLeft.result = some answer) (typed : answer.1.ty = result) :
      CompleteOp store next (.mk mnemonic [scrutinee] result attributes [onLeft, onRight]) answer
  | right {store final : TaggedStore} {next scrutinee : Nat} {mnemonic : Mnemonic}
      {first second result : Ty} {attributes : List (String × Attr)} {onLeft onRight : Region}
      {value : Value second} {origin : Origin} {answer : Tagged}
      (kind : mnemonic = .valueCase ∨ mnemonic = .codeCase)
      (bound : onRight.argument = some second)
      (scrutinized : store scrutinee = some (⟨.sum first second, Sum.inr value⟩, origin))
      (body : CompleteBlock
        (store.set (next + 1 + onLeft.levels) (⟨second, value⟩, origin.payload))
        (next + 1 + onLeft.levels + 1) onRight.body final)
      (yielded : final onRight.result = some answer) (typed : answer.1.ty = result) :
      CompleteOp store next (.mk mnemonic [scrutinee] result attributes [onLeft, onRight]) answer
  | tabulate {store : TaggedStore} {next : Nat} {shape : Shape} {element : Ty}
      {attributes : List (String × Attr)} {region : Region}
      {finals : Shape.Index shape → TaggedStore} {table : Shape.Index shape → Value element}
      {origins : Shape.Index shape → Origin}
      (bound : region.argument = some (.index shape))
      (bodies : ∀ index, CompleteBlock (store.set (next + 1) (⟨.index shape, index⟩, .data))
        (next + 2) region.body (finals index))
      (yielded : ∀ index, finals index region.result =
        some (⟨element, table index⟩, origins index)) :
      CompleteOp store next (.mk .tabulate [] (.tensor shape element) attributes [region])
        (⟨.tensor shape element, table⟩, .lanes shape origins)
  | vmap {store : TaggedStore} {next values : Nat} {shape : Shape} {argument element : Ty}
      {attributes : List (String × Attr)} {region : Region}
      {source : Value (.tensor shape argument)} {origin : Origin}
      {finals : Shape.Index shape → TaggedStore} {table : Shape.Index shape → Value element}
      {origins : Shape.Index shape → Origin}
      (bound : region.argument = some argument)
      (mapped : store values = some (⟨.tensor shape argument, source⟩, origin))
      (bodies : ∀ index, CompleteBlock
        (store.set (next + 1) (⟨argument, source index⟩, origin.lane shape index)) (next + 2)
        region.body (finals index))
      (yielded : ∀ index, finals index region.result =
        some (⟨element, table index⟩, origins index)) :
      CompleteOp store next (.mk .vmap [values] (.tensor shape element) attributes [region])
        (⟨.tensor shape element, table⟩, .lanes shape origins)
  | loop {store final : TaggedStore} {next yielded : Nat} {result : Ty}
      {attributes : List (String × Attr)} {body : List Op} {payload : Value result}
      {origin : Origin} (attempt : CompleteBlock store (next + 1) body final)
      (accepted : final yielded = some (⟨.sum .unit result, Sum.inr payload⟩, origin)) :
      CompleteOp store next (.mk .loop [] result attributes [.mk none body yielded])
        (⟨result, payload⟩, origin.payload)
  | fold {store : TaggedStore} {next step initial values : Nat} {element result : Ty}
      {attributes : List (String × Attr)} {list : List (Value element)}
      {valuesOrigin stepOrigin : Origin} {start answer : Tagged}
      {stepValue : Value (.arrow element (.arrow result result))}
      (source : store values = some (⟨.list element, list⟩, valuesOrigin))
      (stepper : store step =
        some (⟨.arrow element (.arrow result result), stepValue⟩, stepOrigin))
      (seed : store.visible initial = some start)
      (folded : Folded stepOrigin element list start answer) (typed : answer.1.ty = result) :
      CompleteOp store next (.mk .listFold [step, initial, values] result attributes []) answer
  | iterate {store : TaggedStore} {next initial values : Nat} {element state : Ty}
      {attributes : List (String × Attr)} {region : Region} {list : List (Value element)}
      {valuesOrigin startOrigin : Origin} {start : Value state} {answer : Value state × Origin}
      (bound : region.argument = some (.product element state))
      (source : store values = some (⟨.list element, list⟩, valuesOrigin))
      (seed : store.visible initial = some (⟨state, start⟩, startOrigin))
      (iterated : Iterated store (next + 1) region element state list (start, startOrigin)
        answer) :
      CompleteOp store next (.mk .listIterate [initial, values] state attributes [region])
        (⟨state, answer.1⟩, answer.2)

/-- A block finished in this store. A uniform draw marks its level and binds
no value there. -/
inductive CompleteBlock : TaggedStore → Nat → List Op → TaggedStore → Prop where
  | nil {store : TaggedStore} {next : Nat} : CompleteBlock store next [] store
  | cons {store final : TaggedStore} {next : Nat} {op : Op} {rest : List Op} {tagged : Tagged}
      (first : CompleteOp store next op tagged)
      (others : CompleteBlock (store.set next tagged) (next + op.levels) rest final) :
      CompleteBlock store next (op :: rest) final
  | draw {store final : TaggedStore} {next : Nat} {attributes : List (String × Attr)}
      {rest : List Op}
      (others : CompleteBlock (store.set next (⟨.unit, ()⟩, .draw)) (next + 1) rest final) :
      CompleteBlock store next (.mk .uniform [] .unitInterval attributes [] :: rest) final

/-- A right fold over a suffix already visited, by the step its origin names.
Each element takes two calls: the step at the head, and its result at the
accumulator. -/
inductive Folded : Origin → (element : Ty) → List (Value element) → Tagged → Tagged →
    Prop where
  | empty {step : Origin} {element : Ty} {start : Tagged} : Folded step element [] start start
  | visit {level innerLevel : Nat} {region innerRegion : Region}
      {captured innerCaptured first second : TaggedStore} {element : Ty} {head : Value element}
      {tail : List (Value element)} {start accumulator answer : Tagged} {curried : Entry}
      (suffix : Folded (.closure level region captured) element tail start accumulator)
      (headCall : CompleteBlock (captured.set (level + 1) (⟨element, head⟩, .data)) (level + 2)
        region.body first)
      (partialCall : first region.result =
        some (curried, .closure innerLevel innerRegion innerCaptured))
      (tailCall : CompleteBlock (innerCaptured.set (innerLevel + 1) accumulator)
        (innerLevel + 2) innerRegion.body second)
      (yielded : second innerRegion.result = some answer) :
      Folded (.closure level region captured) element (head :: tail) start answer

/-- A forward fold of a region over a prefix, from the head. Each element runs
the body from the same store, bound to the element beside the state so far. -/
inductive Iterated : TaggedStore → Nat → Region → (element state : Ty) → List (Value element) →
    Value state × Origin → Value state × Origin → Prop where
  | empty {store : TaggedStore} {next : Nat} {region : Region} {element state : Ty}
      {current : Value state × Origin} :
      Iterated store next region element state [] current current
  | visit {store : TaggedStore} {next : Nat} {region : Region} {element state : Ty}
      {head : Value element} {tail : List (Value element)}
      {current answer : Value state × Origin} {final : TaggedStore} {value : Value state}
      {origin : Origin}
      (body : CompleteBlock
        (store.set next (⟨.product element state, (head, current.1)⟩, .pair .data current.2))
        (next + 1) region.body final)
      (yielded : final region.result = some (⟨state, value⟩, origin))
      (rest : Iterated store next region element state tail (value, origin) answer) :
      Iterated store next region element state (head :: tail) current answer

end

mutual

/-- This value was produced while the operation ran, whether or not it
finished. -/
inductive OccursOp : TaggedStore → Nat → Op → Tagged → Prop where
  | result {store : TaggedStore} {next : Nat} {op : Op} {tagged : Tagged}
      (finished : CompleteOp store next op tagged) : OccursOp store next op tagged
  | call {store captured : TaggedStore} {next function argument level : Nat} {result : Ty}
      {attributes : List (String × Attr)} {callee : Entry} {region : Region}
      {value tagged : Tagged}
      (read : store function = some (callee, .closure level region captured))
      (operand : store.visible argument = some value)
      (inner : OccursBlock (captured.set (level + 1) value) (level + 2) region.body tagged) :
      OccursOp store next (.mk .app [function, argument] result attributes []) tagged
  | left {store : TaggedStore} {next scrutinee : Nat} {mnemonic : Mnemonic}
      {first second result : Ty} {attributes : List (String × Attr)} {onLeft onRight : Region}
      {value : Value first} {origin : Origin} {tagged : Tagged}
      (kind : mnemonic = .valueCase ∨ mnemonic = .codeCase)
      (bound : onLeft.argument = some first)
      (scrutinized : store scrutinee = some (⟨.sum first second, Sum.inl value⟩, origin))
      (inner : OccursBlock (store.set (next + 1) (⟨first, value⟩, origin.payload)) (next + 2)
        onLeft.body tagged) :
      OccursOp store next (.mk mnemonic [scrutinee] result attributes [onLeft, onRight]) tagged
  | right {store : TaggedStore} {next scrutinee : Nat} {mnemonic : Mnemonic}
      {first second result : Ty} {attributes : List (String × Attr)} {onLeft onRight : Region}
      {value : Value second} {origin : Origin} {tagged : Tagged}
      (kind : mnemonic = .valueCase ∨ mnemonic = .codeCase)
      (bound : onRight.argument = some second)
      (scrutinized : store scrutinee = some (⟨.sum first second, Sum.inr value⟩, origin))
      (inner : OccursBlock
        (store.set (next + 1 + onLeft.levels) (⟨second, value⟩, origin.payload))
        (next + 1 + onLeft.levels + 1) onRight.body tagged) :
      OccursOp store next (.mk mnemonic [scrutinee] result attributes [onLeft, onRight]) tagged
  | tabulated {store : TaggedStore} {next : Nat} {shape : Shape} {element : Ty}
      {attributes : List (String × Attr)} {region : Region} {tagged : Tagged}
      (bound : region.argument = some (.index shape)) (index : Shape.Index shape)
      (inner : OccursBlock (store.set (next + 1) (⟨.index shape, index⟩, .data)) (next + 2)
        region.body tagged) :
      OccursOp store next (.mk .tabulate [] (.tensor shape element) attributes [region]) tagged
  | mapped {store : TaggedStore} {next values : Nat} {shape : Shape} {argument element : Ty}
      {attributes : List (String × Attr)} {region : Region}
      {source : Value (.tensor shape argument)} {origin : Origin} {tagged : Tagged}
      (bound : region.argument = some argument)
      (read : store values = some (⟨.tensor shape argument, source⟩, origin))
      (index : Shape.Index shape)
      (inner : OccursBlock
        (store.set (next + 1) (⟨argument, source index⟩, origin.lane shape index)) (next + 2)
        region.body tagged) :
      OccursOp store next (.mk .vmap [values] (.tensor shape element) attributes [region]) tagged
  | attempt {store : TaggedStore} {next yielded : Nat} {result : Ty}
      {attributes : List (String × Attr)} {body : List Op} {tagged : Tagged}
      (inner : OccursBlock store (next + 1) body tagged) :
      OccursOp store next (.mk .loop [] result attributes [.mk none body yielded]) tagged
  | foldHead {store captured : TaggedStore} {next step initial values level : Nat}
      {element result : Ty} {attributes : List (String × Attr)}
      {front back : List (Value element)} {head : Value element} {valuesOrigin : Origin}
      {stepValue : Value (.arrow element (.arrow result result))} {region : Region}
      {start accumulator tagged : Tagged}
      (source : store values = some (⟨.list element, front ++ head :: back⟩, valuesOrigin))
      (stepper : store step = some (⟨.arrow element (.arrow result result), stepValue⟩,
        .closure level region captured))
      (seed : store.visible initial = some start)
      (suffix : Folded (.closure level region captured) element back start accumulator)
      (inner : OccursBlock (captured.set (level + 1) (⟨element, head⟩, .data)) (level + 2)
        region.body tagged) :
      OccursOp store next (.mk .listFold [step, initial, values] result attributes []) tagged
  | foldTail {store captured innerCaptured first : TaggedStore}
      {next step initial values level innerLevel : Nat} {element result : Ty}
      {attributes : List (String × Attr)} {front back : List (Value element)}
      {head : Value element} {valuesOrigin : Origin} {curried : Entry}
      {stepValue : Value (.arrow element (.arrow result result))}
      {region innerRegion : Region} {start accumulator tagged : Tagged}
      (source : store values = some (⟨.list element, front ++ head :: back⟩, valuesOrigin))
      (stepper : store step = some (⟨.arrow element (.arrow result result), stepValue⟩,
        .closure level region captured))
      (seed : store.visible initial = some start)
      (suffix : Folded (.closure level region captured) element back start accumulator)
      (headCall : CompleteBlock (captured.set (level + 1) (⟨element, head⟩, .data)) (level + 2)
        region.body first)
      (partialCall : first region.result =
        some (curried, .closure innerLevel innerRegion innerCaptured))
      (inner : OccursBlock (innerCaptured.set (innerLevel + 1) accumulator) (innerLevel + 2)
        innerRegion.body tagged) :
      OccursOp store next (.mk .listFold [step, initial, values] result attributes []) tagged
  | iterated {store : TaggedStore} {next initial values : Nat} {element state : Ty}
      {attributes : List (String × Attr)} {region : Region}
      {front back : List (Value element)} {head : Value element}
      {valuesOrigin startOrigin : Origin} {start : Value state}
      {current : Value state × Origin} {tagged : Tagged}
      (bound : region.argument = some (.product element state))
      (source : store values = some (⟨.list element, front ++ head :: back⟩, valuesOrigin))
      (seed : store.visible initial = some (⟨state, start⟩, startOrigin))
      (visited : Iterated store (next + 1) region element state front (start, startOrigin)
        current)
      (inner : OccursBlock
        (store.set (next + 1) (⟨.product element state, (head, current.1)⟩, .pair .data current.2))
        (next + 2) region.body tagged) :
      OccursOp store next (.mk .listIterate [initial, values] state attributes [region]) tagged

/-- This value was produced while the block ran. No rule asks that a later
operation succeeds. -/
inductive OccursBlock : TaggedStore → Nat → List Op → Tagged → Prop where
  | here {store : TaggedStore} {next : Nat} {op : Op} {rest : List Op} {tagged : Tagged}
      (inner : OccursOp store next op tagged) : OccursBlock store next (op :: rest) tagged
  | later {store : TaggedStore} {next : Nat} {op : Op} {rest : List Op} {done tagged : Tagged}
      (first : CompleteOp store next op done)
      (inner : OccursBlock (store.set next done) (next + op.levels) rest tagged) :
      OccursBlock store next (op :: rest) tagged
  | draw {store : TaggedStore} {next : Nat} {attributes : List (String × Attr)}
      {rest : List Op} {tagged : Tagged}
      (inner : OccursBlock (store.set next (⟨.unit, ()⟩, .draw)) (next + 1) rest tagged) :
      OccursBlock store next (.mk .uniform [] .unitInterval attributes [] :: rest) tagged

end

/-- What a completed prefix reaches next is an occurrence of the whole block,
whatever follows it. -/
@[trust_claim] theorem occurs_after {op : Op} {rest : List Op} {tagged : Tagged} :
    (before : List Op) → (store middle : TaggedStore) → (next : Nat) →
    CompleteBlock store next before middle →
    OccursOp middle (next + Op.levelsOf before) op tagged →
    OccursBlock store next (before ++ op :: rest) tagged
  | [], _, _, _, finished, inner => by
      cases finished
      simpa only [Op.levelsOf, Nat.add_zero, List.nil_append] using OccursBlock.here inner
  | _ :: others, _, _, _, finished, inner => by
      cases finished with
      | cons step remaining =>
          exact .later step (occurs_after others _ _ _ remaining
            (by simpa only [Op.levelsOf, Nat.add_assoc] using inner))
      | draw remaining =>
          exact .draw (occurs_after others _ _ _ remaining
            (by simpa only [Op.levelsOf, Op.levels, Region.levelsOf, Nat.add_zero,
              Nat.add_assoc] using inner))

/-- The result of the operation a completed prefix reaches is an occurrence. -/
@[trust_claim] theorem occurs_result {before : List Op} {store middle : TaggedStore} {next : Nat}
    {op : Op} {rest : List Op} {tagged : Tagged} (finished : CompleteBlock store next before middle)
    (step : CompleteOp middle (next + Op.levelsOf before) op tagged) :
    OccursBlock store next (before ++ op :: rest) tagged :=
  occurs_after before _ _ _ finished (.result step)

end RePPL.Choir.BoundedList.Reach
