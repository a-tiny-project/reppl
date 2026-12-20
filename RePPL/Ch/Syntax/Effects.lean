module

public import RePPL.Ch.Syntax.Type.Effect
public import RePPL.Ch.Syntax.Walk

@[expose] public section

set_option autoImplicit false

/-!
# The effects of phrases

Under a refined context, a latent per entry, a phrase has a latent and an
effect: whether evaluating or running it may read the table that store passing
realizes. Values can read, since `app` is a value. `typing` states the rules
once for any `Discipline`. `synth` reads them with effects, and `infer` reads
them as constraints over effect variables.

The annotation `Ann carrier phrase` gives the latent at each position that
synthesis cannot give: a `lam`'s argument, a recursion's state and the thunk
its call returns, a fold's state, the side an injection leaves, and a
failure's result. Every other binder takes the latent of what binds it, so a
binder that a rewrite introduces needs none. The annotation is indexed by the
phrase, so one program's annotation cannot be read against another.

`infer` draws a fresh variable at each annotated position, generates the
constraints, and takes their least solution: a variable reads exactly when a
chain of demands reaches it from a read. As few arrows and thunks read as the
program allows. A read that would reach a position that must stay pure, such
as a declaration's field, is refused, naming its site. `annotated` names each
annotated position by its site, with the effects it takes, so a program shows
where its reads go.

The effects are a hint. The translation that consumes them carries its own
certificate, so an annotation that misses a read has no translation, and one
that marks too much is correct and slower.
-/

namespace RePPL.Ch.Syntax.Effects

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

/-- A latent per entry of a context. -/
@[reducible] def Refined (carrier : Type) : Ctx → Type
  | [] => Unit
  | ty :: rest => Latent carrier ty × Refined carrier rest

namespace Refined

variable {carrier : Type}

/-- The latent of a variable. -/
def get : {context : Ctx} → {ty : Ty} → Refined carrier context → Var context ty →
    Latent carrier ty
  | _, _, refined, .head => refined.1
  | _, _, refined, .tail boundVar => get refined.2 boundVar

/-- The refined context with `value` at every position. -/
def fill (value : carrier) : (context : Ctx) → Refined carrier context
  | [] => ()
  | ty :: rest => (Latent.fill value ty, fill value rest)

/-- A refined context with each position mapped. -/
def map {image : Type} (function : carrier → image) :
    {context : Ctx} → Refined carrier context → Refined image context
  | [], _ => ()
  | _ :: _, refined => (Latent.map function refined.1, map function refined.2)

end Refined

/-- What a phrase yields: a latent for a value or for a computation's result,
and nothing for an argument tuple. -/
@[reducible] def Out (carrier : Type) : Judgment → Type
  | .val ty => Latent carrier ty
  | .code _ ty => Latent carrier ty
  | .args _ => Unit

/-- The annotation of each constructor: a latent at a `lam`'s argument, at a
recursion's state and its call's thunk, at a fold's state, at the side an
injection leaves, and at a failure's result, beside its children's
annotations. -/
def annotation (carrier : Type) : Phrase.Algebra (fun _ _ _ => Type) where
  var := fun {_} {_} _ => Unit
  unit := fun {_} => Unit
  atomEq := fun {_} _ _ left right => left × right
  indexEq := fun {_} {_} _ _ left right => left × right
  indexArith := fun {_} {_} {_} _ _ _ left right => left × right
  literal := fun {_} {_} _ _ => Unit
  nullary := fun {_} {_} _ => Unit
  pair := fun {_} {_} {_} _ _ left right => left × right
  projectFirst := fun {_} {_} {_} _ child => child
  projectSecond := fun {_} {_} {_} _ child => child
  inl := fun {_} {_} {right} _ child => Latent carrier right × child
  inr := fun {_} {left} {_} _ child => Latent carrier left × child
  valueSumCases := fun {_} {_} {_} {_} _ _ _ scrutinee left right => scrutinee × left × right
  lam := fun {_} {argument} {_} _ body => Latent carrier argument × body
  app := fun {_} {_} {_} _ _ function argument => function × argument
  ite := fun {_} {_} _ _ _ condition left right => condition × left × right
  binary := fun {_} {_} {_} {_} _ _ _ left right => left × right
  unary := fun {_} {_} {_} _ _ child => child
  reduce := fun {_} {_} {_} _ _ _ child => child
  tabulate := fun {_} {_} {_} _ body => body
  tensorIndex := fun {_} {_} {_} _ _ tensor index => tensor × index
  dotGeneral := fun {_} {_} {_} {_} {_} _ _ _ _ _ lhs rhs => lhs × rhs
  scatterAdd := fun {_} {_} {_} {_} _ _ _ _ baseTensor indices updates =>
    baseTensor × indices × updates
  roll := fun {_} {_} {_} {_} _ child => child
  unroll := fun {_} {_} {_} {_} {_} _ _ child => child
  fold := fun {_} {_} {_} {_} {_} {_} _ _ _ algebra tree => algebra × tree
  argsNil := fun {_} => Unit
  argsCons := fun {_} {_} {_} _ _ first rest => first × rest
  ret := fun {_} {_} _ value => value
  prim := fun {_} _ _ arguments => arguments
  lift := fun {_} {_} _ body => body
  bind := fun {_} {_} {_} {_} {_} _ _ source body => source × body
  score := fun {_} _ weight => weight
  sumCases := fun {_} {_} {_} {_} {_} _ _ _ scrutinee left right => scrutinee × left × right
  superpose := fun {_} {_} {_} _ _ body => body
  mem := fun {_} {_} {_} _ _ body => body
  memRec := fun _ _ _ _ _ body => body
  vmap := fun {_} {_} {_} {_} {_} _ _ values body => values × body
  thunk := fun {_} {_} {_} _ body => body
  force := fun {_} {_} {_} _ value => value
  promote := fun {_} {_} _ body => body
  fail := fun {_} {result} => Latent carrier result
  fix := fun {_} {state} {result} _ _ initial body =>
    (Latent carrier state × Latent carrier (.thunk .sfin result)) × initial × body
  rankFix := fun {_} {state} {result} {_} {grade} _ _ _ _ rank initial body =>
    (Latent carrier state × Latent carrier (.thunk grade result)) × rank × initial × body
  foldM := fun {_} {_} {state} {_} _ _ _ initial step rows =>
    Latent carrier state × initial × step × rows
  normalizeTotal := fun {_} {_} _ body => body

/-- The annotation of a phrase: a latent at each position that synthesis cannot
give. -/
@[reducible] def Ann (carrier : Type) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Type :=
  Phrase.walk (annotation carrier) phrase

section Build

variable {carrier : Type} {m : Type → Type} [Monad m]

/-- An annotation drawn position by position, in the walk's order, each draw
told its site. -/
def building (draw : String → (ty : Ty) → m (Latent carrier ty)) :
    Phrase.Algebra (fun _ _ phrase => m (Ann carrier phrase)) where
  var := fun {_} {_} _ => pure ()
  unit := fun {_} => pure ()
  atomEq := fun {_} _ _ left right => do return (← left, ← right)
  indexEq := fun {_} {_} _ _ left right => do return (← left, ← right)
  indexArith := fun {_} {_} {_} _ _ _ left right => do return (← left, ← right)
  literal := fun {_} {_} _ _ => pure ()
  nullary := fun {_} {_} _ => pure ()
  pair := fun {_} {_} {_} _ _ left right => do return (← left, ← right)
  projectFirst := fun {_} {_} {_} _ child => child
  projectSecond := fun {_} {_} {_} _ child => child
  inl := fun {_} {_} {right} _ child => do
    return (← draw "an injection's other side" right, ← child)
  inr := fun {_} {left} {_} _ child => do
    return (← draw "an injection's other side" left, ← child)
  valueSumCases := fun {_} {_} {_} {_} _ _ _ scrutinee left right => do
    return (← scrutinee, ← left, ← right)
  lam := fun {_} {argument} {_} _ body => do
    return (← draw "a function's argument" argument, ← body)
  app := fun {_} {_} {_} _ _ function argument => do return (← function, ← argument)
  ite := fun {_} {_} _ _ _ condition left right => do return (← condition, ← left, ← right)
  binary := fun {_} {_} {_} {_} _ _ _ left right => do return (← left, ← right)
  unary := fun {_} {_} {_} _ _ child => child
  reduce := fun {_} {_} {_} _ _ _ child => child
  tabulate := fun {_} {_} {_} _ body => body
  tensorIndex := fun {_} {_} {_} _ _ tensor index => do return (← tensor, ← index)
  dotGeneral := fun {_} {_} {_} {_} {_} _ _ _ _ _ lhs rhs => do return (← lhs, ← rhs)
  scatterAdd := fun {_} {_} {_} {_} _ _ _ _ baseTensor indices updates => do
    return (← baseTensor, ← indices, ← updates)
  roll := fun {_} {_} {_} {_} _ child => child
  unroll := fun {_} {_} {_} {_} {_} _ _ child => child
  fold := fun {_} {_} {_} {_} {_} {_} _ _ _ algebra tree => do return (← algebra, ← tree)
  argsNil := fun {_} => pure ()
  argsCons := fun {_} {_} {_} _ _ first rest => do return (← first, ← rest)
  ret := fun {_} {_} _ value => value
  prim := fun {_} _ _ arguments => arguments
  lift := fun {_} {_} _ body => body
  bind := fun {_} {_} {_} {_} {_} _ _ source body => do return (← source, ← body)
  score := fun {_} _ weight => weight
  sumCases := fun {_} {_} {_} {_} {_} _ _ _ scrutinee left right => do
    return (← scrutinee, ← left, ← right)
  superpose := fun {_} {_} {_} _ _ body => body
  mem := fun {_} {_} {_} _ _ body => body
  memRec := fun _ _ _ _ _ body => body
  vmap := fun {_} {_} {_} {_} {_} _ _ values body => do return (← values, ← body)
  thunk := fun {_} {_} {_} _ body => body
  force := fun {_} {_} {_} _ value => value
  promote := fun {_} {_} _ body => body
  fail := fun {_} {result} => draw "a failure's result" result
  fix := fun {_} {state} {result} _ _ initial body => do
    return ((← draw "a recursion's state" state, ← draw "a recursion's call" (.thunk .sfin result)),
      ← initial, ← body)
  rankFix := fun {_} {state} {result} {_} {grade} _ _ _ _ rank initial body => do
    return ((← draw "a recursion's state" state, ← draw "a recursion's call" (.thunk grade result)),
      ← rank, ← initial, ← body)
  foldM := fun {_} {_} {state} {_} _ _ _ initial step rows => do
    return (← draw "a fold's state" state, ← initial, ← step, ← rows)
  normalizeTotal := fun {_} {_} _ body => body

/-- An annotation drawn position by position, in the walk's order, each draw
told its site. -/
def Ann.build (draw : String → (ty : Ty) → m (Latent carrier ty)) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : m (Ann carrier phrase) :=
  Phrase.walk (building draw) phrase

end Build

section Typing

variable {carrier : Type} {m : Type → Type} [Monad m]

/-- The rules: a phrase's latent and effect from its children's, under a refined
context and an annotation. A variable is pure. A `lam` or a `thunk` is pure,
and carries its body's effect as its latent. An application's effect joins its
parts' with its function's latent, and its argument flows to the function's
parameter. Branches join. A declaration's fields must be pure. A fold applies
its algebra's arrows to layers of pure fields and pure results, so their
effects join the fold's, and what they return must be pure. Another table,
`mem body`, reads where its body does, and allocating it is pure. A recursion's state and its call's thunk, and a fold's state, are the
annotation's, and what flows into them must lie below it. So are the side an
injection leaves and a failure's result, which no value reaches. -/
def typing (discipline : Discipline carrier m) : Phrase.Algebra (fun context judgment phrase =>
    Refined carrier context → Ann carrier phrase → m (Out carrier judgment × carrier)) where
  var := fun {_} {_} boundVar refined _ => pure (Refined.get refined boundVar, discipline.bottom)
  unit := fun {_} _ _ => pure ((), discipline.bottom)
  atomEq := fun {_} _ _ left right refined ann => do
    let (_, first) ← left refined ann.1
    let (_, second) ← right refined ann.2
    return ((), ← discipline.join first second)
  indexEq := fun {_} {_} _ _ left right refined ann => do
    let (_, first) ← left refined ann.1
    let (_, second) ← right refined ann.2
    return ((), ← discipline.join first second)
  indexArith := fun {_} {_} {_} _ _ _ left right refined ann => do
    let (_, first) ← left refined ann.1
    let (_, second) ← right refined ann.2
    return (Latent.fill discipline.bottom _, ← discipline.join first second)
  literal := fun {_} {_} _ _ _ _ => pure (Latent.fill discipline.bottom _, discipline.bottom)
  nullary := fun {_} {_} _ _ _ => pure (Latent.fill discipline.bottom _, discipline.bottom)
  pair := fun {_} {_} {_} _ _ left right refined ann => do
    let (first, effect) ← left refined ann.1
    let (second, other) ← right refined ann.2
    return ((first, second), ← discipline.join effect other)
  projectFirst := fun {_} {_} {_} _ child refined ann => do
    let (latent, effect) ← child refined ann
    return (latent.1, effect)
  projectSecond := fun {_} {_} {_} _ child refined ann => do
    let (latent, effect) ← child refined ann
    return (latent.2, effect)
  inl := fun {_} {_} {_} _ child refined ann => do
    let (latent, effect) ← child refined ann.2
    return ((latent, ann.1), effect)
  inr := fun {_} {_} {_} _ child refined ann => do
    let (latent, effect) ← child refined ann.2
    return ((ann.1, latent), effect)
  valueSumCases := fun {_} {_} {_} {_} _ _ _ scrutinee left right refined ann => do
    let (sides, effect) ← scrutinee refined ann.1
    let (first, firstEffect) ← left (sides.1, refined) ann.2.1
    let (second, secondEffect) ← right (sides.2, refined) ann.2.2
    let latent ← Latent.bound discipline "a value case split's branches" true first second
    return (latent, ← discipline.join effect (← discipline.join firstEffect secondEffect))
  lam := fun {_} {_} {_} _ body refined ann => do
    let (result, effect) ← body (ann.1, refined) ann.2
    return ((effect, ann.1, result), discipline.bottom)
  app := fun {_} {_} {_} _ _ function argument refined ann => do
    let (arrow, effect) ← function refined ann.1
    let (given, other) ← argument refined ann.2
    Latent.flow discipline "an application's argument" given arrow.2.1
    return (arrow.2.2, ← discipline.join effect (← discipline.join other arrow.1))
  ite := fun {_} {_} _ _ _ condition left right refined ann => do
    let (_, effect) ← condition refined ann.1
    let (first, firstEffect) ← left refined ann.2.1
    let (second, secondEffect) ← right refined ann.2.2
    let latent ← Latent.bound discipline "a conditional's branches" true first second
    return (latent, ← discipline.join effect (← discipline.join firstEffect secondEffect))
  binary := fun {_} {_} {_} {_} _ _ _ left right refined ann => do
    let (_, first) ← left refined ann.1
    let (_, second) ← right refined ann.2
    return (Latent.fill discipline.bottom _, ← discipline.join first second)
  unary := fun {_} {_} {_} _ _ child refined ann => do
    let (_, effect) ← child refined ann
    return (Latent.fill discipline.bottom _, effect)
  reduce := fun {_} {_} {_} _ _ _ child refined ann => child refined ann
  tabulate := fun {_} {_} {_} _ body refined ann => body ((), refined) ann
  tensorIndex := fun {_} {_} {_} _ _ tensor index refined ann => do
    let (latent, effect) ← tensor refined ann.1
    let (_, other) ← index refined ann.2
    return (latent, ← discipline.join effect other)
  dotGeneral := fun {_} {_} {_} {_} {_} _ _ _ _ _ lhs rhs refined ann => do
    let (_, first) ← lhs refined ann.1
    let (_, second) ← rhs refined ann.2
    return (Latent.fill discipline.bottom _, ← discipline.join first second)
  scatterAdd := fun {_} {_} {_} {_} _ _ _ _ baseTensor indices updates refined ann => do
    let (_, first) ← baseTensor refined ann.1
    let (_, second) ← indices refined ann.2.1
    let (_, third) ← updates refined ann.2.2
    return (Latent.fill discipline.bottom _,
      ← discipline.join first (← discipline.join second third))
  roll := fun {_} {_} {_} {_} _ child refined ann => do
    let (latent, effect) ← child refined ann
    Latent.requirePure discipline "a declaration's field" latent
    return ((), effect)
  unroll := fun {_} {_} {_} {_} {_} _ _ child refined ann => do
    let (_, effect) ← child refined ann
    return (Latent.fill discipline.bottom _, effect)
  fold := fun {_} {_} {_} {_} {_} {_} _ _ _ algebra tree refined ann => do
    let (latent, effect) ← algebra refined ann.1
    Latent.flow discipline "a fold's algebra" latent (Latent.heading discipline.bottom latent)
    let (_, other) ← tree refined ann.2
    let applied ← (Latent.heads latent).foldlM discipline.join discipline.bottom
    return (Latent.fill discipline.bottom _, ← discipline.join effect (← discipline.join other applied))
  argsNil := fun {_} _ _ => pure ((), discipline.bottom)
  argsCons := fun {_} {_} {_} _ _ first rest refined ann => do
    let (_, effect) ← first refined ann.1
    let (_, other) ← rest refined ann.2
    return ((), ← discipline.join effect other)
  ret := fun {_} {_} _ value refined ann => value refined ann
  prim := fun {_} _ _ arguments refined ann => do
    let (_, effect) ← arguments refined ann
    return (Latent.fill discipline.bottom _, effect)
  lift := fun {_} {_} _ body refined ann => body refined ann
  bind := fun {_} {_} {_} {_} {_} _ _ source body refined ann => do
    let (bound, effect) ← source refined ann.1
    let (result, other) ← body (bound, refined) ann.2
    return (result, ← discipline.join effect other)
  score := fun {_} _ weight refined ann => do
    let (_, effect) ← weight refined ann
    return ((), effect)
  sumCases := fun {_} {_} {_} {_} {_} _ _ _ scrutinee left right refined ann => do
    let (sides, effect) ← scrutinee refined ann.1
    let (first, firstEffect) ← left (sides.1, refined) ann.2.1
    let (second, secondEffect) ← right (sides.2, refined) ann.2.2
    let latent ← Latent.bound discipline "a case split's branches" true first second
    return (latent, ← discipline.join effect (← discipline.join firstEffect secondEffect))
  superpose := fun {_} {_} {_} _ _ body refined ann =>
    body (Latent.fill discipline.bottom _, refined) ann
  mem := fun {_} {_} {_} _ _ body refined ann => do
    let (result, effect) ← body (Latent.fill discipline.bottom _, refined) ann
    return ((effect, Latent.fill discipline.bottom _, result), discipline.bottom)
  memRec := fun _ _ _ _ _ body refined ann => do
    let (result, effect) ← body
      (Latent.fill discipline.bottom _, Latent.fill discipline.bottom _, refined) ann
    return ((effect, Latent.fill discipline.bottom _, result), discipline.bottom)
  vmap := fun {_} {_} {_} {_} {_} _ _ values body refined ann => do
    let (lanes, effect) ← values refined ann.1
    let (result, other) ← body (lanes, refined) ann.2
    return (result, ← discipline.join effect other)
  thunk := fun {_} {_} {_} _ body refined ann => do
    let (result, effect) ← body refined ann
    return ((effect, result), discipline.bottom)
  force := fun {_} {_} {_} _ value refined ann => do
    let (latent, effect) ← value refined ann
    return (latent.2, ← discipline.join effect latent.1)
  promote := fun {_} {_} _ body refined ann => body refined ann
  fail := fun {_} {_} _ ann => pure (ann, discipline.bottom)
  fix := fun {_} {_} {_} _ _ initial body refined ann => do
    let (state, call) := ann.1
    let (start, effect) ← initial refined ann.2.1
    Latent.flow discipline "a recursion's initial state" start state
    let (result, other) ← body (state, (discipline.bottom, state, call), refined) ann.2.2
    Latent.flow discipline "a recursion's result" result call.2
    discipline.below "a recursion's effect" other call.1
    return (call.2, ← discipline.join effect other)
  rankFix := fun {_} {_} {_} {_} {_} _ _ _ _ rank initial body refined ann => do
    let (state, call) := ann.1
    let (_, rankEffect) ← rank (state, ()) ann.2.1
    discipline.below "a ranked recursion's rank" rankEffect discipline.bottom
    let (start, effect) ← initial refined ann.2.2.1
    Latent.flow discipline "a recursion's initial state" start state
    let (result, other) ←
      body (state, (discipline.bottom, state, (call.1, ((), call.2))), refined) ann.2.2.2
    Latent.flow discipline "a recursion's result" result call.2
    discipline.below "a recursion's effect" other call.1
    return (call.2, ← discipline.join effect other)
  foldM := fun {_} {_} {_} {_} _ _ _ initial step rows refined ann => do
    let (start, effect) ← initial refined ann.2.1
    Latent.flow discipline "a fold's initial state" start ann.1
    let (next, other) ← step (Latent.fill discipline.bottom _, ann.1, refined) ann.2.2.1
    Latent.flow discipline "a fold's step" next ann.1
    let (_, rowsEffect) ← rows refined ann.2.2.2
    return (ann.1, ← discipline.join effect (← discipline.join other rowsEffect))
  normalizeTotal := fun {_} {_} _ body refined ann => do
    let (result, effect) ← body refined ann
    return (((effect, result), Latent.fill discipline.bottom _), effect)

end Typing

/-- A phrase's latent and effect under a refined context and an annotation, or
the site where a read meets a position that must be pure. -/
def synth {context : Ctx} {judgment : Judgment} (refined : Refined Effect context)
    (phrase : Phrase context judgment) (ann : Ann Effect phrase) :
    Except String (Out Effect judgment × Effect) :=
  Phrase.walk (typing Effect.discipline) phrase refined ann

/-- Constraints over effect variables. Variable zero is pure and variable one
reads. `below` holds the demands that one variable lie below another, and
`pinned` the variables that must stay pure, with their sites. -/
structure Constraints where
  next : Nat := 2
  below : List (Nat × Nat) := []
  pinned : List (Nat × String) := []

namespace Constraints

/-- A fresh variable. -/
def fresh : StateM Constraints Nat :=
  modifyGet fun constraints => (constraints.next, { constraints with next := constraints.next + 1 })

/-- A demand that `lower` lie below `upper`. -/
def demand (lower upper : Nat) : StateM Constraints Unit :=
  modify fun constraints => { constraints with below := (lower, upper) :: constraints.below }

/-- Effects as variables: a join or a meet is a fresh variable above or below
both, and a demand below the pure variable is recorded with its site. -/
def discipline : Discipline Nat (StateM Constraints) where
  bottom := 0
  join left right :=
    if left == 0 || left == right then pure right
    else if right == 0 then pure left
    else if left == 1 || right == 1 then pure 1
    else do
      let joined ← fresh
      demand left joined
      demand right joined
      return joined
  meet left right :=
    if left == 0 || right == 0 then pure 0
    else if left == right || right == 1 then pure left
    else if left == 1 then pure right
    else do
      let met ← fresh
      demand met left
      demand met right
      return met
  below site lower upper :=
    if lower == 0 || lower == upper || upper == 1 then pure ()
    else if upper == 0 then
      modify fun constraints => { constraints with pinned := (lower, site) :: constraints.pinned }
    else demand lower upper

/-- The least solution, as the set of variables that read: those a chain of
demands reaches from variable one. Each pass follows every demand once, and
the set grows until no demand adds to it. -/
def reads (constraints : Constraints) : Nat :=
  go constraints.next 2
where
  go : Nat → Nat → Nat
    | 0, found => found
    | fuel + 1, found =>
        let next := constraints.below.foldl (fun found demand =>
          if found.testBit demand.1 then found ||| (1 <<< demand.2) else found) found
        if next == found then found else go fuel next

end Constraints

/-- The least solution of a phrase's constraints, as the effect it gives each
variable, or the site where a read must meet a position that stays pure. The
annotation's variables are numbered from two, in the walk's order. -/
def solve {context : Ctx} {judgment : Judgment} (refined : Refined Effect context)
    (phrase : Phrase context judgment) : Except String (Nat → Effect) :=
  let template : Refined Nat context :=
    Refined.map (fun effect => match effect with | .pure => 0 | .reads => 1) refined
  let (ann, start) := Id.run ((Ann.build (fun _ => Latent.draw Constraints.fresh) phrase).run {})
  let (_, constraints) :=
    Id.run ((Phrase.walk (typing Constraints.discipline) phrase template ann).run start)
  let reads := constraints.reads
  match constraints.pinned.find? (fun demand => reads.testBit demand.1) with
  | some (_, site) => .error s!"a read reaches {site}, which must be pure"
  | none => .ok fun position => if reads.testBit position then .reads else .pure

/-- The least annotation of a phrase under a refined context, with as few
arrows and thunks reading as the phrase allows, or the site where a read must
meet a position that stays pure. -/
def infer {context : Ctx} {judgment : Judgment} (refined : Refined Effect context)
    (phrase : Phrase context judgment) : Except String (Ann Effect phrase) := do
  let solved ← solve refined phrase
  return Id.run ((Ann.build (fun _ ty => Latent.map solved <$> Latent.draw Constraints.fresh ty)
    phrase).run' {})

/-- Each annotated position of a phrase in the walk's order, named by its site,
with the effects the least annotation gives its arrows and thunks. -/
def annotated {context : Ctx} {judgment : Judgment} (refined : Refined Effect context)
    (phrase : Phrase context judgment) : Except String (List (String × List Effect)) := do
  let solved ← solve refined phrase
  let record (site : String) (ty : Ty) : StateM (Nat × List (String × List Effect)) (Latent Nat ty) :=
    do
      let first := (← get).1
      let latent ← Latent.draw (modifyGet fun (next, sites) => (next, (next + 1, sites))) ty
      modify fun (next, sites) =>
        (next, sites ++ [(site, (List.range' first (next - first)).map solved)])
      return latent
  return (Id.run ((Ann.build record phrase).run (2, []))).2.2

end RePPL.Ch.Syntax.Effects
