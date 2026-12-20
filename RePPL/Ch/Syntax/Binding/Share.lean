module

public import RePPL.Ch.Syntax.Binding.Hold
public import RePPL.Ch.Syntax.Binding.PartialRenaming

@[expose] public section

/-! # Binding a closed value once

A value that mentions no variable can be written once and named wherever it
stood. `marked value` is how a writer says a value is one to name: the identity
applied to it, which evaluates as the value. `markedValues` lists the marked
values of a phrase that are closed, each as often as it is written, and
`repeated?` picks the largest one written at least twice.

`bound? held phrase` is the phrase over one more variable in which that
variable stands where `marked held` stood. Its candidate is substitution's own
walk with an application's field changed to answer the new variable, kept only
where decidable equality confirms that putting `marked held` back for the
variable gives the phrase. So the equation is checked at each use and no case
of the walk carries a proof, as in `Hold`. The largest value goes first because
a value written inside another stops being closed once it is named. -/

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Binding.Share

open Core

/-- A closed value and its type. -/
structure Closed where
  ty : Type.Ty
  value : Val [] ty

namespace Closed

/-- The value in any context. -/
def phrase (closed : Closed) {context : Ctx} : Val context closed.ty :=
  closed.value.rename (fun boundVar => nomatch boundVar)

/-- Whether two closed values are one value at one type. -/
def same (left right : Closed) : Bool :=
  match Phrase.decEqH left.value right.value with
  | isTrue _ => true
  | isFalse _ => false

end Closed

/-- A value marked as one to name: the identity applied to it. -/
def marked {context : Ctx} {ty : Type.Ty} (value : Val context ty) : Val context ty :=
  .app (.lam (.var .head)) value

/-- Whether a function is the identity as `marked` writes it. -/
def identity? {context : Ctx} {argument result : Type.Ty}
    (function : Val context (.arrow argument result)) : Bool :=
  match Phrase.decEqH (Phrase.lam (Phrase.var Var.head) : Val context (.arrow result result))
      function with
  | isTrue _ => true
  | isFalse _ => false

/-- The marked closed values of a phrase, each as often as it is written, a
value before the values written inside it. -/
def markedAlgebra : Phrase.Algebra (fun _ _ _ => List Closed) where
  var := fun {_} {_} _ => []
  unit := fun {_} => []
  atomEq := fun {_} _ _ left right => left ++ right
  indexEq := fun {_} {_} _ _ left right => left ++ right
  indexArith := fun {_} {_} {_} _ _ _ left right => left ++ right
  literal := fun {_} {_} _ _ => []
  pair := fun {_} {_} {_} _ _ left right => left ++ right
  projectFirst := fun {_} {_} {_} _ child => child
  projectSecond := fun {_} {_} {_} _ child => child
  inl := fun {_} {_} {_} _ child => child
  inr := fun {_} {_} {_} _ child => child
  valueSumCases := fun {_} {_} {_} {_} _ _ _ scrutinee left right => scrutinee ++ left ++ right
  lam := fun {_} {_} {_} _ body => body
  app := fun {_} {argumentTy} {_} function argument left right =>
    if identity? function then
      match PartialRenaming.renameOption argument (target := []) (fun {_} _ => none) with
      | some value => ⟨argumentTy, value⟩ :: right
      | none => right
    else left ++ right
  ite := fun {_} {_} _ _ _ scrutinee left right => scrutinee ++ left ++ right
  nullary := fun {_} {_} _ => []
  unary := fun {_} {_} {_} _ _ child => child
  binary := fun {_} {_} {_} {_} _ _ _ left right => left ++ right
  reduce := fun {_} {_} {_} _ _ _ tensor => tensor
  tabulate := fun {_} {_} {_} _ child => child
  tensorIndex := fun {_} {_} {_} _ _ left right => left ++ right
  dotGeneral := fun {_} {_} {_} {_} {_} _ _ _ _ _ left right => left ++ right
  scatterAdd := fun {_} {_} {_} {_} _ _ _ _ baseTensor indices updates =>
    baseTensor ++ indices ++ updates
  roll := fun {_} {_} {_} {_} _ child => child
  unroll := fun {_} {_} {_} {_} {_} _ _ child => child
  fold := fun {_} {_} {_} {_} {_} {_} _ _ _ algebra tree => algebra ++ tree
  argsNil := fun {_} => []
  argsCons := fun {_} {_} {_} _ _ left right => left ++ right
  ret := fun {_} {_} _ value => value
  prim := fun {_} _ _ arguments => arguments
  lift := fun {_} {_} _ body => body
  bind := fun {_} {_} {_} {_} {_} _ _ source body => source ++ body
  score := fun {_} _ weight => weight
  sumCases := fun {_} {_} {_} {_} {_} _ _ _ scrutinee left right => scrutinee ++ left ++ right
  superpose := fun {_} {_} {_} _ _ body => body
  mem := fun {_} {_} {_} _ _ body => body
  memRec := fun _ _ _ _ rank body => rank ++ body
  vmap := fun {_} {_} {_} {_} {_} _ _ values body => values ++ body
  thunk := fun {_} {_} {_} _ body => body
  force := fun {_} {_} {_} _ value => value
  promote := fun {_} {_} _ body => body
  fail := fun {_} {_} => []
  fix := fun {_} {_} {_} _ _ initial body => initial ++ body
  rankFix := fun {_} {_} {_} {_} {_} _ _ _ _ rank initial body => rank ++ initial ++ body
  foldM := fun {_} {_} {_} {_} _ _ _ initial step rows => initial ++ step ++ rows
  normalizeTotal := fun {_} {_} _ body => body

/-- The marked closed values a phrase writes. -/
def markedValues {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    List Closed :=
  Phrase.walk markedAlgebra phrase

/-- One more writing of a value among the values counted so far. -/
def counted (value : Closed) : List (Closed × Nat) → List (Closed × Nat)
  | [] => [(value, 1)]
  | (held, count) :: rest =>
      if held.same value then (held, count + 1) :: rest else (held, count) :: counted value rest

/-- Each distinct value with the number of times it is written. -/
def counts (values : List Closed) : List (Closed × Nat) :=
  values.foldl (fun sofar value => counted value sofar) []

/-- The largest value written at least twice. -/
def repeated? (values : List Closed) : Option Closed :=
  (counts values).foldl
    (fun best entry =>
      if entry.2 < 2 then best
      else
        match best with
        | none => some entry.1
        | some held => if held.value.size < entry.1.value.size then some entry.1 else some held)
    none

/-- Substitution's walk, except that `marked held` answers the variable
`outer` places from the oldest end of its context. -/
def abstractAlgebra (held : Closed) (outer : Nat) :
    Phrase.Algebra (fun source judgment _ =>
      {target : Ctx} → Substitution source target → Phrase target judgment) :=
  { Phrase.substAlgebra with
    app := fun {context} {_} {result} function argument left right {_} substitution =>
      if identity? function then
        match Phrase.decEqH (held.phrase (context := context)) argument with
        | isTrue _ =>
            match Hold.varAt? context (context.length - 1 - outer) result with
            | some bound => substitution bound
            | none => .app (left substitution) (right substitution)
        | isFalse _ => .app (left substitution) (right substitution)
      else .app (left substitution) (right substitution) }

/-- The phrase over one more variable in which that variable stands where
`marked held` stood. It is a candidate: `bound?` checks it. -/
def abstract (held : Closed) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Phrase (held.ty :: context) judgment :=
  Phrase.walk (abstractAlgebra held context.length) (phrase.weaken held.ty) Substitution.id

/-- The phrase over one more variable for `marked held`, where the candidate
restores the phrase it came from. -/
def bound? (held : Closed) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    Option {body : Phrase (held.ty :: context) judgment //
      body.instantiate (marked held.phrase) = phrase} :=
  if restores : (abstract held phrase).instantiate (marked held.phrase) = phrase then
    some ⟨abstract held phrase, restores⟩
  else none

end RePPL.Ch.Syntax.Binding.Share
