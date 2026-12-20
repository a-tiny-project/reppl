module

public import RePPL.Ch.Syntax.Binding.Substitution
public import RePPL.Ch.Syntax.Walk.PhraseEq

@[expose] public section

/-! # Holding literals outside a phrase

A phrase that holds literals is a phrase over more variables, read at those
literals. `Held phrase` is such a reading: the literals taken out, a body over
one variable for each beside the phrase's own context, and the equation that
substituting the literals back gives the phrase. It is the inverse of a
substitution, so the meaning of the body at the literals is the meaning of the
phrase by the substitution theorem.

`Held.push` takes one more literal out. Its candidate body is substitution's
own walk with the literal's field changed to answer the new variable, and it
is kept only where decidable equality confirms that instantiating it gives the
body it came from. So the equation is checked at each use and no case of the
walk carries a proof. Which literals to take out is the caller's policy:
`Phrase.tensorLiterals` lists the tensor literals a phrase can give up, and
`Phrase.writtenLiterals` every one it writes.

`Held.packed` is the body in one variable, a pair: the held literals as one
value of `tuple` and the phrase's own variables as another (`unpack`). It is
the form a program of one argument takes, and the pair's two components are
what a runtime can bind apart: the first once, the second at each call. -/

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Binding.Hold

open Core

/-- A closed literal: its type, its form and its value. -/
structure Literal where
  ty : Type.Ty
  form : LiteralForm .top ty
  value : form.Carrier

namespace Literal

/-- The literal as a value in any context. -/
def phrase (literal : Literal) {context : Ctx} : Val context literal.ty :=
  .literal literal.form literal.value

/-- A tensor literal, and nothing for a scalar one. -/
def tensor? : {ty : Type.Ty} → (form : LiteralForm .top ty) → form.Carrier → List Literal
  | _, .tensor shape element, value => [⟨_, .tensor shape element, value⟩]
  | _, _, _ => []

end Literal

/-- The types of the variables that stand for held literals. -/
def types (literals : List Literal) : Ctx := literals.map (·.ty)

/-- Put each held literal back for its variable. -/
def close : (literals : List Literal) → {context : Ctx} →
    Substitution (types literals ++ context) context
  | [], _ => Substitution.id
  | literal :: rest, _ => Substitution.comp (Substitution.single literal.phrase) (close rest)

/-- The variable at a place counted from the newest, where it has the type
asked for. -/
def varAt? : (context : Ctx) → Nat → (ty : Type.Ty) → Option (Var context ty)
  | [], _, _ => none
  | head :: _, 0, ty => if same : head = ty then some (same ▸ Var.head) else none
  | _ :: rest, place + 1, ty => (varAt? rest place ty).map Var.tail

/-- Substitution's walk, except that a literal equal to `held` answers the
variable `outer` places from the oldest end of its context. -/
def abstractAlgebra (held : Literal) (outer : Nat) :
    Phrase.Algebra (fun source judgment _ =>
      {target : Ctx} → Substitution source target → Phrase target judgment) :=
  { Phrase.substAlgebra with
    literal := fun {context} {ty} form value {_} substitution =>
      match Phrase.decEqH (held.phrase (context := context)) (Phrase.literal form value) with
      | isTrue _ =>
          match varAt? context (context.length - 1 - outer) ty with
          | some bound => substitution bound
          | none => .literal form value
      | isFalse _ => .literal form value }

/-- The phrase over one more variable in which that variable stands where
`held` stood. It is a candidate: `Held.push` checks it. -/
def abstract (held : Literal) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Phrase (held.ty :: context) judgment :=
  Phrase.walk (abstractAlgebra held context.length) (phrase.weaken held.ty) Substitution.id

/-- A phrase read as a body over variables for the literals taken out of it.
The newest variable is the literal taken out last. -/
structure Held {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) where
  literals : List Literal
  body : Phrase (types literals ++ context) judgment
  restores : body.subst (close literals) = phrase

namespace Held

variable {context : Ctx} {judgment : Judgment} {phrase : Phrase context judgment}

/-- The phrase itself, with nothing taken out. -/
def whole (phrase : Phrase context judgment) : Held phrase :=
  ⟨[], phrase, phrase.subst_id⟩

/-- Take one more literal out, where the candidate body restores the body it
came from. -/
def push (held : Held phrase) (literal : Literal) : Option (Held phrase) :=
  if restores : (abstract literal held.body).instantiate literal.phrase = held.body then
    some
      { literals := literal :: held.literals
        body := abstract literal held.body
        restores :=
          ((abstract literal held.body).subst_comp (Substitution.single literal.phrase)
              (close held.literals)).symm.trans
            ((congrArg (fun body => body.subst (close held.literals)) restores).trans
              held.restores) }
  else none

end Held

/-- A context as one type: its variables' types, paired from the newest. -/
def tuple : Ctx → Type.Ty
  | [] => .unit
  | ty :: rest => .product ty (tuple rest)

/-- Read each variable of a context as a component of one value. -/
def unpackAt : (context : Ctx) → {target : Ctx} → Val target (tuple context) →
    {ty : Type.Ty} → Var context ty → Val target ty
  | _ :: _, _, whole, _, .head => .projectFirst whole
  | _ :: rest, _, whole, _, .tail boundVar => unpackAt rest (.projectSecond whole) boundVar

/-- Read each variable of an appended context as a component of one value at
the front and by `rest` at the back. -/
def unpackAppend : (front : Ctx) → {back target : Ctx} → Val target (tuple front) →
    Substitution back target → Substitution (front ++ back) target
  | [], _, _, _, rest, _, boundVar => rest boundVar
  | _ :: _, _, _, whole, _, _, .head => .projectFirst whole
  | _ :: front, _, _, whole, rest, _, .tail boundVar =>
      unpackAppend front (.projectSecond whole) rest boundVar

/-- Read each variable of an appended context from the one variable that holds
the front as its first component and the back as its second. -/
def unpack (front back : Ctx) :
    Substitution (front ++ back) [.product (tuple front) (tuple back)] :=
  unpackAppend front (.projectFirst (.var .head)) (unpackAt back (.projectSecond (.var .head)))

/-- The body in one variable: a pair of the held literals and the phrase's own
variables. The pair is read only through its two projections. -/
def Held.packed {context : Ctx} {judgment : Judgment} {phrase : Phrase context judgment}
    (held : Held phrase) :
    Phrase [.product (tuple (types held.literals)) (tuple context)] judgment :=
  held.body.subst (unpack _ _)

/-- The tensor literals of a phrase, in the order they are written. A memo's
rank is closed over its key alone, so no variable of the body reaches a literal
in it: `ranks` says whether to list those. -/
def tensorLiteralsAlgebra (ranks : Bool) : Phrase.Algebra (fun _ _ _ => List Literal) where
  var := fun {_} {_} _ => []
  unit := fun {_} => []
  atomEq := fun {_} _ _ left right => left ++ right
  indexEq := fun {_} {_} _ _ left right => left ++ right
  indexArith := fun {_} {_} {_} _ _ _ left right => left ++ right
  literal := fun {_} {_} form value => Literal.tensor? form value
  pair := fun {_} {_} {_} _ _ left right => left ++ right
  projectFirst := fun {_} {_} {_} _ child => child
  projectSecond := fun {_} {_} {_} _ child => child
  inl := fun {_} {_} {_} _ child => child
  inr := fun {_} {_} {_} _ child => child
  valueSumCases := fun {_} {_} {_} {_} _ _ _ scrutinee left right => scrutinee ++ left ++ right
  lam := fun {_} {_} {_} _ body => body
  app := fun {_} {_} {_} _ _ left right => left ++ right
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
  memRec := fun _ _ _ _ rank body => if ranks then rank ++ body else body
  vmap := fun {_} {_} {_} {_} {_} _ _ values body => values ++ body
  thunk := fun {_} {_} {_} _ body => body
  force := fun {_} {_} {_} _ value => value
  promote := fun {_} {_} _ body => body
  fail := fun {_} {_} => []
  fix := fun {_} {_} {_} _ _ initial body => initial ++ body
  rankFix := fun {_} {_} {_} {_} {_} _ _ _ _ rank initial body =>
    if ranks then rank ++ initial ++ body else initial ++ body
  foldM := fun {_} {_} {_} {_} _ _ _ initial step rows => initial ++ step ++ rows
  normalizeTotal := fun {_} {_} _ body => body

/-- The tensor literals a phrase can give up: all but those in a memo's rank. -/
def _root_.RePPL.Ch.Syntax.Core.Phrase.tensorLiterals {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : List Literal :=
  Phrase.walk (tensorLiteralsAlgebra false) phrase

/-- Every tensor literal a phrase writes. -/
def _root_.RePPL.Ch.Syntax.Core.Phrase.writtenLiterals {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : List Literal :=
  Phrase.walk (tensorLiteralsAlgebra true) phrase

end RePPL.Ch.Syntax.Binding.Hold
