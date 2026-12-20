module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Ch.Syntax.Binding.PartialRenaming
public import RePPL.Ch.Syntax.Walk.Same
public meta import RePPL.Ch.Syntax.Walk.Step

@[expose] public section

/-! # Reading a call's arguments off its expansion

A call reaches a classifier as its callee's body with the arguments
substituted. `instance?` walks a callee and such a term together and
returns the arguments: the substitution of the callee's parameters that the
term would be the image of.

The walk is a guess, and nothing here is proved of it. It compares
constructors and constants and does not compare the types they hide, and it
refuses a literal, whose payload it cannot compare. Whoever uses an answer
rebuilds the call from it and checks that the rebuilt call is the term.

A parameter the callee names more than once is bound at one occurrence, and
the others must match it under the same walk (`same`). A parameter named once
is compared with nothing, so its argument may hold a literal.
-/

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Walk.Instance

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Binding.PartialRenaming Ch.Syntax.Walk.Step Ch.Syntax.Type

/-- A variable's distance from the head of its context. -/
def depth {context : Ctx} {ty : Ty} : Var context ty → Nat
  | .head => 0
  | .tail boundVar => depth boundVar + 1

/-- What a walk knows beneath the binders it has passed: which pattern
variables are those binders and which are parameters, and how a term's
variable reads below the binders. -/
structure Walk (parameters target pattern term : Ctx) where
  place : {ty : Ty} → Var pattern ty → Nat ⊕ Var parameters ty
  lower : PartialRenaming term target

/-- Pass one binder on each side. -/
def Walk.under {parameters target pattern term : Ctx} (walk : Walk parameters target pattern term)
    (bound other : Ty) : Walk parameters target (bound :: pattern) (other :: term) where
  place := fun boundVar =>
    match boundVar with
    | .head => .inl 0
    | .tail boundVar => (walk.place boundVar).map (· + 1) id
  lower := fun boundVar =>
    match boundVar with
    | .head => none
    | .tail boundVar => walk.lower boundVar

/-- A parameter's occurrence, with the term found there. -/
abbrev Found (parameters target : Ctx) : Type :=
  List ((ty : Ty) × Var parameters ty × Val target ty)

/-- A term as a value of a given type, where it is one. -/
def asValue? {context : Ctx} (ty : Ty) :
    {judgment : Judgment} → Phrase context judgment → Option (Val context ty)
  | .val other, phrase => if same : other = ty then some (same ▸ phrase) else none
  | .code _ _, _ => none
  | .args _, _ => none

def matchAtAlgebra :
    Phrase.Algebra (fun pattern _ _ =>
      {parameters target term : Ctx} →
        {other : Judgment} →
        Phrase term other →
        Walk parameters target pattern term →
        Found parameters target →
        Option (Found parameters target)) where
  var := fun {_} {ty} boundVar {_} {_} {_} {_} term walk found =>
    match walk.place boundVar with
    | .inl binder =>
        match term with
        | .var other => if depth other = binder then some found else none
        | _ => none
    | .inr parameter =>
        do
          let value ← asValue? ty term
          let lowered ← renameOption value walk.lower
          some (⟨ty, parameter, lowered⟩ :: found)
  unit := fun {_} {_} {_} {_} {_} term _ found =>
    match term with
    | .unit => some found
    | _ => none
  atomEq := fun {_} _ _ left right {_} {_} {_} {_} term walk found =>
    match term with
    | .atomEq left' right' => left left' walk found >>= right right' walk
    | _ => none
  indexEq := fun {_} {_} _ _ left right {_} {_} {_} {_} term walk found =>
    match term with
    | .indexEq left' right' => left left' walk found >>= right right' walk
    | _ => none
  indexArith := fun {_} {_} {_} op _ _ left right {_} {_} {_} {_} term walk found =>
    match term with
    | .indexArith op' left' right' =>
        if op = op' then left left' walk found >>= right right' walk else none
    | _ => none
  literal := fun {_} {ty} form value {_} {_} {termContext} {_} term _ found => do
    let other ← asValue? ty term
    if Same.sameFold (.literal form value : Val termContext ty) other then some found else none
  pair := fun {_} {_} {_} _ _ left right {_} {_} {_} {_} term walk found =>
    match term with
    | .pair left' right' => left left' walk found >>= right right' walk
    | _ => none
  projectFirst := fun {_} {_} {_} _ child {_} {_} {_} {_} term walk found =>
    match term with
    | .projectFirst child' => child child' walk found
    | _ => none
  projectSecond := fun {_} {_} {_} _ child {_} {_} {_} {_} term walk found =>
    match term with
    | .projectSecond child' => child child' walk found
    | _ => none
  inl := fun {_} {_} {_} _ child {_} {_} {_} {_} term walk found =>
    match term with
    | .inl child' => child child' walk found
    | _ => none
  inr := fun {_} {_} {_} _ child {_} {_} {_} {_} term walk found =>
    match term with
    | .inr child' => child child' walk found
    | _ => none
  valueSumCases := fun {_} {_} {_} {_} _ _ _ scrutinee left right {_} {_} {_} {_} term walk found =>
    match term with
    | .valueSumCases scrutinee' left' right' =>
        scrutinee scrutinee' walk found >>=
          left left' (walk.under _ _) >>=
          right right' (walk.under _ _)
    | _ => none
  lam := fun {_} {_} {_} _ body {_} {_} {_} {_} term walk found =>
    match term with
    | .lam body' => body body' (walk.under _ _) found
    | _ => none
  app := fun {_} {_} {_} _ _ function argument {_} {_} {_} {_} term walk found =>
    match term with
    | .app function' argument' => function function' walk found >>= argument argument' walk
    | _ => none
  ite := fun {_} {_} _ _ _ condition left right {_} {_} {_} {_} term walk found =>
    match term with
    | .ite condition' left' right' =>
        condition condition' walk found >>= left left' walk >>= right right' walk
    | _ => none
  nullary := fun {_} {_} op {_} {_} {_} {_} term _ found =>
    match term with
    | .nullary op' => if op.ctorIdx = op'.ctorIdx then some found else none
    | _ => none
  unary := fun {_} {_} {_} op _ child {_} {_} {_} {_} term walk found =>
    match term with
    | .unary op' child' => if op.ctorIdx = op'.ctorIdx then child child' walk found else none
    | _ => none
  binary := fun {_} {_} {_} {_} op _ _ left right {_} {_} {_} {_} term walk found =>
    match term with
    | .binary op' left' right' =>
        if op.ctorIdx = op'.ctorIdx then left left' walk found >>= right right' walk else none
    | _ => none
  reduce := fun {_} {_} {_} op numeric _ child {_} {_} {_} {_} term walk found =>
    match term with
    | .reduce op' numeric' child' =>
        if op = op' ∧ numeric.ctorIdx = numeric'.ctorIdx then child child' walk found else none
    | _ => none
  tabulate := fun {_} {_} {_} _ body {_} {_} {_} {_} term walk found =>
    match term with
    | .tabulate body' => body body' (walk.under _ _) found
    | _ => none
  tensorIndex := fun {_} {_} {_} _ _ tensor index {_} {_} {_} {_} term walk found =>
    match term with
    | .tensorIndex tensor' index' => tensor tensor' walk found >>= index index' walk
    | _ => none
  dotGeneral := fun {_} {_} {_} {_} {_} spec numeric _ _ _ lhs rhs {_} {_} {_} {_} term walk found =>
    match term with
    | .dotGeneral spec' numeric' _ lhs' rhs' =>
        if spec = spec' ∧ numeric.ctorIdx = numeric'.ctorIdx then
          lhs lhs' walk found >>= rhs rhs' walk
        else none
    | _ => none
  scatterAdd := fun {_} {_} {_} {_} numeric _ _ _ baseTensor indices updates {_} {_} {_} {_} term walk found =>
    match term with
    | .scatterAdd numeric' baseTensor' indices' updates' =>
        if numeric.ctorIdx = numeric'.ctorIdx then
          baseTensor baseTensor' walk found >>= indices indices' walk >>= updates updates' walk
        else none
    | _ => none
  roll := fun {_} {_} {_} {_} _ child {_} {_} {_} {_} term walk found =>
    match term with
    | .roll otherChild => child otherChild walk found
    | _ => none
  unroll := fun {_} {_} {_} {_} {_} _ _ child {_} {_} {_} {_} term walk found =>
    match term with
    | .unroll otherChild _ => child otherChild walk found
    | _ => none
  fold := fun {_} {_} {_} {_} {_} {_} _ _ _ algebra tree {_} {_} {_} {_} term walk found =>
    match term with
    | .fold otherAlgebra otherTree _ => algebra otherAlgebra walk found >>= tree otherTree walk
    | _ => none
  argsNil := fun {_} {_} {_} {_} {_} term _ found =>
    match term with
    | .argsNil => some found
    | _ => none
  argsCons := fun {_} {_} {_} _ _ first rest {_} {_} {_} {_} term walk found =>
    match term with
    | .argsCons first' rest' => first first' walk found >>= rest rest' walk
    | _ => none
  ret := fun {_} {_} _ value {_} {_} {_} {_} term walk found =>
    match term with
    | .ret value' => value value' walk found
    | _ => none
  prim := fun {_} primitive _ arguments {_} {_} {_} {_} term walk found =>
    match term with
    | .prim primitive' arguments' =>
        if primitive = primitive' then arguments arguments' walk found else none
    | _ => none
  lift := fun {_} {_} _ body {_} {_} {_} {_} term walk found =>
    match term with
    | .lift body' => body body' walk found
    | _ => none
  bind := fun {_} {_} {_} {_} {_} _ _ source body {_} {_} {_} {_} term walk found =>
    match term with
    | .bind source' body' => source source' walk found >>= body body' (walk.under _ _)
    | _ => none
  score := fun {_} _ weight {_} {_} {_} {_} term walk found =>
    match term with
    | .score weight' => weight weight' walk found
    | _ => none
  sumCases := fun {_} {_} {_} {_} {_} _ _ _ scrutinee left right {_} {_} {_} {_} term walk found =>
    match term with
    | .sumCases scrutinee' left' right' =>
        scrutinee scrutinee' walk found >>=
          left left' (walk.under _ _) >>=
          right right' (walk.under _ _)
    | _ => none
  superpose := fun {_} {_} {_} _ _ body {_} {_} {_} {_} term walk found =>
    match term with
    | .superpose _ body' => body body' (walk.under _ _) found
    | _ => none
  mem := fun {_} {_} {_} _ _ body {_} {_} {_} {_} term walk found =>
    match term with
    | .mem _ body' => body body' (walk.under _ _) found
    | _ => none
  memRec := fun {_} {_} {_} {_} _ _ _ _ _ _ {_} {_} {_} {_} _ _ _ => none
  rankFix := fun {_} {_} {_} {_} {_} _ _ _ _ _ _ _ {_} {_} {_} {_} _ _ _ => none
  vmap := fun {_} {_} {_} {_} {_} _ _ values body {_} {_} {_} {_} term walk found =>
    match term with
    | .vmap values' body' => values values' walk found >>= body body' (walk.under _ _)
    | _ => none
  thunk := fun {_} {_} {_} _ body {_} {_} {_} {_} term walk found =>
    match term with
    | .thunk body' => body body' walk found
    | _ => none
  force := fun {_} {_} {_} _ value {_} {_} {_} {_} term walk found =>
    match term with
    | .force value' => value value' walk found
    | _ => none
  promote := fun {_} {_} _ body {_} {_} {_} {_} term walk found =>
    match term with
    | .promote body' => body body' walk found
    | _ => none
  fail := fun {_} {_} {_} {_} {_} {_} term _ found =>
    match term with
    | .fail => some found
    | _ => none
  fix := fun {_} {_} {_} _ _ initial body {_} {_} {_} {_} term walk found =>
    match term with
    | .fix initial' body' =>
        initial initial' walk found >>= body body' (Walk.under (walk.under _ _) _ _)
    | _ => none
  foldM := fun {_} {_} {_} {_} _ _ _ initial step rows {_} {_} {_} {_} term walk found =>
    match term with
    | .foldM initial' step' rows' =>
        initial initial' walk found >>= step step' (Walk.under (walk.under _ _) _ _) >>=
          rows rows' walk
    | _ => none
  normalizeTotal := fun {_} {_} _ body {_} {_} {_} {_} term walk found =>
    match term with
    | .normalizeTotal body' => body body' walk found
    | _ => none

/-- Walk a pattern and a term together and collect what each parameter
occurrence stands against. The two may differ in judgment and in the types of
their binders: the walk compares shape only. -/
def matchAt {pattern : Ctx} {judgment : Judgment} (phrase : Phrase pattern judgment)
    {parameters target term : Ctx} {other : Judgment} (against : Phrase term other)
    (walk : Walk parameters target pattern term) (found : Found parameters target) :
    Option (Found parameters target) :=
  Phrase.walk matchAtAlgebra phrase against walk found

run_meta addFoldUnfolding ``matchAt

dsimproc [phrase_walk] matchAt_step (matchAt _ _ _ _) := fun e => foldStep e

/-- Two terms of one context have the same shape and constants: the walk of
one against the other, with every variable held fixed. -/
def same {context : Ctx} {judgment other : Judgment} (left : Phrase context judgment)
    (right : Phrase context other) : Bool :=
  (matchAt (parameters := []) (target := context) left right
    ⟨fun boundVar => .inl (depth boundVar), fun _ => none⟩ []).isSome

/-- The term found at a parameter's first recorded occurrence. -/
def Found.at? {parameters target : Ctx} {ty : Ty} (found : Found parameters target)
    (parameter : Var parameters ty) : Option (Val target ty) :=
  found.findSome? fun entry =>
    if depth entry.2.1 = depth parameter then
      if same : entry.1 = ty then some (same ▸ entry.2.2) else none
    else none

/-- Every occurrence of a parameter stands against the same term as the
occurrence recorded before it. An occurrence is never compared with itself, so
a parameter that occurs once takes any term. -/
def Found.agrees {parameters target : Ctx} : Found parameters target → Bool
  | [] => true
  | entry :: rest =>
      (match Found.at? rest entry.2.1 with
        | some value => same value entry.2.2
        | none => true) && Found.agrees rest

/-- A substitution from an answer at every variable. -/
def total? {target : Ctx} :
    (parameters : Ctx) →
      ({ty : Ty} → Var parameters ty → Option (Val target ty)) →
      Option (Substitution parameters target)
  | [], _ => some fun boundVar => nomatch boundVar
  | _ :: rest, answer =>
      do
        let head ← answer .head
        let tail ← total? rest fun boundVar => answer (.tail boundVar)
        some fun
          | .head => head
          | .tail boundVar => tail boundVar

/-- Guess the arguments a term applies a callee to: a substitution of the
callee's parameters under which the callee would be the term. -/
def instance? {parameters target : Ctx} {judgment : Judgment} (callee : Phrase parameters judgment)
    (term : Phrase target judgment) : Option (Substitution parameters target) := do
  let found ← matchAt callee term ⟨fun boundVar => .inr boundVar, fun boundVar => some boundVar⟩ []
  if found.agrees then total? parameters fun parameter => found.at? parameter else none

end RePPL.Ch.Syntax.Walk.Instance
