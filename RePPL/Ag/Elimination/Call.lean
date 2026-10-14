import RePPL.Ch.Finite.Rename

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

namespace RePPL.Ag.Elimination

open Ch Ch.Finite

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

/-- Walk a pattern and a term together and collect what each parameter
occurrence stands against. The two may differ in judgment and in the types of
their binders: the walk compares shape only. -/
def matchAt {parameters target : Ctx} : {pattern term : Ctx} → {judgment other : Judgment} →
    Phrase pattern judgment → Phrase term other → Walk parameters target pattern term →
    Found parameters target → Option (Found parameters target)
  | _, _, _, _, .var (ty := ty) boundVar, term, walk, found =>
      match walk.place boundVar with
      | .inl binder =>
          match term with
          | .var other => if depth other = binder then some found else none
          | _ => none
      | .inr parameter => do
          let value ← asValue? ty term
          let lowered ← renameOption value walk.lower
          some (⟨ty, parameter, lowered⟩ :: found)
  | _, _, _, _, .unit, term, _, found =>
      match term with
      | .unit => some found
      | _ => none
  | _, _, _, _, .bool value, term, _, found =>
      match term with
      | .bool other => if value = other then some found else none
      | _ => none
  | _, _, _, _, .atom value, term, _, found =>
      match term with
      | .atom other => if value = other then some found else none
      | _ => none
  | _, _, _, _, .atomEq left right, term, walk, found =>
      match term with
      | .atomEq left' right' => matchAt left left' walk found >>= matchAt right right' walk
      | _ => none
  | _, _, _, _, .indexEq left right, term, walk, found =>
      match term with
      | .indexEq left' right' => matchAt left left' walk found >>= matchAt right right' walk
      | _ => none
  | _, _, _, _, .indexArith op left right, term, walk, found =>
      match term with
      | .indexArith op' left' right' =>
          if op = op' then matchAt left left' walk found >>= matchAt right right' walk else none
      | _ => none
  | _, _, _, _, .nat value, term, _, found =>
      match term with
      | .nat other => if value = other then some found else none
      | _ => none
  | _, _, _, _, .real value, term, _, found =>
      match term with
      | .real other => if value = other then some found else none
      | _ => none
  | _, _, _, _, .nnrat value, term, _, found =>
      match term with
      | .nnrat other => if value = other then some found else none
      | _ => none
  | _, _, _, _, .positive value, term, _, found =>
      match term with
      | .positive other => if value.val = other.val then some found else none
      | _ => none
  | _, _, _, _, .interval value, term, _, found =>
      match term with
      | .interval other => if value.value = other.value then some found else none
      | _ => none
  | _, _, _, _, .literal _ _, _, _, _ => none
  | _, _, _, _, .pair left right, term, walk, found =>
      match term with
      | .pair left' right' => matchAt left left' walk found >>= matchAt right right' walk
      | _ => none
  | _, _, _, _, .projectFirst child, term, walk, found =>
      match term with
      | .projectFirst child' => matchAt child child' walk found
      | _ => none
  | _, _, _, _, .projectSecond child, term, walk, found =>
      match term with
      | .projectSecond child' => matchAt child child' walk found
      | _ => none
  | _, _, _, _, .inl child, term, walk, found =>
      match term with
      | .inl child' => matchAt child child' walk found
      | _ => none
  | _, _, _, _, .inr child, term, walk, found =>
      match term with
      | .inr child' => matchAt child child' walk found
      | _ => none
  | _, _, _, _, .valueSumCases scrutinee left right, term, walk, found =>
      match term with
      | .valueSumCases scrutinee' left' right' =>
          matchAt scrutinee scrutinee' walk found >>= matchAt left left' (walk.under _ _) >>=
            matchAt right right' (walk.under _ _)
      | _ => none
  | _, _, _, _, .lam body, term, walk, found =>
      match term with
      | .lam body' => matchAt body body' (walk.under _ _) found
      | _ => none
  | _, _, _, _, .app function argument, term, walk, found =>
      match term with
      | .app function' argument' =>
          matchAt function function' walk found >>= matchAt argument argument' walk
      | _ => none
  | _, _, _, _, .ite condition left right, term, walk, found =>
      match term with
      | .ite condition' left' right' =>
          matchAt condition condition' walk found >>= matchAt left left' walk >>=
            matchAt right right' walk
      | _ => none
  | _, _, _, _, .nullary op, term, _, found =>
      match term with
      | .nullary op' => if op.ctorIdx = op'.ctorIdx then some found else none
      | _ => none
  | _, _, _, _, .unary op child, term, walk, found =>
      match term with
      | .unary op' child' =>
          if op.ctorIdx = op'.ctorIdx then matchAt child child' walk found else none
      | _ => none
  | _, _, _, _, .binary op left right, term, walk, found =>
      match term with
      | .binary op' left' right' =>
          if op.ctorIdx = op'.ctorIdx then
            matchAt left left' walk found >>= matchAt right right' walk
          else none
      | _ => none
  | _, _, _, _, .reduce op numeric child, term, walk, found =>
      match term with
      | .reduce op' numeric' child' =>
          if op = op' ∧ numeric.ctorIdx = numeric'.ctorIdx then matchAt child child' walk found
          else none
      | _ => none
  | _, _, _, _, .tabulate body, term, walk, found =>
      match term with
      | .tabulate body' => matchAt body body' (walk.under _ _) found
      | _ => none
  | _, _, _, _, .tensorIndex tensor index, term, walk, found =>
      match term with
      | .tensorIndex tensor' index' =>
          matchAt tensor tensor' walk found >>= matchAt index index' walk
      | _ => none
  | _, _, _, _, .listNil, term, _, found =>
      match term with
      | .listNil => some found
      | _ => none
  | _, _, _, _, .listCons head tail, term, walk, found =>
      match term with
      | .listCons head' tail' => matchAt head head' walk found >>= matchAt tail tail' walk
      | _ => none
  | _, _, _, _, .listView child, term, walk, found =>
      match term with
      | .listView child' => matchAt child child' walk found
      | _ => none
  | _, _, _, _, .listFold step initial values, term, walk, found =>
      match term with
      | .listFold step' initial' values' =>
          matchAt step step' walk found >>= matchAt initial initial' walk >>=
            matchAt values values' walk
      | _ => none
  | _, _, _, _, .argsNil, term, _, found =>
      match term with
      | .argsNil => some found
      | _ => none
  | _, _, _, _, .argsCons first rest, term, walk, found =>
      match term with
      | .argsCons first' rest' => matchAt first first' walk found >>= matchAt rest rest' walk
      | _ => none
  | _, _, _, _, .ret value, term, walk, found =>
      match term with
      | .ret value' => matchAt value value' walk found
      | _ => none
  | _, _, _, _, .realFn function argument, term, walk, found =>
      match term with
      | .realFn function' argument' =>
          if function = function' then matchAt argument argument' walk found else none
      | _ => none
  | _, _, _, _, .prim primitive arguments, term, walk, found =>
      match term with
      | .prim primitive' arguments' =>
          if primitive = primitive' then matchAt arguments arguments' walk found else none
      | _ => none
  | _, _, _, _, .lift body, term, walk, found =>
      match term with
      | .lift body' => matchAt body body' walk found
      | _ => none
  | _, _, _, _, .bind source body, term, walk, found =>
      match term with
      | .bind source' body' =>
          matchAt source source' walk found >>= matchAt body body' (walk.under _ _)
      | _ => none
  | _, _, _, _, .score weight, term, walk, found =>
      match term with
      | .score weight' => matchAt weight weight' walk found
      | _ => none
  | _, _, _, _, .normalize body, term, walk, found =>
      match term with
      | .normalize body' => matchAt body body' walk found
      | _ => none
  | _, _, _, _, .sumCases scrutinee left right, term, walk, found =>
      match term with
      | .sumCases scrutinee' left' right' =>
          matchAt scrutinee scrutinee' walk found >>= matchAt left left' (walk.under _ _) >>=
            matchAt right right' (walk.under _ _)
      | _ => none
  | _, _, _, _, .superpose _ body, term, walk, found =>
      match term with
      | .superpose _ body' => matchAt body body' (walk.under _ _) found
      | _ => none
  | _, _, _, _, .mem _ body, term, walk, found =>
      match term with
      | .mem _ body' => matchAt body body' (walk.under _ _) found
      | _ => none
  | _, _, _, _, .vmap values body, term, walk, found =>
      match term with
      | .vmap values' body' =>
          matchAt values values' walk found >>= matchAt body body' (walk.under _ _)
      | _ => none
  | _, _, _, _, .thunk body, term, walk, found =>
      match term with
      | .thunk body' => matchAt body body' walk found
      | _ => none
  | _, _, _, _, .force value, term, walk, found =>
      match term with
      | .force value' => matchAt value value' walk found
      | _ => none
  | _, _, _, _, .recur body, term, walk, found =>
      match term with
      | .recur body' => matchAt body body' (walk.under _ _) found
      | _ => none
termination_by structural _ _ _ _ pattern => pattern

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
def total? {target : Ctx} : (parameters : Ctx) →
    ({ty : Ty} → Var parameters ty → Option (Val target ty)) →
    Option (Substitution parameters target)
  | [], _ => some fun boundVar => nomatch boundVar
  | _ :: rest, answer => do
      let head ← answer .head
      let tail ← total? rest fun boundVar => answer (.tail boundVar)
      some fun
        | .head => head
        | .tail boundVar => tail boundVar

/-- Guess the arguments a term applies a callee to: a substitution of the
callee's parameters under which the callee would be the term. -/
def instance? {parameters target : Ctx} {judgment : Judgment}
    (callee : Phrase parameters judgment) (term : Phrase target judgment) :
    Option (Substitution parameters target) := do
  let found ← matchAt callee term ⟨fun boundVar => .inr boundVar, fun boundVar => some boundVar⟩ []
  if found.agrees then total? parameters fun parameter => found.at? parameter else none

end RePPL.Ag.Elimination
