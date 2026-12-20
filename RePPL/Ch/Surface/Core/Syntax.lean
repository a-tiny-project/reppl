module
public import Lean.Parser.Command
public import RePPL.Api
public import RePPL.Ch.Syntax.Notation
public import RePPL.Ch.Surface.Expand
public import RePPL.Ch.Syntax.Core
public meta import RePPL.Ch.Syntax.Notation
public meta import RePPL.Ch.Surface.Expand
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.NotationExtra
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.NotationExtra
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
import all Lean.Syntax
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Syntax
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Ch.Surface.Core

open Lean

def depthLimit : Nat := 64

def binderKey : Name := `chBinder
def parameterNameKey : Name := `chParameterName
def mutableKey : Name := `chMutable
def stateAliasKey : Name := `chStateAlias
def reassignsKey : Name := `chReassigns
def callKey : Name := `chCall
def callArityKey : Name := `chCallArity
def parameterKey : Name := `chParameters
def familyKey : Name := `chFamily
def selfCallKey : Name := `chSelfCall
def foldKey : Name := `chFold
def recursionKey : Name := `ch.recursion

def typeSyntax (stx : Syntax) (fuel : Nat := depthLimit) : MacroM Term :=
  Syntax.Type.Glyph.typeSyntax stx fuel

syntax chName := ident <|> "_"
syntax chNames := "[" chName,* "]"
/-- Quote a probabilistic expression or `do`-block directly into RePPL's core
`λCh` syntax (`Val` or `Code`) inside an ordinary Lean term, optionally naming
the free variables in scope before `⊢`.

**Surface spelling.** `ch% normal 0 1` for a closed term, or
`ch% x, y ⊢ x + y` for an open phrase with bound context names. -/
syntax (name := chTerm) "ch% " (atomic(chNames " ⊢ ") <|> atomic(chName,+ " ⊢ "))? term : term
syntax (name := foldReturn) "ch_fold_return%" (ppSpace ident " := " term)? : doElem
syntax (name := stateComponent) "ch_state% " ident num " := " term : doElem
syntax (name := chInferred) "ch_inferred% " term:max term : term
syntax (name := chRecursive) "ch_recursive% " ident term : term

syntax chParameter := ident <|> ("(" ident+ " : " term ")")
syntax chOver := &" over " ident
syntax chImplicitIndex := "{" ident+ " : " term "}"
syntax chEvidenceIndex := "[" term "]"
syntax chHostIndex := atomic("(" &"host " ident) ident* " : " term ")"
syntax chIndex := chImplicitIndex <|> chEvidenceIndex <|> chHostIndex
syntax (name := chFamily) "ch_family% " (ident)? num term : term
syntax (name := chParameters) "ch_parameters% " chNames term : term

/-- Define a self-contained generative model, deterministic helper function, or
constant value in RePPL's probabilistic modeling language (`λCh`), registering
it as both a Lean definition and a model spelling that `derive` and
`marginalize` can inspect.

Use `:` for a closed distribution (`Prob τ`), a closed scored model
(`Measure τ`), a constant value, or a pure function (`τ → σ`).

**Obligations.** Parameters before `:` denote an object function value
(`τ → σ`). Because `λCh` separates pure functions from probabilistic
computations, writing `:` before `Prob σ` or `Measure σ` with parameters is
refused. For a computation with inputs or a declaration over an outer
context (`over Γ`), use `⊢` or omit the result type. The binders `{τ : Ty}`,
`{n : Nat}` and `[NeZero n]` supply indices and evidence. A `host` binder
carries Lean literal data without proof fields.

**Surface spelling.** `ch def coin : Prob 𝔹 := bernoulli 0.5` or
`ch def step x : ℝ := x + 1`. The result type here determines the type of
`x`, so we can omit the argument annotation. -/
@[api commands]
syntax (name := chDeclaration) declModifiers "ch" "def" ident chOver* chIndex*
  chParameter* " : " term " := " term : command

/-- Define a parameterized generative model, observation kernel, or value
expression in RePPL (`λCh`) that takes explicit inputs (such as hyperparameters,
time steps, or observed datasets) and returns a probability distribution
(`Prob τ`), a scored unnormalized model (`Measure τ`), or a deterministic value.

Using `⊢` records the parameters as the program's typing context so other models
can call it directly and inference tactics (`derive`, `marginalize`) can reason
symbolically about how outputs depend on inputs.

**Obligations.** Elaborates and typechecks the object-language term against its
parameter context and grade (`Prob` vs `Measure`) without executing it. The
generated Lean definition is tagged `chDeclared` and registered as a spelling
that `derive` may unfold once.

**Surface spelling.** `ch def track (dt : ℝ) (qp qv r : ℝ>0) (ys : List ℝ) ⊢ Measure (ℝ × ℝ) := do …`.
We can omit the input types when the result and body determine them, as in
`ch def add x y ⊢ ℕ := x + y`. -/
@[api commands]
syntax (name := chOpenDeclaration) declModifiers "ch" "def" ident chOver* chIndex*
  chParameter* " ⊢ " term " := " term : command

/-- Define a model or value whose body determines its type. For example,
`ch def weighted w := score w` takes a nonnegative real and produces a
`Measure Unit`. A `do` block describes a computation. For other
bodies RePPL first tries to read a value, then a computation.

**Obligations.** Each input must have a type determined by its uses or by
an annotation such as `(w : ℝ≥0)`. Inputs in the header extend the context
as in a declaration with `⊢`. Write a lambda in the body to build a function
value. A recursive declaration needs an explicit `Measure` result type.

**Surface spelling.** `ch def shift x := x + 1` or
`ch def increment := fun x => x + 1`. -/
@[api commands]
syntax (name := chInferredDeclaration) declModifiers "ch" "def" ident chOver* chIndex*
  chParameter* " := " term : command

def surfaceNameArgs (stx : Syntax) : Array Syntax :=
  if stx.getKind == ``Parser.Term.dotIdent then #[]
  else if stx.getKind == ``Parser.Term.namedArgument then #[stx.getArg 3]
  else stx.getArgs

def chTermBoundNames (stx : Syntax) : Array Name :=
  let names :=
    if (stx.getArg 1).isNone then #[]
    else
      let form := ((stx.getArg 1).getArg 0).getArg 0
      if form.getKind == ``chNames then (form.getArg 1).getSepArgs else form.getSepArgs
  names.filterMap fun name =>
    if (name.getArg 0).isIdent then some (name.getArg 0).getId.eraseMacroScopes else none

def doElems (seq : Syntax) : List Syntax :=
  if seq.getKind == ``Parser.Term.doSeqBracketed then (seq.getArg 1).getArgs.toList.map (·.getArg 0)
  else (seq.getArg 0).getArgs.toList.map (·.getArg 0)

def appParts? (stx : Syntax) : Option (Syntax × Array Syntax) :=
  if stx.getKind == ``Parser.Term.app then some (stx.getArg 0, (stx.getArg 1).getArgs) else none

def unparen (stx : Syntax) : Syntax := Id.run do
  let mut inner := stx
  for _ in [:depthLimit] do
    unless inner.getKind == ``Parser.Term.paren do break
    inner := inner.getArg 1
  return inner

export Expand (isFunction containsNestedAction nestedEffectPath?)

def funParts? (stx : Syntax) : Option (Syntax × Option Syntax × Syntax) := do
  let (pattern, annotation?, body) ← match unparen stx with
    | `(fun ($p:term : $a) => $b) | `(($p:term : $a) ↦ $b) => some (p, some a, b)
    | `(fun $p:term => $b) | `($p:term ↦ $b) => some (p, none, b)
    | _ => none
  let pattern := unparen pattern
  guard (pattern.isIdent || pattern.isOfKind ``Parser.Term.hole || (Expand.tupleParts? pattern).isSome)
  return (pattern, annotation?, body)

def splitFun (stx : Syntax) : Syntax := Id.run do
  let function := unparen stx
  unless function.getKind == ``Parser.Term.fun &&
      (function.getArg 1).getKind == ``Parser.Term.basicFun &&
      ((function.getArg 1).getArg 1).isNone do return stx
  let basic := function.getArg 1
  let mut binders := #[]
  for binder in (basic.getArg 0).getArgs do
    if binder.getKind == ``Parser.Term.typeAscription then
      if let some (head, arguments) := appParts? (binder.getArg 1) then
        let names := #[head] ++ arguments
        if names.all (·.isIdent) then
          binders := binders ++ names.map (binder.setArg 1)
          continue
    binders := binders.push binder
  if binders.size <= 1 then return stx
  let rest := function.setArg 1 (basic.setArg 0 (mkNullNode (binders.extract 1 binders.size)))
  return function.setArg 1 ((basic.setArg 0 (mkNullNode #[binders[0]!])).setArg 3 rest)

def funBinders? (stx : Syntax) (count : Nat) (computation : Bool) :
    MacroM (Option (Array (Syntax × Option Syntax) × Syntax)) := do
  let mut binders := #[]
  let mut lets : Array (Ident × Term) := #[]
  let mut body := stx
  for i in [:count] do
    let some (pattern, annotation?, inner) := funParts? (splitFun body) | return none
    let name := if pattern.isIdent then pattern
      else if pattern.isOfKind ``Parser.Term.hole then (mkIdentFrom pattern (.num `_ i)).raw
      else (mkIdentFrom pattern (.num `argument i)).raw
    if pattern.isIdent then
      lets := lets.filter fun (bound, _) => bound.getId.eraseMacroScopes != name.getId.eraseMacroScopes
    else
      let (parts, _) ← Expand.patternLets pattern ⟨name⟩
      lets := lets ++ parts
    binders := binders.push (name, annotation?)
    body := inner
  if !lets.isEmpty then
    if computation then
      let statements ← lets.mapM fun (name, value) => `(doElem| let $name:ident := $value:term)
      body := Expand.doBlock (statements.push (← `(doElem| $(⟨body⟩):term)))
    else
      for (name, value) in lets.reverse do
        body ← `(let $name:ident := $value:term; $(⟨body⟩))
  return some (binders, body)

def unaryFun? (stx : Syntax) (computation := false) :
    MacroM (Option (Syntax × Option Syntax × Syntax)) := do
  let some (binders, body) ← funBinders? stx 1 computation | return none
  let (name, annotation?) := binders[0]!
  return some (name, annotation?, body)

def fixParts? (stx : Syntax) : Option (Syntax × Option Syntax × Syntax × Option Syntax × Syntax) :=
  match unparen stx with
  | `(fun $state:ident $again:ident => $body) => some (state, none, again, none, body)
  | `(fun ($state:ident : $stateTy) $again:ident => $body) =>
      some (state, some stateTy, again, none, body)
  | `(fun ($state:ident : $stateTy) ($again:ident : $againTy) => $body) =>
      some (state, some stateTy, again, some againTy, body)
  | _ => none

def sumMatchParts? (stx : Syntax) : Option (Syntax × Name × Syntax × Name × Syntax) := do
  guard (stx.getKind == ``Parser.Term.match)
  let discriminants := (stx.getArg 3).getSepArgs
  guard (discriminants.size == 1)
  let discriminant := discriminants[0]!
  guard (discriminant.getArg 0).isNone
  let alternatives := ((stx.getArg 5).getArg 0).getArgs
  guard (alternatives.size == 2)
  let alternative (alternative : Syntax) : Option (Name × Syntax × Syntax) := do
    let groups := (alternative.getArg 1).getSepArgs
    guard (groups.size == 1)
    let patterns := groups[0]!.getSepArgs
    guard (patterns.size == 1)
    let (head, arguments) ← appParts? patterns[0]!
    guard (arguments.size == 1)
    let name ← if head.isIdent then some head.getId.eraseMacroScopes.getString!.toName
    else if head.getKind == ``Parser.Term.dotIdent then some (head.getArg 1).getId
    else none
    guard (arguments[0]!.isIdent || arguments[0]!.isOfKind ``Parser.Term.hole)
    return (name, arguments[0]!, alternative.getArg 3)
  let (leftName, leftBinder, leftBody) ← alternative alternatives[0]!
  let (rightName, rightBinder, rightBody) ← alternative alternatives[1]!
  guard (leftName == `inl && rightName == `inr)
  return (discriminant.getArg 1, leftBinder.getId, leftBody, rightBinder.getId, rightBody)

def headName? (stx : Syntax) : Option Name :=
  if stx.isIdent then some stx.getId.eraseMacroScopes
  else if stx.getKind == ``Parser.Term.app && (stx.getArg 0).isIdent then
    some (stx.getArg 0).getId.eraseMacroScopes
  else none

partial def holdName (name : Name) (stx : Syntax) : Syntax :=
  match stx with
  | .ident info raw id preresolved =>
      if id.eraseMacroScopes == name then
        .ident info raw (addMacroScope Expand.heldByBinder id 0) preresolved
      else stx
  | .node info kind arguments => .node info kind (arguments.map (holdName name))
  | _ => stx

partial def holdPositiveHead (stx : Syntax) : Syntax :=
  if stx.getKind == ``Parser.Term.paren then stx.setArg 1 (holdPositiveHead (stx.getArg 1))
  else if stx.isIdent && stx.getId.eraseMacroScopes == `π then holdName `π stx
  else if stx.getKind == ``Parser.Term.app &&
      (stx.getArg 0).isIdent &&
      (stx.getArg 0).getId.eraseMacroScopes == `exp &&
      (stx.getArg 1).getNumArgs == 1 then
    stx.setArg 0 (holdName `exp (stx.getArg 0))
  else stx

def negationOperand? (stx : Syntax) : Option Syntax :=
  if stx.getKind == `«term-_» then some (stx.getArg 1) else none

def powParts? (stx : Syntax) : Option (Term × Term) :=
  match stx with
  | `($base ^ $power) => some (base, power)
  | _ => none

def namesDeclaration (name : Name) (stx : Syntax) : Bool :=
  stx.isIdent &&
    (let written := stx.getId.eraseMacroScopes
     written == name || (name.isStr && written == Name.mkSimple name.getString!))

def reductionOf? : Name → Option Name
  | `sum => some ``Syntax.Core.Reduction.sum
  | `product => some ``Syntax.Core.Reduction.prod
  | `maximum => some ``Syntax.Core.Reduction.max
  | `minimum => some ``Syntax.Core.Reduction.min
  | _ => none

def derivedValueForm : Name → Nat → Bool
  | `range, 1 | `listView, 1 | `wrap, 1 | `clamp, 1 | `mean, 1 | `recompute, 1 | `foldr, 3 => true
  | _, _ => false

def derivedCodeForm : Name → Nat → Bool
  | `normalize, 1 | `normalizeOk, 1 | `retry, 1 | `retry, 2 | `loop, 1 | `mem, 1
  | `retryWithin, 2 | `generateWithin, 4 | `attemptWithin, 4 => true
  | _, _ => false

def methodParts? (stx : Syntax) : Option (Syntax × Name × Array Syntax) :=
  let receiver? (head : Syntax) : Option (Syntax × Name) :=
    if head.isIdent then
      match head.getId.eraseMacroScopes with
      | .str prefix_ method =>
          if prefix_.isAnonymous then none else some (mkIdentFrom head prefix_, Name.mkSimple method)
      | _ => none
    else if head.getKind == ``Parser.Term.proj && (head.getArg 2).isIdent then
      match (head.getArg 2).getId.eraseMacroScopes with
      | .str .anonymous method => some (head.getArg 0, Name.mkSimple method)
      | _ => none
    else none
  if let some (head, arguments) := appParts? stx then
    (receiver? head).map fun (receiver, method) => (receiver, method, arguments)
  else (receiver? stx).map fun (receiver, method) => (receiver, method, #[])

def listMethodParts? (stx : Syntax) : Option (Syntax × Name × Array Syntax) :=
  (methodParts? stx).filter fun (_, method, arguments) =>
    match method, arguments.size with
    | `length, 0 | `map, 1 | `repeat, 2 => true
    | _, _ => false

def optionDefaultParts? (stx : Syntax) : Option (Syntax × Syntax) :=
  match methodParts? stx with
  | some (receiver, `getD, #[fallback]) => some (receiver, fallback)
  | _ => none

def listMethod? (stx : Syntax) : Bool := (listMethodParts? stx).isSome

def natMatchKey? (stx : Syntax) : Option Syntax :=
  match stx with
  | `(match $key:term with | 0 => $_ | $_:ident + 1 => $_) => some key
  | _ => none

def isCombinatorObjectSyntax (stx : Syntax) : Bool :=
  match stx with
  | `([$_entries,*]) | `($_ :: $_) | `(()) | `(($_, $_))
  | `($_ < $_) | `($_ + $_) | `($_ - $_) | `($_ * $_) | `($_ / $_) => true
  | _ => false

def isArithInfix (stx : Syntax) : Bool :=
  match stx with
  | `($_ + $_) | `($_ - $_) | `($_ * $_) | `($_ / $_) => true
  | _ => false

def isBoolBinOp (stx : Syntax) : Bool :=
  match stx with
  | `($_ && $_) | `($_ || $_) => true
  | _ => false

def declaredName (name : Name) : Name :=
  match name.componentsRev with
  | last :: sort :: _ => sort ++ last
  | _ => name

def declaredPattern? (pattern : Syntax) : Option (Syntax × Array Syntax) := do
  let pattern := if pattern.getKind == ``Parser.Term.paren then pattern.getArg 1 else pattern
  let (head, arguments) := match pattern with
    | `([]) => ((mkIdentFrom pattern ``Syntax.Type.Ty.list.nil).raw, #[])
    | `($first:term :: $rest:term) =>
        ((mkIdentFrom pattern ``Syntax.Type.Ty.list.cons).raw, #[first.raw, rest.raw])
    | _ => (appParts? pattern).getD (pattern, #[])
  guard (head.isIdent || head.getKind == ``Parser.Term.hole)
  guard (arguments.all fun argument => argument.isIdent || argument.getKind == ``Parser.Term.hole)
  return (head, arguments)

def declaredAlternatives? (alternatives : Array Syntax) :
    Option (Array (Syntax × Array Syntax × Syntax)) := alternatives.mapM fun alternative => do
  let groups := (alternative.getArg 1).getSepArgs
  guard (groups.size == 1)
  let patterns := groups[0]!.getSepArgs
  guard (patterns.size == 1)
  let (head, binders) ← declaredPattern? patterns[0]!
  return (head, binders, alternative.getArg 3)

def declaredMatchParts? (stx : Syntax) :
    Option (Syntax × Array (Syntax × Array Syntax × Syntax)) := do
  guard (stx.getKind == ``Parser.Term.match)
  let discriminants := (stx.getArg 3).getSepArgs
  guard (discriminants.size == 1)
  guard (discriminants[0]!.getArg 0).isNone
  return (discriminants[0]!.getArg 1, ← declaredAlternatives? ((stx.getArg 5).getArg 0).getArgs)

def parseRecordEntries (stx : Syntax) :
    Except (Syntax × String) (Array (List String × Syntax × Syntax)) := do
  unless (stx.getArg 3).getNumArgs == 0 || ((stx.getArg 3).getArg 0).getNumArgs == 0 do
    throw (stx, "a λCh record names every field; `..` is not part of λCh")
  unless (stx.getArg 4).getNumArgs == 0 do
    throw (stx, "a λCh record takes its type from an ascription `(v : τ)`, not `: τ` \
      inside the braces")
  let mut entries : Array (List String × Syntax × Syntax) := #[]
  for field in ((stx.getArg 2).getArg 0).getSepArgs do
    let lval := field.getArg 0
    let target := lval.getArg 0
    unless target.isIdent && (lval.getArg 1).getNumArgs == 0 do
      throw (lval, "a λCh record field is named by an identifier")
    let path := target.getId.eraseMacroScopes.components.map (·.toString (escape := false))
    let rest := field.getArg 1
    if rest.getNumArgs == 0 then
      unless path.length == 1 do
        throw (lval, s!"`\{{target.getId}}` abbreviates a variable of the same name, \
          so it names one field")
      entries := entries.push (path, mkIdentFrom target target.getId, field)
      continue
    let definition := rest.getArg 2
    unless (rest.getArg 0).getNumArgs == 0 && (rest.getArg 1).getNumArgs == 0 &&
        definition.getKind == ``Parser.Term.structInstFieldDef do
      throw (field, "a λCh record field is written `name := value`; its type comes \
        from the record type")
    entries := entries.push (path, definition.getArg 2, field)
  return entries

def parseForParts? (statement : Syntax) :
    Except (Syntax × String) (Option (Syntax × Syntax × Syntax)) := do
  unless statement.getKind == ``Parser.Term.doFor do return none
  let declarations := (statement.getArg 1).getSepArgs
  unless declarations.size == 1 do
    throw (statement, "a λCh loop runs over one list. Pair the lists first and loop \
      over the pairs.")
  let declaration := declarations[0]!
  unless (declaration.getArg 0).isNone do
    throw (declaration.getArg 0, "λCh has no proofs. Write `for x in xs`, without `h :`.")
  unless (statement.getArg 2).isNone do
    throw (statement.getArg 2, "λCh has no proofs, so a loop carries no invariant. Drop it.")
  unless (statement.getArg 3).isNone do
    throw (statement.getArg 3, "λCh loops traverse finite lists and need no termination measure. Drop it.")
  return some (declaration.getArg 1, declaration.getArg 3, statement.getArg 5)

partial def readsAtMacro (name : Name) (stx : Syntax) : MacroM (Array Syntax) := do
  let at? (index : Syntax) := index.isIdent && index.getId.eraseMacroScopes == name
  let mut found := #[]
  match stx with
  | `($tensor:term[$index:ident]) => if at? index then found := found.push tensor.raw
  | `($tensor:term[$first:term, $rest:term,*]) =>
      let mut read := tensor
      for index in #[first] ++ rest.getElems do
        if at? index then found := found.push read.raw
        read ← `($read[$index])
  | _ => pure ()
  for argument in stx.getArgs do
    found := found ++ (← readsAtMacro name argument)
  return found

inductive ValSyntax where
  | paren (inner : Term)
  | bracketList (entries : Array Syntax)
  | cons
  | append
  | unit
  | ite (cond left right : Term)
  | lt (left right : Term)
  | add (left right : Term)
  | mul (left right : Term)
  | sub (left right : Term)
  | div (left right : Term)
  | mod (left right : Term)
  | eq (left right : Term)
  | pair (left right : Term)
  | tuple (first second : Term) (rest : Syntax.TSepArray `term ",")
  | letVal (name : Ident) (annotation? : Option Term) (value body : Term)
  | funVal (name : Syntax) (annotation? : Option Syntax) (body : Syntax)
  | tensorIndex (tensor index : Term)
  | readAlong (tensor first : Term) (rest : Array Term)
  | other

def classifyValSyntax (stx : Syntax) : ValSyntax :=
  match stx with
  | `(($inner)) => .paren inner
  | `([$entries,*]) => .bracketList (entries.getElems.map (·.raw))
  | `($_ :: $_) => .cons
  | `($_ ++ $_) => .append
  | `(()) => .unit
  | `(if $cond then $left else $right) => .ite cond left right
  | `($left < $right) => .lt left right
  | `($left + $right) => .add left right
  | `($left * $right) => .mul left right
  | `($left - $right) => .sub left right
  | `($left / $right) => .div left right
  | `($left % $right) => .mod left right
  | `($left == $right) => .eq left right
  | `(($left, $right)) => .pair left right
  | `(($first, $second, $rest,*)) => .tuple first second rest
  | `(let $name:ident := $value; $body) => .letVal name none value body
  | `(let $name:ident : $annotation := $value; $body) => .letVal name (some annotation) value body
  | `($tensor:term[$first:term, $rest:term,*]) => .readAlong tensor first rest.getElems
  | `($tensor[$index]) => .tensorIndex tensor index
  | _ => .other

inductive CodeSyntax where
  | paren (inner : Term)
  | doBlock (seq : Syntax)
  | collect
  | observe
  | other

def classifyCodeSyntax (stx : Syntax) : CodeSyntax :=
  match stx with
  | `(($inner)) => .paren inner
  | `(do $seq) => .doBlock seq
  | `(collect $_:term in $_:term do $_:doSeq) => .collect
  | `(observe $_:term ~ $_:term) => .observe
  | _ => .other

inductive EffectSyntax where
  | paren (inner : Term)
  | ite (cond onTrue onFalse : Term)
  | and (left right : Term)
  | or (left right : Term)
  | other

def classifyEffectSyntax (stx : Syntax) : EffectSyntax :=
  match stx with
  | `(($inner)) => .paren inner
  | `(if $condition then $onTrue else $onFalse) => .ite condition onTrue onFalse
  | `($left && $right) => .and left right
  | `($left || $right) => .or left right
  | _ => .other

inductive LoopRefusal where
  | breakStmt
  | continueStmt
  | whileOrRepeat
  | none

def classifyLoopRefusal (statement : Syntax) : LoopRefusal :=
  match statement with
  | `(doElem| break) => .breakStmt
  | `(doElem| continue) => .continueStmt
  | `(doElem| while $_ do $_) | `(doElem| repeat $_:doSeq) => .whileOrRepeat
  | _ => .none

inductive FoldReturnSyntax where
  | plain
  | assigned (name : Ident) (value : Term)
  | none

def classifyFoldReturn (statement : Syntax) : FoldReturnSyntax :=
  match statement with
  | `(doElem| ch_fold_return%) => .plain
  | `(doElem| ch_fold_return% $name:ident := $value) => .assigned name value
  | _ => .none

inductive TailStmtSyntax where
  | returnStmt (value : Term)
  | actionStmt (action : Term)
  | other

def classifyTailStmt (statement : Syntax) : TailStmtSyntax :=
  match statement with
  | `(doElem| return $value:term) => .returnStmt value
  | `(doElem| $action:term) => .actionStmt action
  | _ => .other

inductive SeqStmtSyntax where
  | letBindDo (name : Ident) (annotation? : Option Term) (seq : TSyntax ``Parser.Term.doSeq)
  | letBind (name : Ident) (annotation? : Option Term) (action : Term)
  | letVal (name : Ident) (annotation? : Option Term) (value : Term)
  | returnStmt
  | actionStmt (action : Term)
  | other

def classifySeqStmt (statement : Syntax) : SeqStmtSyntax :=
  match statement with
  | `(doElem| let _ ← $action:term) => .actionStmt action
  | `(doElem| let _ : $annotation ← $action:term) =>
      .letBind (mkIdentFrom statement `_) (some annotation) action
  | `(doElem| let $name:ident ← do $seq) => .letBindDo name none seq
  | `(doElem| let $name:ident : $annotation ← do $seq) => .letBindDo name (some annotation) seq
  | `(doElem| let $name:ident ← $action:term) => .letBind name none action
  | `(doElem| let $name:ident : $annotation ← $action:term) => .letBind name (some annotation) action
  | `(doElem| let $name:ident := $value) => .letVal name none value
  | `(doElem| let $name:ident : $annotation := $value) => .letVal name (some annotation) value
  | `(doElem| return $_) => .returnStmt
  | `(doElem| $action:term) => .actionStmt action
  | _ => .other

def stateAssignParts? (statement : Syntax) : Option (Ident × TSyntax `num × Term) :=
  match statement with
  | `(doElem| ch_state% $name:ident $slot:num := $value) => some (name, slot, value)
  | _ => none

def writtenForm (stx : Syntax) : Bool :=
  match stx with
  | .ident (.original ..) .. => true
  | .node (.synthetic ..) .. => false
  | .node _ kind arguments =>
      arguments.all (fun
          | .atom info _ => (info matches .original ..)
          | _ => true) &&
        (kind != ``Parser.Term.app || arguments[0]?.any fun head =>
          !head.isIdent || (head.getHeadInfo matches .original ..))
  | _ => false

def statementHead (stx : Syntax) : Name :=
  if stx.getKind == ``Parser.Term.doLet || stx.getKind == ``Parser.Term.doLetArrow then
    let last := stx.getArg (stx.getNumArgs - 1)
    let declaration :=
      if stx.getKind == ``Parser.Term.doLet then (last.getArg 0).getKind else last.getKind
    if (stx.getArg 1).getNumArgs > 0 then `mut ++ declaration else declaration
  else .anonymous

def reassignment? (statement : Syntax) : Option (Syntax × Syntax × Bool) :=
  match statement with
  | `(doElem| $name:ident := $value:term) => some (name, value, true)
  | `(doElem| $name:ident ← $action:term) => some (name, action, false)
  | _ => none

partial def reassignedIn (candidates : List Name) (stx : Syntax) (found : NameSet := {}) :
    NameSet :=
  let found := match reassignment? stx with
    | some (name, _, _) =>
        let name := name.getId.eraseMacroScopes
        if candidates.contains name then found.insert name else found
    | none => found
  stx.getArgs.foldl (fun found child => reassignedIn candidates child found) found

def loopState (candidates : List Name) (body : Syntax) : List Name :=
  let found := reassignedIn candidates body
  candidates.filter found.contains

def mutableDeclaration? (statement : Syntax) : Option (Syntax × Option Syntax × Syntax × Bool) :=
  match statement with
  | `(doElem| let mut $name:ident := $value:term) => some (name, none, value, true)
  | `(doElem| let mut $name:ident : $annotation := $value:term) =>
      some (name, some annotation, value, true)
  | `(doElem| let mut $name:ident ← $action:term) => some (name, none, action, false)
  | `(doElem| let mut $name:ident : $annotation ← $action:term) =>
      some (name, some annotation, action, false)
  | _ => none

def declaresMutable (statement : Syntax) : Bool :=
  (statement.getKind == ``Parser.Term.doLet || statement.getKind == ``Parser.Term.doLetArrow) &&
    !(statement.getArg 1).isNone

def returnsExactly (names : List Name) (statement : Syntax) : Bool :=
  match statement with
  | `(doElem| return $value:term) =>
      match value with
      | `($single:ident) => names == [single.getId.eraseMacroScopes]
      | `(($first:ident, $others:ident,*)) =>
          (first :: others.getElems.toList).map (·.getId.eraseMacroScopes) == names
      | _ => false
  | _ => false

def stateBinder : List Name → Name
  | [] => `_
  | [name] => name
  | _ => .num `state 0

def stateStatements (state : Name) (names : List Name) (slots : List Nat) :
    MacroM (List Syntax) := do
  if names.length < 2 then return []
  let mut statements := []
  let mut remaining : Term := ⟨mkIdent state⟩
  for ((name, slot), index) in (names.zip slots).zipIdx do
    let component ← if index + 1 == names.length then pure remaining else `(($remaining).1)
    let slot := Syntax.mkNumLit (toString slot)
    statements := statements ++
      [← `(doElem| ch_state% $(mkIdent name):ident $slot:num := $component)]
    remaining ← `(($remaining).2)
  return statements.map (·.raw)

def foldMark (declared lifted : Bool) (element : Name) (names : List Name) : Name :=
  names.foldl (fun mark name => .str mark (name.toString (escape := false)))
    (.str
      (.str (.str .anonymous (if declared then "declared" else "current"))
        (if lifted then "lifted" else "kept"))
      (element.toString (escape := false)))

partial def patternNames (pattern : Syntax) : List Name :=
  if pattern.isIdent then [pattern.getId.eraseMacroScopes]
  else pattern.getArgs.toList.flatMap patternNames

partial def mentionsAny (names : List Name) (stx : Syntax) : Bool :=
  (stx.isIdent && names.any (·.isPrefixOf stx.getId.eraseMacroScopes)) ||
    stx.getArgs.any (mentionsAny names)

def closeBody (statements : List Syntax) : MacroM (List Syntax) := do
  if let some last := statements.getLast? then
    if let some (name, value, true) := reassignment? last then
      return statements.dropLast ++
        [(← `(doElem| ch_fold_return% $(⟨name⟩):ident := $(⟨value⟩))).raw]
  return statements ++ [(← `(doElem| ch_fold_return%)).raw]

partial def returnsFromBlock (stx : Syntax) : Bool :=
  if stx.isOfKind ``Parser.Term.doReturn then true
  else if stx.isOfKind ``Parser.Term.do || stx.isOfKind ``Expand.collectRows then false
  else stx.getArgs.any returnsFromBlock

def doMatchTerm? (statement : Syntax) : Option Syntax := Id.run do
  unless statement.getKind == ``Parser.Term.doMatch && statement.getNumArgs == 7 &&
      (statement.getArg 3).getNumArgs == 0 do
    return none
  let written := statement.getArg 6
  let alternatives := (written.getArg 0).setArgs <|
    (written.getArg 0).getArgs.map fun alternative =>
      alternative.setArg 3 (mkNode ``Parser.Term.do #[mkAtom "do", alternative.getArg 3])
  return some (mkNode ``Parser.Term.match #[statement.getArg 0, statement.getArg 1,
    statement.getArg 2, statement.getArg 4, statement.getArg 5, written.setArg 0 alternatives])

def chNameText (name : Syntax) : String :=
  if (name.getArg 0).isIdent then (name.getArg 0).getId.eraseMacroScopes.toString else "_"

partial def boundNames (stx : Syntax) : Array Name :=
  let here : Array Name :=
    if binderKinds.contains stx.getKind then
      (identifiers (stx.getArg 0)).map (·.getId.eraseMacroScopes)
    else if stx.isOfKind ``Expand.memBind then
      #[stx[1].getId.eraseMacroScopes] ++ (identifiers stx[3]).map (·.getId.eraseMacroScopes)
    else if stx.isOfKind ``Expand.memRecBind then
      #[stx[2].getId.eraseMacroScopes] ++ (identifiers stx[4]).map (·.getId.eraseMacroScopes)
    else if stx.getKind == ``Parser.Term.matchAlt then
      (identifiers (stx.getArg 1)).map (·.getId.eraseMacroScopes)
    else if indexedBinderKinds.contains stx.getKind then
      (identifiers (stx.getArg 1)).map (·.getId.eraseMacroScopes)
    else #[]
  stx.getArgs.foldl (· ++ boundNames ·) here
where
  binderKinds : List SyntaxNodeKind :=
    [``Parser.Term.basicFun, ``Parser.Term.letIdDecl, ``Parser.Term.letPatDecl,
      ``Parser.Term.doIdDecl, ``Parser.Term.doPatDecl, ``Parser.Term.doReassign,
      ``Parser.Term.doReassignArrow, ``Parser.Term.doForDecl, ``Expand.mapsTo]
  indexedBinderKinds : List SyntaxNodeKind :=
    [``Expand.collectRows, ``RePPL.bigSum, ``RePPL.bigProduct, ``RePPL.bigSupremum, ``RePPL.bigInfimum,
      ``RePPL.bigSumOver, ``RePPL.bigProductOver, `«term∃_,_», ``Parser.Term.forall]
  identifiers (stx : Syntax) : Array Syntax :=
    if stx.isIdent then #[stx] else stx.getArgs.foldl (· ++ identifiers ·) #[]

def nestedTuple : List Term → MacroM Term
  | [] => `(())
  | [value] => pure value
  | value :: rest => do `(($value, $(← nestedTuple rest)))

def nestedProjections (state : Term) : Nat → MacroM (List Term)
  | 0 => pure []
  | 1 => pure [state]
  | count + 1 => do
    let first ← `(($state).1)
    let rest ← `(($state).2)
    return first :: (← nestedProjections rest count)

def callArguments (call : Syntax) : Array Syntax :=
  if call.isIdent then #[] else (call.getArg 1).getArgs

partial def rewriteSelfCalls (sites : Array Syntax) (positions : List Nat)
    (state again : Ident) (stx : Syntax) : MacroM Syntax := do
  if stx.getRange?.isSome &&
      sites.any fun site => site.getKind == stx.getKind && site.getRange? == stx.getRange? then
    let arguments := callArguments stx
    let passed ← positions.mapM fun position => do
      return (⟨← rewriteSelfCalls sites positions state again arguments[position]!⟩ : Term)
    let next : Term ← if positions.isEmpty then pure state else nestedTuple passed
    return ← `(force ($again $next))
  match stx with
  | .node info kind children =>
      return .node info kind (← children.mapM (rewriteSelfCalls sites positions state again))
  | other => return other

def recursiveBody (parameters : Array Ident) (sites : Array Syntax) (body : Syntax) :
    MacroM Term := do
  let rebound := boundNames body
  let held := parameters.mapIdx fun position parameter =>
    let own := parameter.getId.eraseMacroScopes
    !rebound.contains own &&
      sites.all fun site =>
        let argument := (callArguments site)[position]!
        argument.isIdent && argument.getId.eraseMacroScopes == own
  let positions := (List.range parameters.size).filter (!held[·]!)
  let state := Expand.generated `recursion 0
  let again := Expand.generated `again 0
  let rewritten : Term := ⟨← rewriteSelfCalls sites positions state again body⟩
  let initial ← nestedTuple (positions.map fun position => ⟨parameters[position]!.raw⟩)
  if positions.isEmpty then
    return ← `(fix $initial fun $state:ident $again:ident => $rewritten)
  if let [position] := positions then
    return ← `(fix $initial fun $(parameters[position]!):ident $again:ident => $rewritten)
  let projections ← nestedProjections state positions.length
  let mut statements : Array (TSyntax `doElem) := #[]
  for (position, projection) in positions.zip projections do
    statements := statements.push (← `(doElem| let $(parameters[position]!):ident := $projection))
  statements := statements.push (← `(doElem| $rewritten:term))
  `(fix $initial fun $state:ident $again:ident => $(⟨Expand.doBlock statements⟩))

def computationResult? (result : Term) : MacroM (Option (Term × Term)) := do
  let some (head, arguments) := appParts? result | return none
  unless head.isIdent && (head.getId == `Prob || head.getId == `Measure) do return none
  unless arguments.size == 1 do
    Macro.throwErrorAt result "`Prob` and `Measure` take one Church result type"
  let grade := mkCIdentFrom head
    (if head.getId == `Prob then ``Syntax.Type.Grade.prob else ``Syntax.Type.Grade.sfin)
    (canonical := true)
  return some (grade, ⟨arguments[0]!⟩)

def withDeclarationTags (modifiers : TSyntax ``Parser.Command.declModifiers) :
    MacroM (TSyntax ``Parser.Command.declModifiers) := do
  let tags := #[← `(Parser.Term.attrInstance| chDeclared), ← `(Parser.Term.attrInstance| spelling)]
  let written := modifiers.raw.getArg 1
  let attributes ← if written.getNumArgs == 0 then `(Parser.Term.attributes| @[$tags,*])
  else
    let `(Parser.Term.attributes| @[$instances,*]) := written.getArg 0 | Macro.throwUnsupported
    `(Parser.Term.attributes| @[$(instances.getElems ++ tags),*])
  return ⟨modifiers.raw.setArg 1 (mkNullNode #[attributes])⟩

structure Header where
  outer : Option Ident := none
  binders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
  count : Nat := 0

def readHeader (name : Ident) (over : Array (TSyntax ``chOver))
    (indices : Array (TSyntax ``chIndex)) : MacroM Header := do
  if over.size > 1 then
    Macro.throwErrorAt over[1]!.raw "a `ch def` names its outer context once, with one `over`"
  let mut header : Header := {}
  if h : 0 < over.size then
    let `(chOver| over $context:ident) := over[0] | Macro.throwUnsupported
    let binder ← `(Parser.Term.bracketedBinderF| {$context:ident : RePPL.Ch.Syntax.Core.Ctx})
    header := { outer := some context, count := 1, binders := #[⟨binder.raw⟩] }
  for index in indices do
    match index with
    | `(chIndex| {$names:ident* : $ty}) =>
        for bound in names do
          let binder ← `(Parser.Term.bracketedBinderF| {$bound:ident : $ty})
          header := { header with count := header.count + 1, binders := header.binders.push ⟨binder.raw⟩ }
    | `(chIndex| [$evidence]) =>
        let binder ← `(Parser.Term.bracketedBinderF| [$evidence])
        header := { header with count := header.count + 1, binders := header.binders.push ⟨binder.raw⟩ }
    | `(chIndex| (host $first:ident $rest:ident* : $ty)) =>
        for bound in #[first] ++ rest do
          let binder ← `(Parser.Term.bracketedBinderF| ($bound:ident : $ty))
          header := { header with count := header.count + 1, binders := header.binders.push ⟨binder.raw⟩ }
    | _ => Macro.throwErrorAt name "a `ch def` index is `{x : T}`, `[evidence]` or `(host x : T)`"
  return header

def familyBody (header : Header) (body : Term) : MacroM Term := do
  let count := Syntax.mkNumLit (toString header.count)
  match header.outer with
  | some context => `(ch_family% $context:ident $count:num $body)
  | none => `(ch_family% $count:num $body)

def splitParameters (parameters : Array (TSyntax ``chParameter)) :
    MacroM (Array (Ident × Term)) := do
  let mut result := #[]
  for parameter in parameters do
    match parameter with
    | `(chParameter| $argument:ident) =>
      result := result.push (argument, mkHole argument)
    | `(chParameter| ($arguments:ident* : $annotation)) =>
      let ty ← typeSyntax annotation
      for argument in arguments do
        result := result.push (argument, ty)
    | _ => Macro.throwUnsupported
  return result

def declarePhrase (modifiers : TSyntax ``Parser.Command.declModifiers) (name : Ident) (header : Header)
    (declared : Array (TSyntax ``chName)) (judgment body : Term) : MacroM Syntax := do
  let infer := (judgment.raw.find? (·.isOfKind ``Parser.Term.hole)).isSome
  let quoted ← if declared.isEmpty then `(ch% $body) else `(ch% $declared,* ⊢ $body)
  let quoted ← if infer then `(ch_inferred% ($judgment) $quoted) else pure quoted
  let value ← `(ch_recursive% $name $quoted)
  let value ← if declared.isEmpty then pure value else `(ch_parameters% [$declared,*] $value)
  let value ← familyBody header value
  let binders := header.binders
  if infer then return ← `($modifiers:declModifiers def $name $binders* := $value)
  `($modifiers:declModifiers def $name $binders* : $judgment := $value)

def openDeclaration (modifiers : TSyntax ``Parser.Command.declModifiers) (name : Ident)
    (header : Header) (parameters : Array (TSyntax ``chParameter)) (result? : Option Term)
    (body : Term) : MacroM Syntax := do
  let parameters ← splitParameters parameters
  if parameters.size > depthLimit then
    Macro.throwErrorAt name "Church declaration exceeds the surface parameter limit"
  let entries := parameters.map (·.2)
  let declared ← parameters.mapM fun (argument, _) => `(chName| $argument:ident)
  let context ← match header.outer with
    | none => `(([$entries.reverse,*] : RePPL.Ch.Syntax.Core.Ctx))
    | some outer => do
      let mut context : Term := outer
      for entry in entries do
        context ← `(List.cons $entry $context)
      `(($context : RePPL.Ch.Syntax.Core.Ctx))
  let judgment ← match result? with
    | none => `(RePPL.Ch.Syntax.Core.Phrase $context _)
    | some result => do
      match ← computationResult? result with
      | some (grade, ty) => `(RePPL.Ch.Syntax.Core.Code $context $grade $(← typeSyntax ty))
      | none => `(RePPL.Ch.Syntax.Core.Val $context $(← typeSyntax result))
  declarePhrase modifiers name header declared judgment body

def expandOpenDeclaration : Macro := fun stx => do
  match stx with
  | `($modifiers:declModifiers ch def $name:ident $over:chOver* $indices:chIndex*
      $parameters:chParameter* ⊢ $result := $body) =>
      openDeclaration (← withDeclarationTags modifiers) name (← readHeader name over indices)
        parameters (some result) body
  | `($modifiers:declModifiers ch def $name:ident $over:chOver* $indices:chIndex*
      $parameters:chParameter* := $body) =>
      openDeclaration (← withDeclarationTags modifiers) name (← readHeader name over indices)
        parameters none body
  | _ => Macro.throwUnsupported

def expandDeclaration : Macro := fun stx => do
  match stx with
  | `($modifiers:declModifiers ch def $name:ident $over:chOver* $indices:chIndex*
      $parameters:chParameter* : $result := $body) =>
      let modifiers ← withDeclarationTags modifiers
      let header ← readHeader name over indices
      if header.outer.isSome then
        Macro.throwErrorAt name s!"`over` declares a term in its outer context, and `:` \
        declares a closed one. Write the declaration with `⊢`; a function value over \
        the context is `ch def {name.getId} over … ⊢ τ → σ := fun (x : τ) => …`."
      if parameters.isEmpty then
        return ← openDeclaration modifiers name header parameters (some result) body
      let writtenParameters := parameters
      let parameters ← splitParameters parameters
      if parameters.size > depthLimit then
        Macro.throwErrorAt name "Church declaration exceeds the surface parameter limit"
      if (← computationResult? result).isSome then
        let written (part : Syntax) : String := (part.reprint.getD "…").trimAscii.toString
        let header := " ".intercalate (writtenParameters.toList.map (written ·.raw))
        Macro.throwErrorAt result s!"a `:` after parameters declares a closed function, and \
        λCh has no function into a computation. Declare the computation in the context of \
        its parameters: `ch def {name.getId} {header} ⊢ {written result}`."
      let mut ty ← typeSyntax result
      let mut value := body
      for (argument, domain) in parameters.reverse do
        ty ← `(RePPL.Ch.Syntax.Type.Ty.arrow $domain $ty)
        value ← if domain.raw.isOfKind ``Parser.Term.hole then `(fun $argument:ident => $value)
          else `(fun ($argument : $domain) => $value)
      declarePhrase modifiers name header #[] (← `(RePPL.Ch.Syntax.Core.Val [] $ty)) value
  | _ => Macro.throwUnsupported

def markNoncomputable (declaration : Syntax) : Syntax :=
  let modifiers := declaration.getArg 0
  if declaration.getKind != ``Parser.Command.declaration || !(modifiers.getArg 4).isNone then
    declaration
  else
    let marker := mkNode ``Parser.Command.noncomputable #[mkAtom "noncomputable"]
    declaration.setArg 0 (modifiers.setArg 4 (mkNullNode #[marker]))

def attrInstanceName (stx : Syntax) : Option Name := do
  guard (stx.getNumArgs >= 2)
  let attr := stx.getArg 1
  if attr.getKind == `Lean.Parser.Attr.simple then
    if (attr.getArg 0).isIdent then some (attr.getArg 0).getId.eraseMacroScopes else none
  else
    match attr.getKind with
    | .str _ simple => some (Name.mkSimple simple)
    | _ => none

def modifierAttrNames (modifiers : Syntax) : Array Name :=
  let written := modifiers.getArg 1
  if written.getNumArgs == 0 then #[]
  else ((written.getArg 0).getArg 1).getSepArgs.filterMap attrInstanceName

def explicitCodegenAttr (name : Name) : Bool :=
  name == `inline || name == `noinline || name == `always_inline ||
    name == `inline_if_reduce || name == `macro_inline || name == `extern ||
    name == `implemented_by || name == `export || name == `specialize ||
    name == `never_extract || name == `init || name == `builtin_init

def explicitCodegenModifier (modifiers : Syntax) : Bool :=
  !(modifiers.getArg 4).isNone ||
    !(modifiers.getArg 5).isNone ||
    (!(modifiers.getArg 6).isNone &&
      ((modifiers.getArg 6).getArg 0).getKind == ``Parser.Command.partial) ||
    (modifierAttrNames modifiers).any explicitCodegenAttr

inductive ModifierVisibility where
  | regular
  | «private»
  | «public»
  deriving BEq

def modifierVisibility (modifiers : Syntax) : ModifierVisibility :=
  let vis := modifiers.getArg 2
  if vis.isNone then .regular
  else
    match vis.getArg 0 with
    | `(Parser.Command.visibility| private) => .private
    | `(Parser.Command.visibility| public) => .public
    | _ => .regular

def declarationShortName? (declaration : Syntax) : Option Name := do
  guard (declaration.getKind == ``Parser.Command.declaration)
  let body := declaration.getArg 1
  guard (body.getKind == ``Parser.Command.definition)
  let declId := body.getArg 1
  if declId.isIdent then some declId.getId.eraseMacroScopes
  else if declId.getNumArgs > 0 && (declId.getArg 0).isIdent then
    some (declId.getArg 0).getId.eraseMacroScopes
  else none

def markMacroInline (declaration : Syntax) : MacroM Syntax := do
  if declaration.getKind != ``Parser.Command.declaration then return declaration
  let modifiers := declaration.getArg 0
  let tag ← `(Parser.Term.attrInstance| macro_inline)
  let written := modifiers.getArg 1
  let attributes ← if written.getNumArgs == 0 then
      `(Parser.Term.attributes| @[$tag])
    else
      let `(Parser.Term.attributes| @[$instances,*]) := written.getArg 0
        | return declaration
      `(Parser.Term.attributes| @[$(instances.getElems.push tag),*])
  return declaration.setArg 0 (modifiers.setArg 1 (mkNullNode #[attributes]))

end RePPL.Ch.Surface.Core

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
