module

public import RePPL.Inference.Marginal.Marginalize.Plan
public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Ch.Surface.Call
public meta import RePPL.Inference.Marginal.Marginalize.Plan
public meta import RePPL.Ch.Syntax.Binding.Call
public meta import RePPL.Ch.Surface.Call
public meta import RePPL.Ch.Surface.Strengthen
public import Lean.Meta.Basic
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Data.NameMap.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Data.NameMap.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.FunInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.FunInfo
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-! # Read: a program's term as the planner's data

The planner decides on data (`Plan.Node`). `read` makes that data from a
program's term, and is the one place that reads the term.

A phrase is read as a callee applied to values. The callee is a phrase over
exactly the variables its arguments fill, so it is the same term wherever the
phrase stands: under a binder, in another arm, in a callee's body. It is the
planner's payload, and `callee.call arguments` is the phrase again.

* A constructor whose children are values of its own context is that
  constructor at variables, applied to its children. A primitive's argument
  tuple is part of the constructor.
* A call is its callee applied to the values it was written at. A named
  program standing in its caller's context is called at that context's
  variables.
* Anything else, a value that binds or holds code, is the phrase itself moved
  to the variables it mentions, applied to those variables.

Which of a constructor's arguments are phrases, and how many variables each
binds, is read off the constructor's type, so no constructor is named here but
those the planner's `Node` has: `ret`, `lift`, `bind`, `score`, `sumCases`,
`foldM`, and `mem` of one call. Any other code is a call statement.

A source variable's identity is its own: a parameter of the program has its
level, and each binder met after has the next number, in the order the program
is read, so no two binders share one, in scope together or not. A statement's
site is the path, by argument position, of the `bind` that binds its result,
which is the site `Surface.Sites` gives a written name; a callee's sites are
prefixed by the position of the call that enters it, the first of that `bind`,
so no site of the callee is a site of its caller. -/

namespace RePPL.Inference.Marginal.Marginalize.Read


open Lean Meta
open RePPL.Ch.Syntax
open RePPL.Inference.Marginal.Marginalize.Plan

/-- A phrase over exactly the variables its arguments fill. -/
meta structure Payload where
  callee : Expr
  deriving BEq, Inhabited

meta inductive Kind where
  | val
  | code
  | args
  deriving BEq, Inhabited

/-- A constructor's phrase argument: its position, how many variables it
binds, and its judgment. -/
meta structure Child where
  position : Nat
  binders : Nat
  kind : Kind
  deriving Inhabited

/-- What was read: the program, the callees its calls name, and the bodies of
the calls that were entered. `next` is a source variable none of them binds. -/
meta structure Program where
  node : Node Payload
  callees : Array Expr := #[]
  opened : Array (Site × Ref × List SourceId × Node Payload) := #[]
  binders : Array (Site × SourceId) := #[]
  next : Nat := 0

meta structure State where
  next : Nat
  shapes : NameMap (Array Child) := {}
  callees : Array Expr := #[]
  opened : Array (Site × Ref × List SourceId × Node Payload) := #[]
  binders : Array (Site × SourceId) := #[]

meta abbrev ReadM := StateRefT State MetaM

/-- Where the reader is: the source variables in scope, the newest first, the
path of the current node, how many calls it may still enter, and the body a
callee offers, in normal form, if it offers one. -/
meta structure Scope where
  variables : List SourceId
  path : Array Nat := #[]
  enter : Nat
  body : Expr → MetaM (Option Expr)

meta def Scope.child (scope : Scope) (position : Nat) (bound : List SourceId := []) : Scope :=
  { scope with path := scope.path.push position, variables := bound ++ scope.variables }

meta def Scope.variable (scope : Scope) (index : Nat) : SourceId :=
  scope.variables.getD index ⟨0⟩

/-- A source variable no other binder has. -/
meta def fresh : ReadM SourceId :=
  modifyGet fun state => (⟨state.next⟩, { state with next := state.next + 1 })

meta def contextOf (types : Array Expr) (start : Nat := 0) : Expr :=
  RePPL.Ch.Surface.Strengthen.literalContext (types.extract start)

/-- The variable at `index` of the context of `types`, as a value. -/
meta def variableAt (types : Array Expr) (index : Nat) : Expr :=
  mkApp3 (mkConst ``Core.Phrase.var) (contextOf types) types[index]!
    (RePPL.Ch.Surface.Strengthen.literalVariable types index)

meta partial def contextTypes (context : Expr) : MetaM (Array Expr) := do
  let context ← whnf context
  if context.isAppOfArity ``List.cons 3 then
    return #[context.appFn!.appArg!] ++ (← contextTypes context.appArg!)
  else return #[]

meta partial def variableIndex (boundVar : Expr) : MetaM Nat := do
  let boundVar ← whnf boundVar
  if boundVar.isAppOf ``Core.Var.head then return 0
  if boundVar.isAppOf ``Core.Var.tail then return (← variableIndex boundVar.appArg!) + 1
  throwError "read: not a variable{indentExpr boundVar}"

meta def phraseHead (term : Expr) : MetaM Expr := do
  return (← whnfCore term.consumeMData).consumeMData

/-- The head constructor of a source program, the program unfolded to it, and
the definitions unfolded on the way. -/
meta def sourceForm (source : Expr) : MetaM (String × Expr × List Name) := do
  let mut written := source
  let mut entered : List Name := []
  let heads := ["bind", "lift", "foldM", "score", "ret", "subst", "mem", "sumCases", "prim", "force", "call"]
  for _ in [0:6] do
    let term ← phraseHead written
    let .const name _ := term.getAppFn | return ("", term, entered)
    if (name.getPrefix == ``Core.Phrase || name.getPrefix == ``Core.Code) && heads.contains name.getString! then
      let body := if written.consumeMData == term then written else term
      return (name.getString!, body, entered)
    let some body ← unfoldDefinition? term | return (name.getString!, term, entered)
    entered := name :: entered
    written := body
  return ("", ← phraseHead written, entered)

/-- A phrase with its head constructor in view: a declared spelling of a
constructor (`@[match_pattern]`), a `Ch.Surface.Derived.*` helper, or a non-call
wrapper taking a phrase argument is unfolded. Any other definition stays a name,
so nothing is entered that the caller's `body` did not offer. -/
meta partial def exposed (term : Expr) : MetaM Expr := do
  let term ← phraseHead term
  let .const name _ := term.getAppFn | return term
  if (← getEnv).find? name matches some (.ctorInfo _) then return term
  if name == ``Core.Phrase.subst || name == ``Core.Phrase.call then return term
  if (`RePPL.Ch.Surface.Derived).isPrefixOf name ||
      (`RePPL.Ch.Syntax.Core.Val).isPrefixOf name ||
      (`RePPL.Ch.Syntax.Core.Code).isPrefixOf name then
    let reduced ← whnf term
    if reduced != term then return ← exposed reduced
    return term
  let unwrap ← if hasMatchPatternAttribute (← getEnv) name then pure true
    else
      let mut hasPhrase := false
      for arg in term.getAppArgs do
        if (← whnfR (← inferType arg)).isAppOfArity ``Core.Phrase 2 then
          hasPhrase := true
      pure hasPhrase
  unless unwrap do return term
  let some unfolded ← unfoldDefinition? term | return term
  exposed unfolded

/-- Whether a phrase with no constructor at its head is one a program may name:
a constant or a variable of Lean applied to no phrase. -/
meta def named (term : Expr) : MetaM Bool := do
  unless term.getAppFn.isConst || term.getAppFn.isFVar do return false
  for argument in term.getAppArgs do
    if (← whnfR (← inferType argument)).isAppOfArity ``Core.Phrase 2 then return false
  return true

/-- A constructor's phrase arguments, read off its type. -/
meta def shape (constructor : Name) : ReadM (Array Child) := do
  if let some known := (← get).shapes.find? constructor then return known
  let info ← getConstInfoCtor constructor
  let children ← forallTelescope info.type fun binders _ => do
    let context := binders[0]!
    let mut children : Array Child := #[]
    for position in [1:binders.size] do
      let type ← whnfR (← inferType binders[position]!)
      unless type.isAppOfArity ``Core.Phrase 2 do continue
      let mut over := type.appFn!.appArg!
      let mut bound := 0
      while over.isAppOfArity ``List.cons 3 do
        over := over.appArg!
        bound := bound + 1
      unless over == context do
        throwError "read: `{constructor}` has a phrase over another context"
      let judgment ← whnfR type.appArg!
      let kind : Kind :=
        if judgment.isAppOf ``Core.Judgment.val then .val
        else if judgment.isAppOf ``Core.Judgment.args then .args
        else .code
      children := children.push { position, binders := bound, kind }
    return children
  modify fun state => { state with shapes := state.shapes.insert constructor children }
  return children

/-- A phrase's constructor and its phrase arguments. -/
meta def constructor? (term : Expr) : ReadM (Option (String × Array Child)) := do
  let .const name _ := term.getAppFn | return none
  let some (.ctorInfo info) := (← getEnv).find? name | return none
  unless info.induct == ``Core.Phrase do return none
  return some (name.getString!, ← shape name)

/-- A call's callee, the values it is written at, the first for the callee's
newest variable, and whether the rest of the callee's context is the caller's. -/
meta def call? (term : Expr) (expandCaller : Bool := false) :
    MetaM (Option (Expr × Array Expr × Bool)) := do
  let term ← if term.isAppOfArity ``Core.Phrase.subst 5 then
    pure (mkApp term.appFn! (← whnfR term.appArg!.consumeMData.eta))
  else pure term
  let some call := RePPL.Ch.Surface.Call.read? term | return none
  let some (values, base) := call.written?
    | throwError "read: not a call's arguments{indentExpr call.arguments}"
  match base with
  | .empty => return some (call.callee, values, false)
  | .caller =>
      unless expandCaller do return some (call.callee, values, true)
      let types ← RePPL.Ch.Surface.Strengthen.contextTypes call.target
      let more := (Array.range types.size).map (variableAt types)
      return some (call.callee, values ++ more, false)
  | .images images =>
      let types ← RePPL.Ch.Surface.Strengthen.contextTypes call.source
      let sources := types.extract values.size
      let more ← RePPL.Ch.Surface.Strengthen.mappedImages (renames := false) images sources #[]
        (exposed := true)
      return some (call.callee, values ++ more, false)

meta def valueType (value : Expr) : MetaM Expr := do
  let type ← whnfR (← inferType value)
  unless type.isAppOfArity ``Core.Phrase 2 do throwError "read: not a phrase{indentExpr value}"
  let judgment ← whnfR type.appArg!
  unless judgment.isAppOfArity ``Core.Judgment.val 1 do
    throwError "read: not a value{indentExpr value}"
  return judgment.appArg!

/-- The value children of a constructor all of whose children stand in its own
context and none of which is code, an argument tuple's values among them. -/
meta partial def flat? (term : Expr) : ReadM (Option (Array Expr)) := do
  let term ← exposed term
  let some (_, children) ← constructor? term | return none
  let arguments := term.getAppArgs
  let mut values : Array Expr := #[]
  for child in children do
    unless child.binders == 0 do return none
    match child.kind with
    | .val => values := values.push arguments[child.position]!
    | .args =>
        let some inner ← flat? arguments[child.position]! | return none
        values := values.append inner
    | .code => return none
  return some values

/-- A flat constructor at the variables of `types`, one for each value child
from `next` on. -/
meta partial def skeleton (types : Array Expr) (next : Nat) (term : Expr) : ReadM (Expr × Nat) := do
  let term ← exposed term
  let some (_, children) ← constructor? term | throwError "read: not a constructor{indentExpr term}"
  let mut arguments := term.getAppArgs.set! 0 (contextOf types)
  let mut next := next
  for child in children do
    match child.kind with
    | .val =>
        arguments := arguments.set! child.position (variableAt types next)
        next := next + 1
    | _ =>
        let (inner, after) ← skeleton types next arguments[child.position]!
        arguments := arguments.set! child.position inner
        next := after
  return (mkAppN term.getAppFn arguments, next)

/-- The variables of the outer context a phrase mentions, by index, under
`bound` binders of its own. -/
meta partial def mentions (bound : Nat) (term : Expr) (found : Array Nat) : ReadM (Array Nat) := do
  let term ← exposed term
  if term.isAppOfArity ``Core.Phrase.var 3 then
    let index ← variableIndex term.appArg!
    if index < bound || found.contains (index - bound) then return found
    return found.push (index - bound)
  if let some (_, children) ← constructor? term then
    let arguments := term.getAppArgs
    let mut found := found
    for child in children do
      found ← mentions (bound + child.binders) arguments[child.position]! found
    return found
  if let some (_, values, _) ← call? term (expandCaller := true) then
    let mut found := found
    for value in values do
      found ← mentions bound value found
    return found
  throwError "read: neither a constructor nor a call{indentExpr term}"

/-- A phrase moved to the context of `types`: its own first `bound` variables
stay, and the outer variable at index `kept[i]` becomes the one at `i`. -/
meta partial def moved (types : Array Expr) (kept : Array Nat) (inner : Array Expr) (term : Expr) :
    ReadM Expr := do
  let term ← exposed term
  let context := inner ++ types
  if term.isAppOfArity ``Core.Phrase.var 3 then
    let index ← variableIndex term.appArg!
    if index < inner.size then return variableAt context index
    let some position := kept.idxOf? (index - inner.size)
      | throwError "read: a variable that was not counted{indentExpr term}"
    return variableAt context (inner.size + position)
  if let some (_, children) ← constructor? term then
    let mut arguments := term.getAppArgs.set! 0 (contextOf context)
    for child in children do
      let argument := arguments[child.position]!
      let binders ← do
        if child.binders == 0 then pure #[]
        else
          let type ← whnfR (← inferType argument)
          pure ((← contextTypes type.appFn!.appArg!).extract 0 child.binders)
      arguments := arguments.set! child.position (← moved types kept (binders ++ inner) argument)
    return mkAppN term.getAppFn arguments
  if let some (callee, values, _) ← call? term (expandCaller := true) then
    let calleeContext := (← whnfR (← inferType callee)).appFn!.appArg!
    let sources ← contextTypes calleeContext
    let target := contextOf context
    let mut arguments := mkApp3 (mkConst ``Binding.Assignment.base) target (contextOf #[])
      (mkApp (mkConst ``Binding.Substitution.empty) target)
    for step in [0:values.size] do
      let position := values.size - 1 - step
      let value ← moved types kept inner values[position]!
      arguments := mkApp5 (mkConst ``Binding.Assignment.cons) target sources[position]!
        (contextOf sources (position + 1)) value arguments
    let judgment := (← whnfR (← inferType callee)).appArg!
    return mkApp5 (mkConst ``Core.Phrase.call) calleeContext target judgment callee arguments
  throwError "read: neither a constructor nor a call{indentExpr term}"

mutual

/-- A phrase as a callee applied to values. -/
meta partial def applied (scope : Scope) (term : Expr) :
    ReadM (Expr × List (Plan.Phrase Payload)) := do
  let term ← exposed term
  let everything : List (Plan.Phrase Payload) := scope.variables.map .source
  if let some (callee, values, open_) ← call? term then
    let written ← values.toList.mapM (value scope)
    return (callee, if open_ then written ++ everything else written)
  if (← constructor? term).isNone then
    unless ← named term do throwError "read: a phrase that is not in normal form{indentExpr term}"
    return (term, everything)
  if let some values ← flat? term then
    let types ← values.mapM fun child => valueType child
    let (callee, _) ← skeleton types 0 term
    return (callee, ← values.toList.mapM (value scope))
  let kept ← mentions 0 term #[]
  let outer ← contextTypes (← whnfR (← inferType term)).appFn!.appArg!
  let types := kept.map fun index => outer[index]!
  let callee ← moved types kept #[] term
  return (callee, kept.toList.map fun index => .source (scope.variable index))

/-- A value: a source variable, or a callee applied to values. -/
meta partial def value (scope : Scope) (term : Expr) : ReadM (Plan.Phrase Payload) := do
  let term ← exposed term
  if term.isAppOfArity ``Core.Phrase.var 3 then
    return .source (scope.variable (← variableIndex term.appArg!))
  let (callee, arguments) ← applied scope term
  return .apply ⟨callee⟩ arguments

end

meta def reference (callee : Expr) : ReadM Ref := do
  if let some index := (← get).callees.idxOf? callee then return ⟨index⟩
  modifyGet fun state => (⟨state.callees.size⟩, { state with callees := state.callees.push callee })

/-- A program. `binding` is the site of the `bind` whose result the program is,
through any `lift`. -/
meta partial def code (scope : Scope) (binding : Option Site) (term : Expr) :
    ReadM (Node Payload) := do
  let term ← exposed term
  let arguments := term.getAppArgs
  let children := (← constructor? term).getD ("", #[])
  let at_ (index : Nat) (bound : List SourceId := []) : Expr × Scope :=
    let child := children.2[index]!
    (arguments[child.position]!, scope.child child.position bound)
  let leaf : ReadM (Node Payload) := do
    let site := binding.getD scope.path.toList
    let (callee, values) ← applied scope term
    let ref ← reference callee
    if scope.enter > 0 then
      if let some body ← scope.body callee then
        let parameters ← values.mapM fun _ => fresh
        let node ← code { scope with variables := parameters, enter := scope.enter - 1 } none body
        modify fun state =>
          { state with opened := state.opened.push (site, ref, parameters, node) }
    return .statement (.call site ref values)
  match children.1 with
  | "ret" => return .statement (.ret (← value scope (at_ 0).1))
  | "score" => return .statement (.score (← value scope (at_ 0).1))
  | "lift" => return .lift (← code (at_ 0).2 binding (at_ 0).1)
  | "bind" =>
      let first ← code (at_ 0).2 (some scope.path.toList) (at_ 0).1
      let bound ← fresh
      modify fun state => { state with binders := state.binders.push (scope.path.toList, bound) }
      return .bind bound first (← code (at_ 1 [bound]).2 none (at_ 1).1)
  | "sumCases" =>
      let scrutinee ← value scope (at_ 0).1
      let left ← fresh
      let leftNode ← code (at_ 1 [left]).2 none (at_ 1).1
      let right ← fresh
      return .branch scrutinee left leftNode right (← code (at_ 2 [right]).2 none (at_ 2).1)
  | "foldM" =>
      let initial ← code (at_ 0).2 none (at_ 0).1
      let list ← value scope (at_ 2).1
      let state ← fresh
      let item ← fresh
      return .foldM scope.path.toList initial list state item
        (← code (at_ 1 [item, state]).2 none (at_ 1).1)
  | "mem" =>
      let site := binding.getD scope.path.toList
      let key ← fresh
      match ← code (at_ 0 [key]).2 (some site) (at_ 0).1 with
      | .statement (.call _ callee values) => return .statement (.memo site key callee values)
      | _ => leaf
  | _ => leaf

/-- **Read a program.** `body` is the body a callee offers, in normal form, and
`enter` how deep the calls entered nest. The reader unfolds nothing itself: a
callee that offers no body is a call and no more. -/
meta def read (enter : Nat) (body : Expr → MetaM (Option Expr)) (program : Expr) :
    MetaM Program := do
  let program ← instantiateMVars program
  let type ← whnfR (← inferType program)
  unless type.isAppOfArity ``Core.Phrase 2 do throwError "read: not a program{indentExpr program}"
  let depth := (← contextTypes type.appFn!.appArg!).size
  let variables := (List.range depth).reverse.map fun level => (⟨level⟩ : SourceId)
  let (node, state) ← (code { variables, enter, body } none program).run { next := depth }
  return { node, callees := state.callees, opened := state.opened, binders := state.binders
           next := state.next }

/-- The body a call was entered at. -/
meta def Program.opens (program : Program) (site : Site) (callee : Ref) :
    Option (List SourceId × Node Payload) :=
  (program.opened.find? fun (at_, ref, _, _) => at_ == site && ref == callee).map
    fun (_, _, parameters, node) => (parameters, node)

/-- The events whose result a node returns: a call or a memo table it ends in
(and, where the call was entered, the events its body ends in), the events of
a variable it returns, and for a branch those of either arm. A value computed
from several variables and a loop's final state are produced by no one event. -/
meta partial def Program.producers (program : Program) (known : SourceId → List Site) :
    Node Payload → List Site
  | .statement (.call site callee _) =>
      site :: (match program.opens site callee with
        | some (_, body) => program.producers known body
        | none => [])
  | .statement (.memo site _ _ _) => [site]
  | .statement (.ret (.source id)) => known id
  | .statement _ => []
  | .lift body => program.producers known body
  | .bind bound first rest =>
      let events := program.producers known first
      program.producers (fun id => if id == bound then events else known id) rest
  | .branch _ _ left _ right => program.producers known left ++ program.producers known right
  | .foldM .. => []

/-- Each binder's events, a node at a time. -/
meta partial def Program.produced (program : Program) (known : SourceId → List Site)
    (found : List (SourceId × List Site)) :
    Node Payload → (SourceId → List Site) × List (SourceId × List Site)
  | .bind bound first rest =>
      let (_, found) := program.produced known found first
      let events := program.producers known first
      program.produced (fun id => if id == bound then events else known id)
        ((bound, events) :: found) rest
  | .lift body => program.produced known found body
  | .branch _ _ left _ right =>
      let (_, found) := program.produced known found left
      program.produced known found right
  | .foldM _ initial _ _ _ turn =>
      let (_, found) := program.produced known found initial
      program.produced known found turn
  | .statement _ => (known, found)

/-- Each binder with the events that produce its value, in the order read. A
script names a binder by its site in the program that was read; the planner
selects events, so a selection of binders is carried through this relation. -/
meta def Program.origins (program : Program) : List (Site × List Site) :=
  let found := (program.produced (fun _ => []) [] program.node).2
  let found := program.opened.foldl (init := found) fun found (_, _, _, body) =>
    (program.produced (fun _ => []) found body).2
  program.binders.toList.filterMap fun (site, id) =>
    (found.find? (·.1 == id)).map fun (_, events) => (site, events.eraseDups)

/-- The events a selection of binders selects. -/
meta def Program.select (program : Program) (binders : List Site) : List Site :=
  ((program.origins.filter fun (site, _) => binders.contains site).flatMap (·.2)).eraseDups

/-- The events that produce a loop's initial state, through lifts and local bindings. -/
meta def Program.initialSites (program : Program) (site : Site) : List Site :=
  match initial? program.node with
  | some initial => program.producers (fun _ => []) initial
  | none => [site]
where
  initial? : Node Payload → Option (Node Payload)
    | .foldM path first _ _ _ turn =>
        if path == site then some first else initial? first <|> initial? turn
    | .bind _ first rest => initial? first <|> initial? rest
    | .lift body => initial? body
    | .branch _ _ left _ right => initial? left <|> initial? right
    | .statement _ => none

/-- Whether a payload is an arithmetic operator, pair constructor/projection,
widening, or a table read at a key. -/
meta def Payload.operator (payload : Payload) : Option Operator :=
  match payload.callee.getAppFnArgs with
  | (``Core.Phrase.binary, arguments) =>
      let operation := arguments[4]!
      if operation.isAppOf ``Core.BinaryOp.mul then some .mul
      else if operation.isAppOf ``Core.BinaryOp.add then some .add
      else if operation.isAppOf ``Core.BinaryOp.sub then some .sub
      else none
  | (``Core.Phrase.unary, arguments) =>
      let operation := arguments[3]!
      if operation.isAppOf ``Core.UnaryOp.neg then some .neg
      else if operation.isAppOf ``Core.UnaryOp.widen then some .widen
      else none
  | (``Core.Phrase.pair, _) => some .pair
  | (``Core.Phrase.projectFirst, _) => some .fst
  | (``Core.Phrase.projectSecond, _) => some .snd
  | (``Core.Phrase.app, _) => some .app
  | _ => none

end RePPL.Inference.Marginal.Marginalize.Read

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
