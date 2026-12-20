module
public import RePPL.Ch.Surface.Core.Scope
public import RePPL.Ch.Surface.Core.Literals
public import RePPL.Ch.Surface.Draw
public import RePPL.Ch.Syntax.Declared.Store
public meta import RePPL.Ch.Surface.Core.Scope
public meta import RePPL.Ch.Surface.Core.Literals
public meta import RePPL.Ch.Surface.Draw
public meta import RePPL.Ch.Syntax.Declared.Store
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.SyntheticMVars
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.SyntheticMVars
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
import all Lean.Parser.Tactic.Doc
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Tactic.Doc
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Ch.Surface.Core

open Lean Elab Term Meta

def extendAssignment (target base baseSubst : Expr) (parameters : List Expr)
    (arguments : Array Expr) : Expr := Id.run do
  let mut source := base
  let mut assignment := mkApp3 (const ``Syntax.Binding.Assignment.base) target source baseSubst
  for index in [0:arguments.size] do
    let bound := parameters[parameters.length - 1 - index]!
    assignment := mkApp5 (const ``Syntax.Binding.Assignment.cons)
      target bound source arguments[index]! assignment
    source := consCtx bound source
  return assignment

def callAssignment (target : Expr) (parameters : List Expr) (arguments : Array Expr)
    (open_ : Bool := false) : MetaM Expr := do
  let source := if open_ then target else nilCtx
  let baseSubst :=
    if open_ then mkApp (const ``Syntax.Binding.Substitution.id) target
    else mkApp (const ``Syntax.Binding.Substitution.empty) target
  return extendAssignment target source baseSubst parameters arguments

def declarationMark? (callee : Expr) (key : Name) : MetaM (Option Name) := do
  let some name := callee.getAppFn.constName? | return none
  let some info := (← getEnv).find? name | return none
  let some value := info.value? | return none
  let rec peel (value : Expr) (fuel : Nat) : Option Name :=
    match fuel, value with
    | 0, _ => none
    | fuel + 1, .mdata data inner =>
      match data.find key with
      | some (DataValue.ofName found) => some found
      | _ => peel inner fuel
    | fuel + 1, .lam _ _ body _ => peel body fuel
    | _, _ => none
  return peel value depthLimit

def parameterNames? (callee : Expr) : MetaM (Option (List Name)) := do
  return (← declarationMark? callee parameterKey).map (·.components)

def overFamily (callee : Expr) : MetaM Bool := do
  return (← declarationMark? callee familyKey).any (!·.isAnonymous)

def familyEntries? (context : Expr) (count : Nat) : MetaM (Option (List Expr × Expr)) := do
  let mut entries : Array Expr := #[]
  let mut rest := context
  for _ in [0:count] do
    match (← whnfR (← instantiateMVars rest)).getAppFnArgs with
    | (``List.cons, #[_, ty, tail]) =>
        entries := entries.push ty
        rest := tail
    | _ => return none
  return some (entries.toList, ← instantiateMVars rest)

def requireIndicesFixed (head : Syntax) (callee : Expr) : TermElabM Unit := do
  for argument in callee.getAppArgs do
    let argument ← instantiateMVars argument
    if argument.isMVar then
      if let some ty ← firstOrderIndexType? (← inferType argument) then
        unless ty.hasMVar do
          modify fun state =>
            { state with syntheticMVars := state.syntheticMVars.erase argument.mvarId! }
          let some evidence ← firstOrderEvidence? ty
            | throwErrorAt head "this call needs first-order evidence for `{← ppTy ty}`"
          argument.mvarId!.assign evidence
  Term.synthesizeSyntheticMVarsNoPostponing
  let callee ← instantiateMVars callee
  let some name := callee.getAppFn.constName? | return
  let binders ← forallTelescope (← getConstInfo name).type fun locals _ =>
    locals.mapM fun bound => bound.fvarId!.getUserName
  let written := if head.isIdent then head.getId.eraseMacroScopes else name
  for index in [0:callee.getAppNumArgs] do
    let argument := callee.getArg! index
    if argument.isMVar then
      let index := binders[index]?.getD `_
      throwErrorAt head "`{written}` has the index `{index}`, which no argument fixes here. \
        Name it in the call: `{written} ({index} := …)`."

def describeParameter (parameters : List Expr) (names : Option (List Name)) (index : Nat) :
    MetaM MessageData := do
  let ty ← ppTy parameters[parameters.length - 1 - index]!
  match names.bind (fun names => names[index]?) with
  | some name => return m!"`{name} : {ty}`"
  | none => return m!"the parameter at position {index + 1}, of type `{ty}`"

def readCallArguments (parameters : List Expr) (supplied : Array Syntax)
    (argument : Syntax → Expr → TermElabM Expr) : TermElabM (Array Expr) := do
  let mut values := #[]
  for parameter in parameters.reverse, written in supplied do
    values := values.push (← Term.withSynthesize (argument written parameter))
  return values

def elabOpenCall (scope : Scope) (head : Syntax) (callee : Expr) (parameters : List Expr)
    (arguments : Array Syntax) (argument : Syntax → Expr → TermElabM Expr) : TermElabM Expr := do
  let count := parameters.length
  unless arguments.size == count do
    throwErrorAt head "`{callee}` takes {count} \
      {if count == 1 then "parameter" else "parameters"} above this program's outer context, \
      and {arguments.size} {if arguments.size == 1 then "argument is" else "arguments are"} \
      written here"
  let mut indices : Array Nat := #[]
  for index in [0:count] do
    let written := arguments[index]!
    let parameter := parameters[count - 1 - index]!
    let found :=
      if written.isIdent then scope.binders.findIdx? (·.name == written.getId.eraseMacroScopes)
      else none
    let some position := found | do
      let values ← readCallArguments parameters arguments argument
      let images ← match ← binderRenaming scope.base scope.binders with
        | none => pure (mkApp (const ``Syntax.Binding.Substitution.id) scope.base)
        | some rename => mkAppM ``Syntax.Binding.Substitution.ofRenaming #[rename]
      let assignment := extendAssignment scope.ctx scope.base images parameters values
      return ← mkAppM ``Syntax.Core.Phrase.call #[callee, assignment]
    let binder := scope.binders[position]!
    unless ← isDefEq binder.ty parameter do
      throwErrorAt written "`{binder.name}` has type `{← ppTy binder.ty}`, and `{callee}` \
        takes `{← ppTy parameter}` here"
    indices := indices.push position
  let ordered := (List.range count).all fun index =>
    index + 1 ≥ count || indices[index]! > indices[index + 1]!
  let mut rename ← binderRenaming scope.base scope.binders fun index =>
    ordered && indices.contains index
  unless ordered do
    let mut source := scope.base
    let target := scope.ctx
    for index in [0:count] do
      let (argumentVar, _) ← mkVar scope indices[index]!
      let parameter := parameters[count - 1 - index]!
      let some inner := rename | unreachable!
      rename := some (← mkAppOptM ``Syntax.Binding.Renaming.extend
        #[source, target, parameter, inner, argumentVar.appArg!])
      source := consCtx parameter source
  renamePhrase callee rename

def readsParameters (scope : Scope) (context : Expr) (arguments : Array Syntax) : MetaM Bool := do
  let some parameters ← openEntries? context scope.base | return false
  unless parameters.length == arguments.size do return false
  for index in [0:arguments.size] do
    let written := arguments[index]!
    let found := if written.isIdent then
        scope.binders.find? (·.name == written.getId.eraseMacroScopes)
      else none
    let some binder := found | return false
    unless ← isDefEq binder.ty parameters[parameters.length - 1 - index]! do return false
  return true

def pairedArguments? (parameter : Expr) (arguments : Array Syntax) : MetaM (Option Syntax) := do
  let mut spine ← whnfR parameter
  for _ in [0:arguments.size - 1] do
    let (``Syntax.Type.Ty.product, #[_, right]) := spine.getAppFnArgs | return none
    spine ← whnfR right
  let mut tuple : Term := ⟨arguments.back!⟩
  for index in [0:arguments.size - 1] do
    let component : Term := ⟨arguments[arguments.size - 2 - index]!⟩
    tuple ← `(($component, $tuple))
  return some tuple

def selfCall? (scope : Scope) (stx head : Syntax) (arguments : Array Syntax) (value : Bool) :
    TermElabM (Option (Expr × Expr × Expr)) := do
  let some recursion := scope.recursion | return none
  unless namesDeclaration recursion.name head do return none
  let written := head.getId.eraseMacroScopes
  if scope.binders.any (·.name == written) then return none
  if scope.inference.isSome && recursion.computation.isNone then
    throwErrorAt stx "`{written}` calls itself. Give the recursive declaration an explicit \
      `Measure` result type."
  let some (grade, ty) := recursion.computation
    | throwErrorAt stx "`{written}` names itself in its own body, and a value declaration does \
      not recurse. λCh recurses with `fix`, on `Measure` programs, and a value over \
      `ch data` or a list recurses on its structure with `fold`."
  if value then
    throwErrorAt stx "`{written}` is the computation this declaration defines, and here it is \
      read as a value. A call of it is a computation: bind its result with `let x ← {written} …`."
  unless (← whnfR grade).isConstOf ``Syntax.Type.Grade.sfin do
    throwErrorAt stx "`{written}` calls itself, and λCh's `fix` recurses on `Measure` \
      programs, not `Prob` ones. Declare `{written}` at `Measure`, and `promote` a call of it \
      where a probability is needed."
  if arguments.any (·.getKind == ``Parser.Term.namedArgument) then
    throwErrorAt stx "this call of `{written}` names an index. A recursive `ch def` calls \
      itself at its own indices; recursion over the Lean family is not a `fix`."
  unless arguments.size == recursion.arity do
    let count (n : Nat) := if n == 1 then "1 argument" else s!"{n} arguments"
    throwErrorAt stx "`{written}` takes {count recursion.arity}, and this call passes \
      {arguments.size}. A call of `{written}` in its own body passes all of them."
  let fail ← mkAppOptM ``Syntax.Core.Code.fail #[some scope.ctx, some ty]
  return some (mkMData (KVMap.empty.insert selfCallKey (.ofSyntax stx)) fail, grade, ty)

def parenthesizedName? (arg : Syntax) : Option Ident := do
  guard (arg.isOfKind ``Parser.Term.paren && arg[1].isIdent)
  return ⟨arg[1]⟩

def namedIndices? (head : Syntax) (arguments : Array Syntax) : TermElabM (Option (Array Syntax)) := do
  unless head.isIdent do return none
  let mut shorthand := false
  for arg in arguments do
    if arg.isOfKind ``Parser.Term.namedArgument then continue
    if (parenthesizedName? arg).isNone then return none
    shorthand := true
  unless shorthand do return none
  let some (some (.const name _)) ← observing? (Term.resolveId? head) | return none
  unless Registry.Provenance.chDeclaredAttribute.hasTag (← getEnv) name do return none
  let mut indices := NameSet.empty
  let mut type := (← getConstInfo name).type
  while let .forallE binder _ body info := type do
    if info.isExplicit then return none
    if info.isImplicit then indices := indices.insert binder.eraseMacroScopes
    type := body
  let mut expanded := #[]
  for arg in arguments do
    if arg.isOfKind ``Parser.Term.namedArgument then
      expanded := expanded.push arg
    else
      let some id := parenthesizedName? arg | return none
      unless indices.contains id.getId.eraseMacroScopes &&
          ((← getLCtx).findFromUserName? id.getId).isSome do return none
      expanded := expanded.push (← `(Parser.Term.namedArgument| ($id:ident := $id))).raw
  return some expanded

@[term_elab Lean.Parser.Term.app] meta def elabIndexArguments : TermElab := fun stx expected? => do
  let some args ← namedIndices? stx[0] stx[1].getArgs | throwUnsupportedSyntax
  elabTerm (stx.setArg 1 (mkNullNode args)) expected?

def elabCallWith? (scope : Scope) (head : Syntax) (arguments : Array Syntax) (value : Bool)
    (argument : Syntax → Expr → TermElabM Expr) : TermElabM (Option (Expr × View)) := do
  if arguments.size > depthLimit then
    throwErrorAt head "Church call exceeds the surface argument limit ({depthLimit})"
  if head.isIdent && scope.binders.any (·.name == head.getId.eraseMacroScopes) then return none
  let named := arguments.filter (·.getKind == ``Parser.Term.namedArgument)
  let arguments := arguments.filter (·.getKind != ``Parser.Term.namedArgument)
  let withResult := head.isOfKind Expand.withResultHead
  let written := if withResult then head[1] else head
  let head := if withResult then head[0] else head
  for taken in [0:arguments.size] do
    let applied := Syntax.mkApp ⟨head⟩ ((named ++ arguments.extract 0 taken).map (⟨·⟩))
    if withResult then rejectSurfaceNames scope applied
    if mentionsSurfaceName scope applied then return none
    let probe ← saveState
    let read := withoutErrToSorry
      (withTheReader Term.Context (fun context => { context with ignoreTCFailures := true })
        (withScopedQuotes scope applied fun applied => elabTerm applied none))
    let some callee ← if withResult then some <$> read else observing? read | continue
    let callee ← instantiateMVars callee
    let some (context, view) ← viewType (← inferType callee) | do probe.restore; continue
    let wanted := match view with
      | .val _ => value
      | .code .. => !value
      | _ => false
    unless wanted do
      probe.restore
      continue
    let family ← overFamily callee
    let indexed := (← declarationMark? callee familyKey).isSome
    let familyParameters ← if family then do
        let count := ((← parameterNames? callee).map (·.length)).getD 0
        match ← familyEntries? context count with
        | some (parameters, outer) =>
          if ← isDefEq outer scope.ctx then pure (some parameters) else pure none
        | none => pure none
      else pure none
    let family := familyParameters.isSome
    if let (.val ty, false, none) := (view, family, ← parameterNames? callee) then
      if (← whnfR ty).isAppOf ``Syntax.Type.Ty.arrow then
        let places := (List.range (scope.binders.length + 1)).map fun dropped =>
          ctxOf (scope.binders.drop dropped) scope.base
        if ← places.anyM (fun place => isDefEq context place) then
          probe.restore
          return none
    let literal ← match familyParameters with
      | some parameters => pure (some parameters)
      | none => ctxEntries? context
    if literal.isNone then
      let some parameters ← openEntries? context scope.base | do probe.restore; continue
      if parameters.isEmpty then do probe.restore; return none
      recordTaken callee
      let called ← elabOpenCall scope head callee parameters
        (arguments.extract taken arguments.size) argument
      return some (called, view)
    let some parameters := literal | do probe.restore; continue
    if parameters.isEmpty then do probe.restore; return none
    let name? := callee.getAppFn.constName?
    let mut supplied := arguments.extract taken arguments.size
    let count := parameters.length
    if name?.isNone && !family then
      let parameterProbe ← saveState
      if ← readsParameters scope context supplied then
        recordTaken callee
        let called ← elabOpenCall scope head callee parameters supplied argument
        return some (called, view)
      parameterProbe.restore
    let maySupplyIndex ← if indexed && supplied.size > count then
        pure (← namedIndices? head #[supplied[0]!]).isSome
      else pure false
    let trailing := if withResult then 1 else 0
    if count == trailing + 1 && supplied.size > count then
      let split := supplied.size - trailing
      if let some tuple ← pairedArguments? parameters[trailing]! (supplied.extract 0 split) then
        supplied := #[tuple] ++ supplied.extract split supplied.size
    let given := supplied.size
    if maySupplyIndex && given > count then
      probe.restore
      continue
    unless given == count do
      let count := count - trailing
      let given := given - trailing
      let label := if withResult then m!"{written}" else m!"{callee}"
      let arity := m!"`{label}` takes {count} {if count == 1 then "parameter" else "parameters"}, \
        and {given} {if given == 1 then "argument is" else "arguments are"} written here"
      if given > count then throwErrorAt written arity
      let target ← if withResult then pure ((← Term.resolveId? written).getD callee) else pure callee
      let names ← parameterNames? target
      let mut missing : Array MessageData := #[]
      for index in [given:count] do
        missing := missing.push (← describeParameter parameters names index)
      throwErrorAt written "{arity}. {MessageData.joinSep missing.toList " and "} \
        {if count - given == 1 then "has" else "have"} no argument."
    let readArguments : TermElabM (Array Expr) := do
      let values ← readCallArguments parameters supplied argument
      if indexed then requireIndicesFixed head callee
      return values
    let some values ← if maySupplyIndex then observing? (withoutErrToSorry readArguments)
        else some <$> readArguments | do probe.restore; continue
    recordTaken callee
    let assignment ← callAssignment scope.ctx parameters values (open_ := family)
    let callee ← instantiateMVars callee
    let body ← mkAppM ``Syntax.Core.Phrase.call #[callee, assignment]
    let body := match name? with
      | some name => mkMData (KVMap.empty.setName callKey name)
          (mkMData (KVMap.empty.setNat callArityKey given) body)
      | none => body
    return some (body, view)
  return none

def elabValApp? (elabs : Elaborators) (scope : Scope) (head : Syntax) (arguments : Array Syntax)
    (expected? : Option Expr) : TermElabM (Option (Expr × Expr)) := do
  if arguments.size > depthLimit then
    throwErrorAt head "Church application exceeds the surface argument limit ({depthLimit})"
  if arguments.all (·.getKind == ``Parser.Term.namedArgument) then return none
  let named := arguments.filter (·.getKind == ``Parser.Term.namedArgument)
  let arguments := arguments.filter (·.getKind != ``Parser.Term.namedArgument)
  let head := if named.isEmpty then head else Syntax.mkApp ⟨head⟩ (named.map (⟨·⟩))
  let read (argumentsFirst : Bool) : TermElabM (Option (Expr × Expr)) := do
    let mut supplied : Array (Option Expr) := arguments.map fun _ => none
    let synthesized ← observing? (withoutErrToSorry (elabs.val scope head none))
    let function? ← match synthesized with
      | some function => pure (some function)
      | none =>
          do
            let domains ← arguments.mapM fun _ => freshTy
            if argumentsFirst then
              let some seeded ← observing? (do
                let mut seeded := supplied
                for index in [:arguments.size] do
                  unless (Numeral.numberSpelling? arguments[index]!).isSome do
                    seeded := seeded.set! index
                      (some (← elabs.val scope arguments[index]! (some domains[index]!)).1)
                pure seeded) | return none
              supplied := seeded
            let mut hint ← expected?.getDM freshTy
            for domain in domains.reverse do
              hint := mkApp2 (const ``Syntax.Type.Ty.arrow) domain hint
            let mut checked ← observing? (withoutErrToSorry (elabs.val scope head (some hint)))
            if checked.isNone &&
                argumentsFirst &&
                arguments.any (fun argument => (Numeral.numberSpelling? argument).isSome) then
              let some seeded ← observing? (do
                let mut seeded := supplied
                for index in [:arguments.size] do
                  if (Numeral.numberSpelling? arguments[index]!).isSome then
                    seeded := seeded.set! index
                      (some (← elabs.val scope arguments[index]! (some domains[index]!)).1)
                pure seeded) | return none
              supplied := seeded
              checked ← observing? (withoutErrToSorry (elabs.val scope head (some hint)))
            pure checked
    let some (function, functionTy) := function? | return none
    if function.isAppOf ``Syntax.Core.Val.literal then return none
    let mut resultTy := functionTy
    let mut domains : Array Expr := #[]
    for _ in arguments do
      if (← whnfR resultTy).isMVar then
        discard <| isDefEq resultTy (mkApp2 (const ``Syntax.Type.Ty.arrow) (← freshTy) (← freshTy))
      match (← whnfR resultTy).getAppFnArgs with
      | (``Syntax.Type.Ty.arrow, #[domain, result]) =>
        domains := domains.push domain
        resultTy := result
      | _ =>
        throwErrorAt head "this Church application has a value of type `{← ppTy resultTy}`, \
          which is not a function type"
    if let some expected := expected? then discard <| isDefEq resultTy expected
    let mut function := function
    for index in [:arguments.size] do
      let argument ← match supplied[index]! with
        | some argument => pure argument
        | none => pure (← elabs.val scope arguments[index]! (some domains[index]!)).1
      function ← mkAppM ``Syntax.Core.Val.app #[function, argument]
    return some (function, resultTy)
  let initial ← saveState
  let argumentsFirst ← match expected? with
    | none => pure true
    | some expected => do pure (← whnfR expected).isMVar
  let direct ← Term.observing (withoutErrToSorry (read argumentsFirst))
  match direct with
  | result@(.ok (some _) _) => return ← applyResult result
  | _ => pure ()
  initial.restore
  let reverse ← Term.observing (withoutErrToSorry (read (!argumentsFirst)))
  match reverse with
  | result@(.ok (some _) _) => return ← applyResult result
  | _ => pure ()
  initial.restore
  match direct, reverse with
  | .error failure _, _ | _, .error failure _ => throw failure
  | _, _ => return none

def combinatorBody (scope : Scope) (entries : List Expr) (argument : Syntax)
    (computation : Bool) : TermElabM (Scope × Syntax) := do
  let some (binders, body) ← liftMacroM (funBinders? argument entries.length computation)
    | throwErrorAt argument "this argument is read under {entries.length} more \
        {if entries.length == 1 then "binder" else "binders"}, so write it as \
        `fun … => …` naming {if entries.length == 1 then "it" else "them"}"
  let mut scope := scope
  for entry in entries.reverse, (name, annotation?) in binders do
    if let some annotation := annotation? then
      expectTy annotation m!"`{name.getId}`" (← elabScopedValueType scope annotation) entry
    scope ← scope.push name.getId entry name
  return (scope, body)

def combinatorScope (scope : Scope) (argument : Syntax) (place : Expr) (computation : Bool) :
    TermElabM (Scope × Syntax) := do
  if let some entries ← openEntries? place scope.ctx then
    return ← combinatorBody scope entries argument computation
  for dropped in [1:scope.binders.length + 1] do
    let binders := scope.binders.drop dropped
    if ← isDefEq place (ctxOf binders scope.base) then
      let bound := scope.binders.take dropped
      if mentionsSurfaceName { scope with binders := bound } argument then
        throwErrorAt argument "this argument is read in {← ppCtx place}, outside \
          {if dropped == 1 then "the innermost binder" else s!"the {dropped} innermost binders"} \
          here, and it mentions one of them"
      return ({ scope with binders }, argument)
  throwErrorAt argument "this argument is read in {← ppCtx place}, which is no part of \
    the context here, {← ppCtx scope.ctx}"

partial def combinatorSyntaxDemand (argument : Syntax) : TermElabM Bool := do
  let argument := unparen argument
  if isFunction argument then return false
  if argument.getKind == ``Parser.Term.proj then
    let child := unparen (argument.getArg 0)
    if child.isIdent then
      if let some (some term) ← observing? (Term.resolveId? child) then
        if (← viewType (← inferType term)).isSome then return true
    return ← combinatorSyntaxDemand child
  if let some (head, arguments) := appParts? argument then
    if head.isIdent then
      if let some (_, resolutions) ← observing? (Term.resolveName' head []) then
        if resolutions.isEmpty then return true
    return ← arguments.anyM combinatorSyntaxDemand
  if argument.getKind == ``Parser.Term.typeAscription then
    return ← combinatorSyntaxDemand (argument.getArg 1)
  return false

def combinatorLiteralDemand (argument : Syntax) : TermElabM Bool := do
  let (head, arguments?) := match appParts? argument with
    | some (head, arguments) => (head, some arguments)
    | none => (argument, none)
  unless head.isIdent do return false
  let some (some term) ← observing? (Term.resolveId? head) | return false
  let mut type ← inferType term
  if let some arguments := arguments? then
    let (parameters, infos, result) ← forallMetaTelescopeReducing type
    let positions := (List.range parameters.size).filter (infos[·]!.isExplicit)
    if arguments.any (·.getKind == ``Parser.Term.namedArgument) then return false
    unless arguments.size == positions.length do return false
    type := result
  let resolvedType ← instantiateMVars type
  if resolvedType.hasExprMVar then return false
  if (← literalTypeOfLean? resolvedType).isSome ||
      (← Leaf.leafOfCarrier? resolvedType).isSome then return true
  return (← whnfR resolvedType).isAppOf ``Fin

def combinatorObjectDemand (argument : Syntax) : TermElabM Bool := do
  let argument := unparen argument
  if isFunction argument || argument.getKind == ``Parser.Term.do then return true
  if let `(pure $_) := argument then return true
  if (Numeral.numberSpelling? argument).isSome || argument.isStrLit?.isSome then return true
  if ← combinatorLiteralDemand argument then return true
  if argument.getKind == ``Parser.Term.typeAscription && (argument.getArg 3).getNumArgs == 1 then
    let annotation := (argument.getArg 3).getArg 0
    if Syntax.Notation.dotted annotation then return true
    let expanded : Term := ⟨← Syntax.Type.Glyph.settledReading (← liftMacroM (typeSyntax annotation))⟩
    let head := (appParts? expanded).map (·.1) |>.getD expanded.raw
    if head.isIdent then
      if let some (some term) ← observing? (Term.resolveId? head) then
        let (_, _, type) ← forallMetaTelescopeReducing (← inferType term)
        if (← whnfR type).isConstOf ``Syntax.Type.Ty then return true
  return isCombinatorObjectSyntax argument

def combinatorDemand (scope : Scope) (head : Syntax) (arguments : Array Syntax) (value : Bool) :
    TermElabM Bool := do
  if !head.isIdent || scope.shadowsHead head then return false
  let state ← saveState
  let candidate ← observing? do
    let some function ← Term.resolveId? head | return false
    let (parameters, infos, result) ← forallMetaTelescopeReducing (← inferType function)
    let some (_, view) ← viewType result | return false
    unless (match view with | .val _ => value | .code .. => !value | _ => false) do
      return false
    let named := arguments.filter (·.getKind == ``Parser.Term.namedArgument)
    let named := named.foldl (init := ({} : Std.HashSet Name)) fun names argument =>
      names.insert (argument.getArg 1).getId
    let positions ← ((List.range parameters.size).filter (infos[·]!.isExplicit)).filterM
      fun position => do
        let declaration ← parameters[position]!.mvarId!.getDecl
        return !named.contains declaration.userName
    let arguments := arguments.filter (·.getKind != ``Parser.Term.namedArgument)
    unless arguments.size <= positions.length do return false
    for position in positions.drop arguments.size do
      let type ← inferType parameters[position]!
      unless type.isOptParam || type.isAutoParam do return false
    let mut objects := false
    for position in positions do
      let type ← inferType parameters[position]!
      if (← viewType type).isSome || (← whnfR type).isAppOf ``Syntax.Core.Var then objects := true
    unless objects do return false
    for (position, argument) in positions.zip arguments.toList do
      if mentionsSurfaceName scope argument then return true
      if ← combinatorSyntaxDemand argument then return true
      if (← viewType (← inferType parameters[position]!)).isSome then
        if ← combinatorObjectDemand argument then return true
    return false
  state.restore
  return candidate.getD false

def elabCombinatorArgument (elabs : Elaborators) (scope : Scope) (argument : Syntax)
    (type : Expr) : TermElabM Expr := do
  let view ← viewType type
  let isVariable := view.isNone && (← whnfR type).isAppOf ``Syntax.Core.Var
  let differentContext ← match view with
    | some (place, .val _) | some (place, .code ..) => not <$> isDefEq place scope.ctx
    | _ => pure false
  let hostTerm := withScopedQuotes scope argument fun term =>
    Term.withSynthesize (elabTermEnsuringType term (some type))
  if (differentContext || isVariable) && !isFunction (unparen argument) &&
      !mentionsSurfaceName scope argument then
    if let some term ← observing? (withoutErrToSorry hostTerm) then
      recordTaken term
      return term
  match view with
  | some (place, .val ty) =>
    let (inner, body) ← combinatorScope scope argument place false
    return (← elabs.val inner body (some ty)).1
  | some (place, .code grade ty) =>
    let (inner, body) ← combinatorScope scope argument place true
    let (term, actual, actualTy) ← elabs.code inner body (some ty)
    expectTy argument m!"this argument's result" actualTy ty
    let (term, actual) ← atOpaqueGrade scope term actual grade
    unless ← isDefEq actual grade do
      throwErrorAt argument "this argument has grade `{← ppGrade actual}`, and the function \
        takes `{← ppGrade grade}`"
    if let binder :: others := inner.binders then
      if others.length ≥ scope.binders.length then return parameterBody binder.name term
    return term
  | _ =>
    if isVariable then
      let found := if argument.isIdent then
          scope.binders.findIdx? (·.name == argument.getId.eraseMacroScopes)
        else none
      let some position := found
        | throwErrorAt argument "this parameter is a `Var`, so its argument is a λCh variable"
      let (reference, _) ← mkVar scope position
      unless ← isDefEq type (← inferType reference.appArg!) do
        throwErrorAt argument "this variable does not have the type the function takes,{indentExpr type}"
      return reference.appArg!
    rejectSurfaceNames scope argument
    hostTerm

def readCombinator? (elabs : Elaborators) (scope : Scope) (head : Syntax) (arguments : Array Syntax)
    (expected? : Option Expr) (value : Bool) (early : Bool) :
    TermElabM (Option (Expr × View)) := do
  let named := arguments.filter (·.getKind == ``Parser.Term.namedArgument)
  let arguments := arguments.filter (·.getKind != ``Parser.Term.namedArgument)
  for index in named do
    rejectSurfaceNames scope (index.getArg 3)
  let probe ← saveState
  let refuse : TermElabM (Option (Expr × View)) := do
    if early then
      throwErrorAt head "this host builder does not take these arguments in the context here"
    probe.restore
    return none
  let rawFunction? : Option Expr ← if head.isIdent then do
    pure ((← observing? (Term.resolveId? head)).getD none)
  else pure none
  let elaborate := match rawFunction? with
    | some function => pure function
    | none =>
        withoutErrToSorry (withTheReader Term.Context
          (fun context => { context with ignoreTCFailures := true })
          (withScopedQuotes scope (Syntax.mkApp ⟨head⟩ (named.map (⟨·⟩))) fun applied =>
            elabTerm applied none))
  let some function ← if early then some <$> elaborate else observing? elaborate | refuse
  let (parameters, infos, result) ← forallMetaTelescopeReducing (← inferType function)
  let mut supplied : Std.HashSet Nat := {}
  if rawFunction?.isSome then
    let mut positions : Std.HashMap Name Nat := {}
    for position in [:parameters.size] do
      positions := positions.insert (← parameters[position]!.mvarId!.getDecl).userName position
    for argument in named do
      let name := (argument.getArg 1).getId
      let some position := positions[name]?
        | throwErrorAt argument "this host builder has no parameter named `{name}`"
      if supplied.contains position then
        throwErrorAt argument "the argument `{name}` is supplied more than once"
      let parameter := parameters[position]!
      let type ← instantiateMVars (← inferType parameter)
      let term ← withScopedQuotes scope (argument.getArg 3) fun argument =>
        Term.withSynthesize (elabTermEnsuringType argument (some type))
      unless ← isDefEq parameter term do
        throwErrorAt argument "this named argument does not have the type the function takes,{indentExpr type}"
      supplied := supplied.insert position
  let positions := (List.range parameters.size).filter fun position =>
    infos[position]!.isExplicit && !supplied.contains position
  unless arguments.size <= positions.length do return ← refuse
  for position in positions.drop arguments.size do
    let type ← inferType parameters[position]!
    unless type.isOptParam || type.isAutoParam do return ← refuse
  let some (context, view) ← viewType result | refuse
  let wanted := match view with
    | .val _ => value
    | .code .. => !value
    | _ => false
  unless wanted do return ← refuse
  let mut objects := 0
  for position in positions do
    let type ← inferType parameters[position]!
    if (← viewType type).isSome || (← whnfR type).isAppOf ``Syntax.Core.Var then objects := objects + 1
  if objects == 0 then return ← refuse
  unless ← isDefEq context scope.ctx do return ← refuse
  if let (some expected, .val ty) := (expected?, view) then discard <| isDefEq ty expected
  if let (some expected, .code _ ty) := (expected?, view) then discard <| isDefEq ty expected
  for (position, argument) in positions.zip arguments.toList do
    let parameter := parameters[position]!
    let type ← instantiateMVars (← inferType parameter)
    let term ← elabCombinatorArgument elabs scope argument type
    unless ← isDefEq parameter term do
      throwErrorAt argument "this argument does not have the type the function takes,{indentExpr type}"
  for parameter in parameters do
    if !(← parameter.mvarId!.isAssigned) then
      if let some defaultValue := (← inferType parameter).getOptParamDefault? then
        discard <| isDefEq parameter defaultValue
  for (parameter, info) in parameters.zip infos do
    if info.isInstImplicit && !(← parameter.mvarId!.isAssigned) then
      let instance_ ← synthInstance (← instantiateMVars (← inferType parameter))
      discard <| isDefEq parameter instance_
  for parameter in parameters do
    if !(← parameter.mvarId!.isAssigned) then
      let type ← instantiateMVars (← inferType parameter)
      if let some (.const tactic _) := type.getAutoParamTactic? then
        let .ok syntax_ := evalSyntaxConstant (← getEnv) (← getOptions) tactic
          | throwErrorAt head "this host builder's default tactic cannot be read"
        let block ← `(by $(⟨syntax_⟩))
        let defaultValue ← Term.withSynthesize (elabTermEnsuringType block (some type))
        discard <| isDefEq parameter defaultValue
  synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars (mkAppN function parameters)
  if scope.inference.isNone && term.hasExprMVar then
    throwErrorAt head "`{head}` has an implicit argument these arguments do not fix. Name it, \
      as in `{head} (x := …)`."
  let some (_, view) ← viewType (← inferType term) | refuse
  if rawFunction?.isSome && function.isFVar then addTermInfo' head function
  recordTaken function
  return some (term, view)

def elabCombinator? (elabs : Elaborators) (scope : Scope) (head : Syntax) (arguments : Array Syntax)
    (expected? : Option Expr) (value : Bool) (early : Bool := false) :
    TermElabM (Option (Expr × View)) := do
  if arguments.size > depthLimit then
    throwErrorAt head "Church call exceeds the surface argument limit ({depthLimit})"
  if scope.shadowsHead head then return none
  let read := readCombinator? elabs scope head arguments expected? value early
  if early then
    unless ← combinatorDemand scope head arguments value do return none
    return ← read
  if arguments.any (fun arg => mentionsSurfaceName scope arg || isFunction (unparen arg)) then
    return ← read
  return (← observing? (withoutErrToSorry read)).join

def elabPrim (elabs : Elaborators) (scope : Scope) (ref : Syntax) (arguments : Array Syntax) :
    TermElabM (Expr × Expr × Expr) := do
  if arguments.isEmpty then throwErrorAt ref "`prim` names a primitive, as in `prim .uniform`"
  let primitive ← withScopedQuotes scope arguments[0]! fun primitive =>
    elabTermEnsuringType primitive (some (const ``Syntax.Core.Prim))
  let primitive ← instantiateMVars primitive
  let mut telescope ← whnfR (mkApp (const ``Syntax.Core.Prim.parameters) primitive)
  let mut types : Array Expr := #[]
  for _ in [0:depthLimit] do
    match telescope.getAppFnArgs with
    | (``List.cons, #[_, ty, rest]) =>
        types := types.push ty
        telescope ← whnfR rest
    | _ => break
  let given := arguments.size - 1
  unless given == types.size do
    throwErrorAt ref "this primitive takes {types.size} \
      {if types.size == 1 then "argument" else "arguments"}, and {given} \
      {if given == 1 then "is" else "are"} written here"
  let mut values : Array Expr := #[]
  for position in [0:types.size] do
    let (value, _) ← elabs.val scope arguments[position + 1]! (some types[position]!)
    values := values.push value
  let mut tuple ← mkAppOptM ``Syntax.Core.Phrase.argsNil #[some scope.ctx]
  for value in values.reverse do
    tuple ← mkAppM ``Syntax.Core.Phrase.argsCons #[value, tuple]
  let term ← mkAppM ``Syntax.Core.Code.prim #[primitive, tuple]
  let grade ← whnfR (mkApp (const ``Syntax.Core.Prim.grade) primitive)
  let result ← whnfR (mkApp (const ``Syntax.Core.Prim.result) primitive)
  return (term, grade, result)

def surfaceDrawValues (binders : Array Expr) (infos : Array BinderInfo) : MetaM (Array Nat) := do
  let mut values : Array Nat := #[]
  for index in [0:binders.size] do
    if infos[index]!.isExplicit then
      if let some (_, .val _) ← viewType (← inferType binders[index]!) then
        values := values.push index
  return values

def elabSurfaceDraw (elabs : Elaborators) (scope : Scope) (ref : Syntax) (surface constant : Name)
    (arguments : Array Syntax) («given» : Array (Option (Expr × Expr)) := #[]) :
    TermElabM (Expr × Expr × Expr) := do
  let callee ← mkConstWithFreshMVarLevels constant
  let (binders, infos, _) ← forallMetaTelescopeReducing (← inferType callee)
  let values ← surfaceDrawValues binders infos
  unless values.size == arguments.size do
    throwErrorAt ref "`{surface}` takes {values.size} values, and {arguments.size} are written"
  for position in [0:values.size] do
    let index := values[position]!
    let argument := arguments[position]!
    let binder := binders[index]!
    let some (_, .val expected) ← viewType (← inferType binder) | unreachable!
    let (value, ty) ← match given[position]?.join with
      | some read => pure read
      | none =>
        match ← observing? (elabs.val scope argument (some expected)) with
        | some elaborated => pure elaborated
        | none => elabs.val scope argument none
    unless ← isDefEq (← inferType binder) (← inferType value) do
      let declared ← forallTelescopeReducing (← inferType callee) fun parameters _ => do
        let some (_, .val declared) ← viewType (← inferType parameters[index]!)
          | return m!"a value"
        return m!"`{← ppTy declared}`"
      throwErrorAt argument "`{surface}` takes a value of type {declared}, and this has type \
        `{← ppTy (← instantiateMVars ty)}`"
    unless ← isDefEq binder value do
      throwErrorAt argument "`{surface}` does not take this value"
  for index in [0:binders.size] do
    if infos[index]!.isInstImplicit then
      let type ← instantiateMVars (← inferType binders[index]!)
      let some instance_ ← observing? (synthInstance type)
        | throwErrorAt ref "`{surface}` needs an instance of `{type}`, and none is found"
      unless ← isDefEq binders[index]! instance_ do
        throwErrorAt ref "`{surface}` needs an instance of `{type}`, and none is found"
  for index in [0:binders.size] do
    if !values.contains index && (← instantiateMVars binders[index]!).isMVar then
      throwErrorAt ref "`{surface}` leaves an argument of `{constant}` undetermined"
  let term ← instantiateMVars (mkAppN callee binders)
  let some (_, .code grade result) ← viewType (← inferType term)
    | throwErrorAt ref "`{surface}` is registered for `{constant}`, which is not a computation"
  return (term, grade, result)

def surfaceDrawFits (constant : Name) (values : Array (Expr × Expr)) : MetaM Bool := do
  let callee ← mkConstWithFreshMVarLevels constant
  let (binders, infos, _) ← forallMetaTelescopeReducing (← inferType callee)
  let positions ← surfaceDrawValues binders infos
  unless positions.size == values.size do return false
  for (index, (value, _)) in positions.zip values do
    unless ← isDefEq (← inferType binders[index]!) (← inferType value) do return false
  return true

def surfaceDrawTypes (constant : Name) : MetaM MessageData := do
  forallTelescopeReducing (← getConstInfo constant).type fun parameters _ => do
    let mut written : Array MessageData := #[]
    for parameter in parameters do
      if (← parameter.fvarId!.getBinderInfo).isExplicit then
        if let some (_, .val ty) ← viewType (← inferType parameter) then
          written := written.push m!"`{← ppTy (← whnfR ty)}`"
    return MessageData.joinSep written.toList ", "

def elabOverloadedDraw (elabs : Elaborators) (scope : Scope) (ref head : Syntax) (surface : Name)
    (constants : List Name) (arguments : Array Syntax) : TermElabM (Expr × Expr × Expr) := do
  let sorted := constants.toArray.qsort (·.toString < ·.toString)
  for first in [0:sorted.size] do
    for second in [first + 1:sorted.size] do
      if ← Draw.drawsOverlap sorted[first]! sorted[second]! then
        let listed := ", ".intercalate (sorted.map fun constant => s!"`{constant}`").toList
        throwErrorAt head "`{surface}` names more than one draw: {listed}"
  let mut described : Array MessageData := #[]
  for constant in sorted do
    described := described.push m!"{← surfaceDrawTypes constant} (`{constant}`)"
  let candidates := MessageData.joinSep described.toList " or "
  let start ← saveState
  let mut read : Array (Option (Expr × Expr)) := #[]
  for argument in arguments do
    if (Numeral.numberSpelling? argument).isSome then read := read.push none
    else read := read.push (← observing? (elabs.val scope argument none))
  let mut readTypes : Option MessageData := none
  if read.all Option.isSome then
    let values := read.filterMap id
    let mut fitting : Array Name := #[]
    for constant in sorted do
      if ← withoutModifyingState (surfaceDrawFits constant values) then
        fitting := fitting.push constant
    if let #[constant] := fitting then
      return ← elabSurfaceDraw elabs scope ref surface constant arguments read
    let mut types : Array MessageData := #[]
    for (_, ty) in values do
      types := types.push m!"`{← ppTy (← instantiateMVars ty)}`"
    readTypes := some (MessageData.joinSep types.toList ", ")
  start.restore
  let mut readings : Array (TermElabResult (Expr × Expr × Expr)) := #[]
  for constant in sorted do
    match ← Term.observing (elabSurfaceDraw elabs scope ref surface constant arguments) with
    | reading@(.ok ..) => readings := readings.push reading
    | .error .. => pure ()
  if let #[reading] := readings then return ← applyResult reading
  let own := match readTypes with
    | some types => m!" On their own they read as {types}."
    | none => m!""
  if readings.isEmpty then
    throwErrorAt ref "`{surface}` takes {candidates}, and these values read as none of \
      them.{own} Ascribe them a type one of the draws takes."
  throwErrorAt ref "`{surface}` takes {candidates}, and these values read as more than one of \
    them.{own} Ascribe their type to pick one."

def elabSplice (elabs : Elaborators) (scope : Scope) (stx : Syntax) :
    TermElabM (Expr × Expr × Expr) := do
  if mentionsSurfaceName scope stx then
    if let some (_, ty) ← observing? (elabs.val scope stx none) then
      throwErrorAt stx "a computation is needed here, but this is a value of type \
        `{← ppTy ty}`. Write `return …` to make it one."
  rejectSurfaceNames scope stx
  let hint := mkCodeType scope.ctx (← freshGrade) (← freshTy)
  let term ← withScopedQuotes scope stx fun stx => elabTerm stx (some hint)
  synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars term
  let type ← inferType term
  match ← viewType type with
  | some (context, .code grade ty) =>
      recordTaken term
      return (← weakenInto scope stx term context, grade, ty)
  | some (_, .val ty) =>
      throwErrorAt stx "a computation is needed here, but this is a value of type \
      `{← ppTy ty}`. Write `return …` to make it one."
  | _ =>
      throwErrorAt stx "a computation is needed here, but this Lean term has type{indentExpr type}"

def declaredConstructor? (head : Syntax) :
    TermElabM (Option (Syntax.Declared.Store.Block × Syntax.Declared.Store.Constructor)) := do
  unless head.isIdent do return none
  let env ← getEnv
  for (name, projections) in ← resolveGlobalName head.getId do
    if projections.isEmpty then
      if let some found := Syntax.Declared.Store.constructor? env name then return some found
  return none

def declaredAlternativeConstructors (alternatives : Array (Syntax × Array Syntax × Syntax))
    (bindWhole? : Option (Syntax → Syntax → TermElabM Syntax) := none) :
    TermElabM (Option (Syntax.Declared.Store.Block ×
      Array (Syntax.Declared.Store.Constructor × Array Syntax × Syntax))) := do
  let mut block? : Option Syntax.Declared.Store.Block := none
  let mut resolved := #[]
  for h : position in [0:alternatives.size] do
    let (head, binders, body) := alternatives[position]
    if let some block := block? then
      if binders.isEmpty && (head.getKind == ``Parser.Term.hole ||
          (head.isIdent && (← declaredConstructor? head).isNone)) then
        unless position + 1 == alternatives.size do
          throwErrorAt head "a catch-all alternative comes last: it takes each constructor the \
            alternatives before it leave out"
        let sorts := (resolved.map (·.1.sort)).toList.eraseDups
        let missing := sorts.flatMap fun sort =>
          (block.constructors[sort]!.filter fun constructor =>
            !resolved.any (·.1.name == constructor.name)).toList
        if missing.isEmpty then
          throwErrorAt head "every constructor has an alternative before this one, so it is \
            never taken"
        let body ← if head.isIdent then
            let some bindWhole := bindWhole?
              | throwErrorAt head "a catch-all alternative here binds no name. Write `_`."
            bindWhole head body
          else pure body
        for constructor in missing do
          resolved := resolved.push (constructor,
            constructor.arguments.map fun _ => mkNode ``Parser.Term.hole #[mkAtom "_"], body)
        continue
    let some (block, constructor) ← declaredConstructor? head
      | if block?.isNone then return none
        else throwErrorAt head "`{head}` is not a constructor of `{block?.get!.name}`"
    if let some known := block? then
      unless known.name == block.name do
        throwErrorAt head "`{head}` is a constructor of `{block.name}`, not of `{known.name}`"
    block? := some block
    resolved := resolved.push (constructor, binders, body)
  return block?.map (·, resolved)

def isDeclaredMatch (stx : Syntax) : TermElabM Bool := do
  let some (_, alternatives) := declaredMatchParts? stx | return false
  return (← declaredAlternativeConstructors alternatives (some fun _ body => pure body)).isSome

def formKey (scope : Scope) (position : Registry.Provenance.FormPosition) (stx : Syntax) :
    TermElabM Registry.Provenance.FormKey := do
  if position == .statement then return { position, kind := stx.getKind, head := statementHead stx }
  if position == .value &&
      stx.getKind == choiceKind &&
      stx.getArgs.any (·.getKind == ``Parser.Term.structInst) then
    return { position, kind := ``Parser.Term.structInst }
  if position == .value && (Numeral.numberSpelling? stx).isSome then
    return { position, kind := `literal }
  let some head := headName? stx | return { position, kind := stx.getKind }
  let arguments := if stx.isIdent then #[] else (stx.getArg 1).getArgs
  let arity := if head == `fold then
      (arguments.filter (·.getKind != ``Parser.Term.namedArgument)).size
    else arguments.size
  if scope.shadowsHead stx then
    return { position, kind := stx.getKind, head := Registry.Provenance.FormKey.binderHead }
  let env ← getEnv
  let declared := (← resolveGlobalName head).any fun (name, fields) =>
    fields.isEmpty && Registry.Provenance.chDeclaredAttribute.hasTag env name
  if declared then
    return { position, kind := stx.getKind, head := Registry.Provenance.FormKey.declaredHead }
  if Draw.isSurfaceDraw env head then
    return { position, kind := stx.getKind, head := Registry.Provenance.FormKey.drawHead }
  let headSyntax := if stx.isIdent then stx else stx.getArg 0
  if (← declaredConstructor? headSyntax).isSome then
    return { position, kind := stx.getKind, head := Registry.Provenance.FormKey.constructorHead }
  return { position, kind := stx.getKind, head, arity }

def markForm (scope : Scope) (position : Registry.Provenance.FormPosition) (stx : Syntax) :
    TermElabM Unit := do
  unless Registry.Provenance.outsideLibrary (← getMainModule) && writtenForm stx do return
  let declaration := (← getDeclName?).getD .anonymous
  let key ← formKey scope position stx
  if (Registry.Provenance.formMarks.getState (← getEnv)).contains (declaration, key) then return
  let (start, stop) := match stx.getRange? with
    | some range => (range.start.byteIdx, range.stop.byteIdx)
    | none => (0, 0)
  modifyEnv (Registry.Provenance.formMarks.addEntry · { declaration, key, start, stop })

end RePPL.Ch.Surface.Core

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
