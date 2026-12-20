module
public import RePPL.Api
public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Ch.Surface.Core.Syntax
public import RePPL.Ch.Surface.Core.Scope
public import RePPL.Ch.Surface.Core.Literals
public import RePPL.Ch.Surface.Core.Calls
public import RePPL.Ch.Surface.Core.Elab
public meta import Lean.Elab.Command
public meta import Lean.Compiler.InlineAttrs
public meta import Lean.Compiler.NoncomputableAttr
public meta import Lean.Compiler.ExternAttr
public meta import Lean.Compiler.ImplementedByAttr
public meta import Lean.Compiler.CSimpAttr
public meta import Lean.Compiler.Old
import Lean.Elab.Command

public import RePPL.Ch.Syntax.Countable
public import RePPL.Ch.Syntax.FirstOrderDecision
public import RePPL.Ch.Registry.Spelling
public import RePPL.Ch.Syntax.Notation
public import RePPL.Ch.Syntax.Declared.Store
public import RePPL.Ch.Surface.Expand
public import RePPL.Ch.Surface.Leaf
public import RePPL.Ch.Surface.Numeral
public import RePPL.Ch.Surface.Reflect
public import RePPL.Ch.Surface.Draw
public import RePPL.Ch.Syntax.Shape
public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Syntax.Decrease
public import RePPL.Ch.Syntax.Binding.Substitution
public import RePPL.Ch.Syntax.KeyCompare
meta import Trust.Claim
public meta import RePPL.Ch.Surface.Core.Syntax
public meta import RePPL.Ch.Surface.Core.Scope
public meta import RePPL.Ch.Surface.Core.Literals
public meta import RePPL.Ch.Surface.Core.Calls
public meta import RePPL.Ch.Surface.Core.Elab
public meta import RePPL.Ch.Registry.Spelling
public meta import RePPL.Ch.Syntax.Declared.Store
public meta import RePPL.Ch.Surface.Expand
public meta import RePPL.Ch.Surface.Leaf
public meta import RePPL.Ch.Surface.Numeral
public meta import RePPL.Ch.Surface.Reflect
public meta import RePPL.Ch.Surface.Draw

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Ch.Surface.Core

open Lean Elab Term Meta

@[term_elab chTerm, term_elab chInferred] meta def elabChTerm : TermElab := elabChTermWith ({} : Forms).surface

@[term_elab chRecursive] meta def elabChRecursive : TermElab := fun stx expectedType? =>
  withTheReader Core.Context
    (fun context => { context with options := context.options.set recursionKey (stx.getArg 1).getId })
    (elabTerm (stx.getArg 2) expectedType?)

@[term_elab chFamily] meta def elabChFamily : TermElab := elabChFamilyImpl

@[term_elab chParameters] meta def elabChParameters : TermElab := fun stx expectedType? => do
  let mut declared := Name.anonymous
  for name in ((stx.getArg 1).getArg 1).getSepArgs do
    declared := Name.mkStr declared
      (if (name.getArg 0).isIdent then (name.getArg 0).getId.eraseMacroScopes.toString else "_")
  return mkMData (KVMap.empty.setName parameterKey declared)
    (← elabTerm (stx.getArg 2) expectedType?)

open Lean Elab Command in
meta def lazyCodegenAllowed (declaration : Syntax) : CommandElabM Bool := do
  unless declaration.getKind == ``Parser.Command.declaration do return false
  let modifiers := declaration.getArg 0
  let scope ← getScope
  if scope.isMeta || explicitCodegenModifier modifiers then return false
  let scopeAttrs := scope.attrs.toArray.filterMap fun attr => attrInstanceName attr.raw
  if scopeAttrs.any explicitCodegenAttr then return false
  let env ← getEnv
  unless env.header.isModule do return true
  let isPublic := match modifierVisibility modifiers with
    | .private => false
    | .public => true
    | .regular => scope.isPublic
  if !isPublic then return true
  let declAttrs := modifierAttrNames modifiers
  let hasNoExpose := declAttrs.contains `no_expose || scopeAttrs.contains `no_expose
  let hasExpose := declAttrs.contains `expose || scopeAttrs.contains `expose
  return hasExpose && !hasNoExpose

open Lean Elab Command in
meta def resolvedDeclaredName? (declaration : Syntax) : CommandElabM (Option Name) := do
  let some raw := declarationShortName? declaration | return none
  let ns ← getCurrNamespace
  let base :=
    if (`_root_).isPrefixOf raw then raw.replacePrefix `_root_ .anonymous
    else ns ++ raw
  let env ← getEnv
  let scope ← getScope
  let modifiers := declaration.getArg 0
  let isPublic := match modifierVisibility modifiers with
    | .private => false
    | .public => true
    | .regular => !env.header.isModule || scope.isPublic
  return some (if isPublic then base else mkPrivateName env base)

meta def uncompiledConstant (env : Environment) (name : Name) : Bool :=
  !(name == ``Quot.mk || name == ``Quot.lift) &&
    !isExtern env name &&
    (Compiler.getImplementedBy? env name).isNone &&
    !(Compiler.CSimp.ext.getState env).map.contains name &&
    (isNoncomputable env name || isNoncomputable env (Compiler.mkUnsafeRecName name) ||
      getOriginalConstKind? env name == some .axiom)

meta def isInspectableMacroInline (env : Environment) (name : Name) : Bool :=
  Compiler.hasMacroInlineAttribute env name &&
    !RePPL.Ch.Registry.Provenance.chDeclaredAttribute.hasTag env name

meta partial def mayReachUncompiled (env : Environment) (seen : NameSet) (name : Name) :
    Bool × NameSet :=
  if uncompiledConstant env name then (true, seen)
  else if seen.contains name || !isInspectableMacroInline env name then (false, seen)
  else
    let seen := seen.insert name
    match env.find? name with
    | some (.defnInfo info) =>
      info.value.getUsedConstants.foldl (init := (false, seen)) fun (found, seen) used =>
        if found then (true, seen) else mayReachUncompiled env seen used
    | _ => (false, seen)

meta partial def usesUncompiledDataLoop (env : Environment)
    (visited : IO.Ref (Std.HashSet Expr)) (visitedConsts : IO.Ref NameSet)
    (e : Expr) : MetaM (Option Name) := do
  match e with
  | .bvar .. | .fvar .. | .mvar .. | .sort .. | .lit .. | .forallE .. => return none
  | _ =>
    if (← visited.get).contains e then return none
    visited.modify (·.insert e)
    let ty ← inferType e
    if (← isProp ty) || (← isTypeFormerType ty) then return none
    match e with
    | .mdata _ inner | .proj _ _ inner =>
      usesUncompiledDataLoop env visited visitedConsts inner
    | .lam name domain body info =>
      withLocalDecl name info domain fun fvar =>
        usesUncompiledDataLoop env visited visitedConsts (body.instantiate1 fvar)
    | .letE name type value body _ =>
      if let some found ← usesUncompiledDataLoop env visited visitedConsts value then
        return some found
      withLetDecl name type value fun fvar =>
        usesUncompiledDataLoop env visited visitedConsts (body.instantiate1 fvar)
    | .const name us =>
      if uncompiledConstant env name then return some name
      if isInspectableMacroInline env name && !(← visitedConsts.get).contains name then
        visitedConsts.modify (·.insert name)
        if let some info@(.defnInfo _) := env.find? name then
          let body := info.instantiateValueLevelParams! us
          return ← withLCtx {} {} <| usesUncompiledDataLoop env visited visitedConsts body
      return none
    | .app .. =>
      e.withApp fun fn args => do
        match fn with
        | .const name us =>
          if uncompiledConstant env name then return some name
          if isInspectableMacroInline env name && !(← visitedConsts.get).contains name then
            visitedConsts.modify (·.insert name)
            if let some info@(.defnInfo _) := env.find? name then
              let body := info.instantiateValueLevelParams! us
              if let some found ← withLCtx {} {} <|
                  usesUncompiledDataLoop env visited visitedConsts body then
                return some found
          if name == ``Eq.rec || name == ``Eq.ndrec || name == ``HEq.rec || name == ``HEq.ndrec then
            let arity := if name == ``Eq.rec || name == ``Eq.ndrec then 6 else 7
            if let some minor := args[3]? then
              if let some found ← usesUncompiledDataLoop env visited visitedConsts minor then
                return some found
            for idx in [arity:args.size] do
              if let some found ← usesUncompiledDataLoop env visited visitedConsts args[idx]! then
                return some found
            return none
          if name == ``Eq.recOn || name == ``HEq.recOn then
            let arity := if name == ``Eq.recOn then 6 else 7
            let minorPos := if name == ``Eq.recOn then 5 else 6
            if let some minor := args[minorPos]? then
              if let some found ← usesUncompiledDataLoop env visited visitedConsts minor then
                return some found
            for idx in [arity:args.size] do
              if let some found ← usesUncompiledDataLoop env visited visitedConsts args[idx]! then
                return some found
            return none
          let skip := match env.find? name with
            | some (.ctorInfo info) => info.numParams
            | _ => 0
          for idx in [skip:args.size] do
            if let some found ← usesUncompiledDataLoop env visited visitedConsts args[idx]! then
              return some found
          return none
        | _ =>
          if let some found ← usesUncompiledDataLoop env visited visitedConsts fn then
            return some found
          for arg in args do
            if let some found ← usesUncompiledDataLoop env visited visitedConsts arg then
              return some found
          return none
    | _ => return none

meta def usesUncompiledData (env : Environment) (expr : Expr) : MetaM (Option Name) := do
  let visited ← IO.mkRef ({} : Std.HashSet Expr)
  let visitedConsts ← IO.mkRef ({} : NameSet)
  usesUncompiledDataLoop env visited visitedConsts expr

open Lean Elab Command in
meta def propagateNoncomputable (declName : Name) (ref : Syntax) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  if isNoncomputable env declName then return
  let some (.defnInfo info) := env.find? declName | return
  let (mayReach, _) :=
    info.value.getUsedConstants.foldl (init := (false, ({} : NameSet))) fun (found, seen) used =>
      if found then (true, seen) else mayReachUncompiled env seen used
  unless mayReach do return
  let some offending ← liftTermElabM <| withEnv env <| usesUncompiledData env info.value | return
  modifyEnv (addNoncomputable · declName)
  unless (← getScope).isNoncomputable do
    let msg :=
      if isNoncomputable env offending ||
          isNoncomputable env (Compiler.mkUnsafeRecName offending) then
        m!"failed to compile definition, consider marking it as 'noncomputable' because it depends on '{.ofConstName offending}', which is 'noncomputable'"
      else
        m!"`{offending}` not supported by code generator; consider marking definition as `noncomputable`"
    logErrorAt ref msg

open Lean Elab Command in
meta def elabRefusable (expand : Macro) : CommandElab := fun stx => do
  let expanded ← liftMacroM (expand stx)
  let lazy ← lazyCodegenAllowed expanded
  let target ← if lazy then liftMacroM (markMacroInline expanded) else pure expanded
  let errors (log : MessageLog) : Nat := log.toList.countP (·.severity == .error)
  let before ← get
  withMacroExpansion stx target <| elabCommand target
  let after ← get
  if errors after.messages == errors before.messages then
    if lazy then
      if let some declName ← resolvedDeclaredName? expanded then
        propagateNoncomputable declName stx
    return
  set { before with messages := after.messages }
  elabCommand (markNoncomputable expanded)
  modify fun state => { state with messages := after.messages, infoState := after.infoState }

open Lean Elab Command in
@[command_elab chOpenDeclaration, command_elab chInferredDeclaration] meta def elabOpenDeclaration : CommandElab :=
  elabRefusable expandOpenDeclaration

open Lean Elab Command in
@[command_elab chDeclaration] meta def elabDeclaration : CommandElab :=
  elabRefusable expandDeclaration

end RePPL.Ch.Surface.Core
