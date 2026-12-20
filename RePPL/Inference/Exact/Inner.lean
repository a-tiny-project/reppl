module

public import RePPL.Inference.Exact.Encoded.Inner
public import RePPL.Inference.Exact.Inner.Client
public import RePPL.Inference.Exact.Inner.Positive
public import RePPL.Inference.Exact.Enumerate.ListCarrier
public import RePPL.Inference.Exact.Enumerate.DiscreteReader
public import RePPL.Inference.Exact.Enumerate.Walk
public import RePPL.Inference.Exact.Enumerate.Pick
public import RePPL.Inference.Exact.Enumerate.Call
public import RePPL.Inference.Exact.Rows.Enumerate
public import RePPL.Ch.Surface
public meta import RePPL.Inference.Exact.Encoded.Inner
public meta import RePPL.Meta.Kernel
public meta import RePPL.Inference.Exact.Enumerate.DiscreteReader
public meta import RePPL.Inference.Exact.Enumerate.Walk
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

public meta section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Inner

open Lean Elab Term Meta RePPL.Ch.Surface RePPL.Ch.Surface.Core RePPL.Ch.Surface.Derived

def decided (check : Expr) : MetaM Bool := do
  ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) check (Lean.mkConst ``Bool.true))

def innerLaw (law : Syntax) : TermElabM (Name × List Expr × Expr × Expr × Array Syntax) := do
  let law := if law.isOfKind ``Parser.Term.paren then law[1] else law
  let (head, arguments) :=
    if law.isOfKind ``Parser.Term.app then (law[0], law[1].getArgs) else (law, #[])
  unless head.isIdent do throwErrorAt law "inner value: name a registered program here"
  let name ← realizeGlobalConstNoOverloadWithInfo head
  let some (context, .code grade ty) ← viewType (← inferType (Lean.mkConst name))
    | throwErrorAt head "inner value: no exact answer for {MessageData.ofConstName name}"
  let some parameters ← ctxEntries? context
    | throwErrorAt head "inner value: no exact answer for {MessageData.ofConstName name}"
  unless arguments.size == parameters.length do
    throwErrorAt head "inner value: {MessageData.ofConstName name} takes \
      {parameters.length} law arguments, and {arguments.size} are written here"
  return (name, parameters, grade, ty, arguments)

def isRegisteredInnerLaw? (scope : Scope) (law : Syntax) : TermElabM Bool := do
  let law := if law.isOfKind ``Parser.Term.paren then law[1] else law
  let head := if law.isOfKind ``Parser.Term.app then law[0] else law
  unless head.isIdent do return false
  if scope.binders.any (·.name == head.getId.eraseMacroScopes) then return false
  let candidates ← resolveGlobalName head.getId
  let names := candidates.filterMap fun (name, fields) => if fields.isEmpty then some name else none
  let [name] := names | return false
  unless Ch.Registry.Spelling.registeredProgram (← getEnv) name do return false
  let some (_, .code _ _) ← viewType (← inferType (Lean.mkConst name)) | return false
  return true

def deriveRuntimeReceipt (law : Syntax) (name : Name) : TermElabM (Expr × Expr × Expr) := do
  let carrier := Lean.mkConst ``Enumerate.ListOps.listCarrier
  let source := Lean.mkConst name
  let goal ← mkAppM ``Enumerate.Walk.Emitted #[carrier, source]
  let emitted ←
    try (Enumerate.Walk.synthesizeEmission goal).run' 128
    catch _ =>
      throwErrorAt law "inner value: no exact runtime receipt for {MessageData.ofConstName name}"
  let result ← mkAppOptM ``Enumerate.Walk.Emitted.result #[none, none, none, none, none, some emitted]
  let isOk ← mkAppM ``Except.isOk #[result]
  let accepted ←
    try RePPL.Meta.Kernel.kernelEquation (← mkEq isOk (Lean.mkConst ``Bool.true))
    catch _ =>
      throwErrorAt law "inner value: no exact runtime receipt for {MessageData.ofConstName name}"
  let table ← mkAppM ``Enumerate.Walk.tableOf #[carrier, source, emitted, accepted]
  let rawReceipt ← mkAppM ``Client.RuntimeSource.ofEmission #[carrier, table]
  let rawCode ← mkAppM ``Client.RuntimeSource.code #[rawReceipt]
  let normalCode ← RePPL.Meta.Kernel.kernelNormal rawCode
  let same ← RePPL.Meta.Kernel.kernelEquation (← mkEq rawCode normalCode)
  let emitsProof ← mkAppM ``Client.RuntimeSource.ofNormalized_emits #[rawReceipt, normalCode, same]
  let receipt ← mkAppM ``Client.RuntimeSource.mk #[carrier, normalCode, emitsProof]
  return (receipt, carrier, normalCode)

def runtimeInnerValue (elabs : Elaborators) (scope : Scope) (head : Name)
    (receiptSyntax : Option Syntax) (law : Syntax) (point : Option Syntax) : TermElabM Expr := do
  let (name, parameters, grade, ty, arguments) ← innerLaw law
  unless Ch.Registry.Spelling.registeredProgram (← getEnv) name do
    throwErrorAt law "inner value: no exact answer for {MessageData.ofConstName name}"
  if head == `prob then
    unless (← whnfR grade).isConstOf ``Ch.Syntax.Type.Grade.prob do
      throwErrorAt law "inner value: `prob` reads a `Prob` program, and \
        {MessageData.ofConstName name} is a `Measure` program"
  for parameter in ty :: parameters do
    unless ← decided (← mkAppM ``Option.isSome #[← mkAppM ``Ch.Syntax.FirstOrderDecision.firstOrder? #[parameter]]) do
      throwErrorAt law "inner value: runtime queries require first-order source parameters and results"
  let (receipt, derivedParts?) ← match receiptSyntax with
    | some receiptSyntax =>
        let receipt ← instantiateMVars (← elabTerm receiptSyntax none)
        synthesizeSyntheticMVarsNoPostponing
        let receipt ← instantiateMVars receipt
        let receiptType ← whnfR (← inferType receipt)
        let (``Client.RuntimeSource, receiptArguments) := receiptType.getAppFnArgs
          | throwErrorAt receiptSyntax "inner value: `emission :=` requires a runtime source receipt"
        unless receiptArguments.size == 4 && receiptArguments[3]! == Lean.mkConst name do
          throwErrorAt receiptSyntax "inner value: the runtime receipt must name the exact registered source \
            {MessageData.ofConstName name}"
        pure (receipt, none)
    | none =>
        let (receipt, carrier, normalCode) ← deriveRuntimeReceipt law name
        pure (receipt, some (carrier, normalCode))
  let mut values : Array Expr := #[]
  for index in [0:arguments.size] do
    let parameter := parameters[parameters.length - 1 - index]!
    let (value, actual) ← elabs.val scope arguments[index]! (some parameter)
    expectTy arguments[index]! m!"this law argument" actual parameter
    unless ← decided (← mkAppM ``Ch.Syntax.Core.Phrase.admitted #[value]) do
      throwErrorAt arguments[index]! "inner value: a runtime law argument must be pure"
    values := values.push value
  let assignment ← callAssignment scope.ctx parameters values
  let substitution ← mkAppM ``Ch.Syntax.Binding.Assignment.substitution #[assignment]
  let code ← match derivedParts? with
    | some (carrier, normalCode) =>
        let substituted ← mkAppM ``Ch.Syntax.Core.Phrase.subst #[normalCode, substitution]
        if let some point := point then do
          let some space ← Enumerate.Discrete.read? ty
            | throwErrorAt point "inner value: no runtime equality compares points of type `{← ppTy ty}`"
          let (value, actual) ← elabs.val scope point (some ty)
          expectTy point m!"this point" actual ty
          unless ← decided (← mkAppM ``Ch.Syntax.Core.Phrase.admitted #[value]) do
            throwErrorAt point "inner value: a runtime point must be pure"
          mkAppM ``Runtime.discretePointCode #[carrier, space, substituted, value]
        else mkAppM ``Runtime.totalCode #[carrier, substituted]
    | none =>
        if let some point := point then do
          let some space ← Enumerate.Discrete.read? ty
            | throwErrorAt point "inner value: no runtime equality compares points of type `{← ppTy ty}`"
          let (value, actual) ← elabs.val scope point (some ty)
          expectTy point m!"this point" actual ty
          unless ← decided (← mkAppM ``Ch.Syntax.Core.Phrase.admitted #[value]) do
            throwErrorAt point "inner value: a runtime point must be pure"
          mkAppM ``Client.RuntimeSource.probability #[receipt, space, substitution, value]
        else mkAppM ``Client.RuntimeSource.total #[receipt, substitution]
  recordTaken receipt
  return code

def innerDensity (elabs : Elaborators) (scope : Scope) (answer point : Syntax) :
    TermElabM Expr := do
  let value ← instantiateMVars (← elabTerm (← `(($(⟨answer⟩)).exhibit.value)) none)
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  if value.hasFVar || value.hasMVar then
    throwErrorAt answer "inner value: `densityAt` reads a declared density answer"
  let some (context, .val _) ← viewType (← inferType value)
    | throwErrorAt answer "inner value: `densityAt` reads a declared density answer"
  let some [ty] ← ctxEntries? context
    | throwErrorAt answer "inner value: `densityAt` reads a density answer about a closed program"
  let (pointValue, pointTy) ← elabs.val scope point (some ty)
  expectTy point m!"this point" pointTy ty
  let code ← RePPL.Meta.Kernel.kernelNormal value
  mkAppM ``Ch.Syntax.Core.Phrase.call #[code, ← callAssignment scope.ctx [ty] #[pointValue]]

def innerValue? (elabs : Elaborators) (scope : Scope) (stx : Syntax) :
    TermElabM (Option (Expr × Expr)) := do
  unless stx.isOfKind ``Parser.Term.app && stx[0].isIdent do return none
  let head := stx[0].getId.eraseMacroScopes
  unless head == `prob || head == `total || head == `densityAt do return none
  if scope.binders.any (·.name == head) then return none
  let nnreal :=
    Lean.mkApp (Lean.mkConst ``Ch.Syntax.Type.Ty.real) (Lean.mkConst ``Ch.Syntax.Type.Domain.nonneg)
  let arguments := stx[1].getArgs
  let shape := if head == `densityAt then "inner value: write `densityAt answer point`" else
    "inner value: write `prob (emission := receipt) (f args) point`, `prob (f args) point`, \
    `total (emission := receipt) (f args)`, or `total (f args)`"
  let unclaimed : TermElabM (Option (Expr × Expr)) := do
    if (← resolveGlobalName head).isEmpty then throwErrorAt stx m!"{shape}"
    return none
  if head == `densityAt then
    let #[answer, point] := arguments | return ← unclaimed
    return some (← innerDensity elabs scope answer point, nnreal)
  let some first := arguments[0]? | return ← unclaimed
  if first.isOfKind ``Parser.Term.namedArgument then
    unless first[1].getId.eraseMacroScopes == `emission do
      return ← unclaimed
    match head, arguments.extract 1 arguments.size with
    | `prob, #[law, point] =>
        return some (← runtimeInnerValue elabs scope head (some first[3]) law (some point), nnreal)
    | `total, #[law] =>
        return some (← runtimeInnerValue elabs scope head (some first[3]) law none, nnreal)
    | _, _ => throwErrorAt stx m!"{shape}"
  let globalExists := !(← resolveGlobalName head).isEmpty
  match head, arguments with
  | `prob, #[law, point] =>
      if globalExists && !(← isRegisteredInnerLaw? scope law) then return none
      return some (← runtimeInnerValue elabs scope head none law (some point), nnreal)
  | `total, #[law] =>
      if globalExists && !(← isRegisteredInnerLaw? scope law) then return none
      return some (← runtimeInnerValue elabs scope head none law none, nnreal)
  | _, _ => return ← unclaimed

mutual

partial def innerVal (scope : Scope) (stx : Syntax) (expected? : Option Expr) :
    TermElabM (Expr × Expr) := do
  let elabs : Elaborators :=
    (derivedForms.elaborators innerVal (fun s x e => innerCode s x e) (fun s x e => innerSeq s x e))
  if let some value ← innerValue? elabs scope stx then return value
  elabValWith elabs scope stx expected?

partial def innerCode (scope : Scope) (stx : Syntax) (expected? : Option Expr := none) :
    TermElabM (Expr × Expr × Expr) :=
  elabCodeWith
    (derivedForms.elaborators innerVal (fun s x e => innerCode s x e) (fun s x e => innerSeq s x e))
    scope stx expected?

partial def innerSeq (scope : Scope) (statements : List Syntax) (expected? : Option Expr := none) :
    TermElabM (Expr × Expr × Expr) :=
  elabSeqWith
    (derivedForms.elaborators innerVal (fun s x e => innerCode s x e) (fun s x e => innerSeq s x e))
    scope statements expected?

end

@[term_elab RePPL.Ch.Surface.Core.chTerm] meta def elabInnerChTerm : TermElab :=
  elabChTermWith
    (derivedForms.elaborators innerVal (fun s x e => innerCode s x e) (fun s x e => innerSeq s x e))

end RePPL.Inference.Exact.Inner

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
