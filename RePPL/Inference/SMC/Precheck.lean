module

public import RePPL.Inference.Core.Decompose.Registry
public meta import RePPL.Inference.Core.Decompose.Registry
public import RePPL.Ch.Syntax.Core
public meta import RePPL.Ch.Syntax.Core
import RePPL.Inference.Weighted.Precheck
public meta import RePPL.Inference.Weighted.Precheck
import RePPL.Inference.SMC.Population.Law
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Inference.SMC.Precheck

open Lean Meta Ch.Syntax.Core

/-- Fast syntactic precheck for `populationLift`: admit when the lifted body is
a `promote` or `foldM`, or when a local hypothesis in scope could supply a
population answer (for example `derive using [population]`). Otherwise refuse
so `derive` skips directly to `populationOfWeighted` without backtracking. -/
def populationLiftPrecheck : Core.Decompose.Registry.Precheck := fun program => do
  let bare ← whnfR (← instantiateMVars program).consumeMData
  unless bare.isAppOfArity ``Phrase.lift 3 do
    return .admit m!"the program is not a lift"
  let inner ← whnfR bare.appArg!.consumeMData
  if inner.isAppOf ``Phrase.promote || inner.isAppOf ``Phrase.foldM then
    return .admit m!"the lifted program may be answered by a direct population rule"
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let hasPopulation := (ty.find? fun e =>
      e.isConstOf `RePPL.Inference.SMC.Population.Law.weightedPopulationAt ||
      e.isConstOf `RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer ||
      e.isConstOf `RePPL.Inference.Weighted.Request.WeightedSampler).isSome
    if hasPopulation then
      return .admit m!"local hypothesis `{decl.userName}` may supply a population answer"
  return .refuse m!"lifted probability program is answered through `populationOfWeighted`"

meta initialize Core.Decompose.Registry.registerPrecheck ``populationLiftPrecheck populationLiftPrecheck

meta def populationBeyondFirstOrder : Core.Decompose.Registry.RequestPrecheck := fun request program => do
  if let (``Population.Law.weightedPopulationAt, #[_, _, map, _, _, _]) := request.consumeMData.getAppFnArgs then
    if Weighted.Precheck.firstOrderInput map then return ← Core.Decompose.Precheck.beyondFirstOrder program
  return .admit m!"the population request does not expose a first-order encoding"

meta initialize Core.Decompose.Registry.registerRequestPrecheck ``populationBeyondFirstOrder populationBeyondFirstOrder

end RePPL.Inference.SMC.Precheck

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
