module

public import RePPL.Inference.Weighted.ExactBlock.Rewrite
public import RePPL.Inference.Derive.Candidate
public meta import RePPL.Inference.Derive.Candidate
public import RePPL.Meta.Invocation
public meta import RePPL.Meta.Invocation
meta import RePPL.Meta.Kernel
public meta import RePPL.Inference.Core.Tactic.Options
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.ExactBlock.Rewrite

open Lean Meta
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Inference.Exact.Sampling

meta initialize exclusionCache : RePPL.Meta.Invocation.Cache (IO.Ref (PersistentHashMap ExprStructEq Bool)) ←
  RePPL.Meta.Invocation.Cache.new

meta partial def readExclusion (cache : IO.Ref (PersistentHashMap ExprStructEq Bool))
    (program : Expr) : MetaM Bool := do
  let program := program.consumeMData
  if let some known := (← cache.get).find? ⟨program⟩ then return known
  let some form ← RePPL.Meta.Kernel.kernelWhnf? program | return false
  let arguments := form.getAppArgs
  let answer ←
    if form.isAppOf ``Phrase.bind then
      readExclusion cache arguments[arguments.size - 2]! <&&> readExclusion cache arguments.back!
    else
      let test ← mkAppM ``enumerableScoreAt #[form]
      forallTelescope (← inferType test) fun env _ => do
        pure ((← RePPL.Meta.Kernel.kernelWhnf? (mkAppN test env)).any (·.isConstOf ``Bool.false))
  cache.modify (·.insert ⟨program⟩ answer)
  return answer

meta def excludesBlock (program : Expr) : MetaM Bool := do
  if program.hasFVar || program.hasMVar then return false
  let some form ← RePPL.Meta.Kernel.kernelWhnf? program.consumeMData | return false
  unless form.isAppOf ``Phrase.bind do return false
  readExclusion (← exclusionCache.current (IO.mkRef {})) form

meta def hasSuppliedRuntimeCertificate (site : Expr) : MetaM Bool := do
  let mut certificates : Array Expr := #[]
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let type ← whnfR (← instantiateMVars declaration.type)
    if type.isAppOfArity ``Exact.RuntimeTable.Certificate 9 then
      certificates := certificates.push type
  if certificates.isEmpty then return false
  withoutModifyingState do
    let head ← mkConstWithFreshMVarLevels ``exactBlockSupplied
    let (arguments, _, conclusion) ← forallMetaTelescopeReducing (← inferType head)
    unless ← isDefEq conclusion site do return false
    let some certificateArgument := arguments.back? | return false
    let certificateType ← instantiateMVars (← inferType certificateArgument)
    for candidateType in certificates do
      if ← withoutModifyingState (isDefEq candidateType certificateType) then
        return true
    return false

@[candidate_provider] meta def exactCandidates : Derive.Candidate.Provider := fun site => do
  let some (request, source) ← Core.Decompose.Descriptor.answerParts? site | return #[]
  unless (← Core.Decompose.Descriptor.describe request).key? == some (.schema .weighted) do
    return #[]
  let source ← instantiateMVars source
  let bound := mkRawNatLit (Core.Tactic.Options.reppl.exact.rowBound.get (← getOptions))
  let supplied ← hasSuppliedRuntimeCertificate site
  let excluded ← excludesBlock source
  return #[(``exactBlockSupplied, 1200), (``exactBlockBoolean, 1100),
      (``exactBlockWeighted, 1000)].map fun (declaration, rank) =>
    let candidate : Derive.Candidate.Descriptor :=
      { declaration, strategy := .exploit, rank, source, site, view := site,
        apply := fun goal selected => Derive.Candidate.templateApplication declaration goal selected }
    if supplied && declaration == ``exactBlockSupplied then candidate
    else if excluded then { candidate with eligible := pure false }
    else { candidate with predicate := some ``blockEligible, predicateArguments := #[bound] }

meta initialize Derive.Candidate.registerProvider ``exactCandidates exactCandidates

end RePPL.Inference.Weighted.ExactBlock.Rewrite

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
