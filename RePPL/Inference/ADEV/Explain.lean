module

public import RePPL.Inference.ADEV.Sound
public meta import RePPL.Ch.Registry.Arguments
public meta import RePPL.Inference.Density.Registry
public meta import RePPL.Inference.Core.Explain
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.ForEachExpr
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.ForEachExpr
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Why the holes of the ADEV fold are open, as `derive?` reports them.

Each explanation is registered at the head of the hole types it reads
(`RePPL.Inference.Core.Explain`): a premise along related curves at `AlongRelated`,
or, written out, at the `EnvRelated` its third binder states; the directional
plan's premise at `DirectionalNeighborhood`, the body under its binders; an
answer's regularity at `TargetRegular`; and a refused site at `MissingRule` and
`Built`. Each reads the same condition the fold's own reader would, so a hole
with one of these heads that the fold did not open is left to the next
explanation.

The explanations are `meta`, and so are their registrations, so they run on
every import of this module. `RePPL.Inference.Derive.ADEV` imports it, and every
module that derives an ADEV site does too. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Explain

open Lean Meta

/-- The domain a value node's admissibility reads: a comparison's or a
classifier's, by its folded or surface name or through `binary` or `unary`. -/
meta def admissibleOperationDomain? (node : Expr) : Option Expr :=
  match node.getAppFn.constName? with
  | some ``Ch.Syntax.Core.Phrase.lt | some ``Ch.Syntax.Core.Val.lt
  | some ``Ch.Syntax.Core.Phrase.classify | some ``Ch.Syntax.Core.Val.classify =>
      node.getAppArgs[1]?
  | some ``Ch.Syntax.Core.Phrase.binary =>
      let op := node.getArg! 4
      if op.isAppOf ``Ch.Syntax.Core.BinaryOp.lt then some op.appArg! else none
  | some ``Ch.Syntax.Core.Phrase.unary =>
      let op := node.getArg! 3
      if op.isAppOf ``Ch.Syntax.Core.UnaryOp.classify then some op.appArg! else none
  | _ => none

/-- The operation a value node applies, when it is one whose admissibility
asks a fact: by its folded or surface name, or through `binary`, `unary` or
`reduce`. -/
meta def admissibleOperation? (node : Expr) : Option Name :=
  let operation := match node.getAppFn.constName? with
    | some ``Ch.Syntax.Core.Phrase.lt | some ``Ch.Syntax.Core.Val.lt =>
        some ``Ch.Syntax.Core.BinaryOp.lt
    | some ``Ch.Syntax.Core.Phrase.clamp | some ``Ch.Syntax.Core.Val.clamp =>
        some ``Ch.Syntax.Core.UnaryOp.clamp
    | some ``Ch.Syntax.Core.Phrase.classify | some ``Ch.Syntax.Core.Val.classify =>
        some ``Ch.Syntax.Core.UnaryOp.classify
    | some ``Ch.Syntax.Core.Phrase.reduce | some ``Ch.Syntax.Core.Val.reduce =>
        some ``Ch.Syntax.Core.Phrase.reduce
    | some ``Ch.Syntax.Core.Phrase.binary => node.getArg! 4 |>.getAppFn.constName?
    | some ``Ch.Syntax.Core.Phrase.unary => node.getArg! 3 |>.getAppFn.constName?
    | _ => none
  match operation with
  | some ``Ch.Syntax.Core.BinaryOp.lt =>
      if (admissibleOperationDomain? node).any
          (·.isConstOf ``Ch.Syntax.Type.Domain.unitInterval) then
        none
      else operation
  | some ``Ch.Syntax.Core.UnaryOp.classify =>
      if (admissibleOperationDomain? node).any (·.isConstOf ``Ch.Syntax.Type.Domain.all) then none
      else operation
  | _ => operation

/-- The nodes of a value whose admissibility asks a fact, each once. -/
meta partial def admissibleSites (node : Expr) : Array Expr :=
  let below := node.getAppArgs.foldl
    (fun sites argument =>
      (admissibleSites argument).foldl
        (fun sites site => if sites.contains site then sites else sites.push site) sites)
    #[]
  match admissibleOperation? node with
  | some operation =>
      if [``Ch.Syntax.Core.BinaryOp.lt, ``Ch.Syntax.Core.UnaryOp.clamp,
              ``Ch.Syntax.Core.UnaryOp.classify, ``Ch.Syntax.Core.Phrase.reduce].contains
            operation && !below.contains node then
        #[node] ++ below
      else below
  | none => below

/-- What one site asks, and where it can fail. -/
meta def admissibleSiteExplanation (site : Expr) : MessageData :=
  match admissibleOperation? site with
  | some ``Ch.Syntax.Core.BinaryOp.lt =>
      m!"the comparison{indentExpr site}\nmust have distinct operands or stay constant \
        along every related curve, so it fails only where its operands are equal"
  | some ``Ch.Syntax.Core.UnaryOp.classify =>
      if (admissibleOperationDomain? site).any
          (·.isConstOf ``Ch.Syntax.Type.Domain.unitInterval) then
        m!"the classifier{indentExpr site}\nmust stay locally constant along every related \
          curve"
      else if (admissibleOperationDomain? site).any (fun domain =>
        [``Ch.Syntax.Type.Domain.positive, ``Ch.Syntax.Type.Domain.nonzero,
            ``Ch.Syntax.Type.Domain.aboveMinusOne, ``Ch.Syntax.Type.Domain.nonneg].contains
          domain.getAppFn.constName) then
        m!"the classifier{indentExpr site}\nmust have an operand off its boundary or one that \
        stays constant along every related curve, so it fails only where the operand is on \
        the boundary"
      else
        m!"the classifier{indentExpr site}\nmust meet its domain's admissibility condition \
          along every related curve"
  | some ``Ch.Syntax.Core.UnaryOp.clamp =>
      m!"the clamp{indentExpr site}\nmust have a nonzero argument or one that stays zero \
        along every related curve, so it fails only where the argument is zero"
  | _ =>
      m!"the reduction{indentExpr site}\nneeds the fact `ReduceAdmissible` names for \
      its operation"

/-- Why an admissibility premise is open: each site of the value that asks a
fact, with the fact and where it can fail. The value is `Admissible`'s third
argument from the end, before its purity and its environment. -/
meta def admissibleExplanation (body : Expr) : MetaM MessageData := do
  let fallback :=
    m!"admissibility is open: the value must be admissible at every \
    environment on the curve, which `derive` decides only when it holds by computation"
  let some admissible := (← instantiateMVars body).find?
      (·.isAppOf ``Dual.Admissibility.Admissible)
    | return fallback
  let arguments := admissible.getAppArgs
  let some value := arguments[arguments.size - 3]? | return fallback
  let sites := admissibleSites value
  if sites.isEmpty then
    return fallback
  let facts := sites.foldl (fun facts site => m!"{facts}\n{admissibleSiteExplanation site}")
    m!""
  return m!"admissibility is open: each site below must hold at every environment of the \
    domain, and `derive` decides a site only when it holds by computation{facts}"

/-- Which premise along related curves is open, named by what it asks. -/
meta def alongExplanation (target : Expr) : MetaM MessageData := do
  let unfolded ← whnf target
  forallBoundedTelescope unfolded (some 3) fun _ body => do
    let mentions := fun name => (body.find? (·.isConstOf name)).isSome
    if mentions ``Rules.BindIntegrable then
      return m!"bind integrability is open: the continuation's loss must be integrable \
        against the source's law along every related curve"
    if mentions ``Probability.Analysis.Real.HasDominatedDifferenceQuotients then
      return m!"domination is open: the loss's difference quotients in the step must be \
        bounded by one integrable function of the draw along every related curve"
    if mentions ``Probability.Analysis.Real.DifferentiatesUnderIntegral then
      return m!"the interchange is open: the loss's derivative must pass under the draw's \
        integral along every related curve"
    if mentions ``Probability.Analysis.Real.HasDerivative ||
        mentions ``Probability.Analysis.Real.HasDerivativeOn then
      return m!"smoothness is open: the function must be differentiable at its argument \
        along every related curve"
    let fixed ← forallTelescope body fun steps equation => return !steps.isEmpty && equation.isEq
    if fixed then
      return m!"the variance must stay fixed along every related curve, which `rfl` decides \
        when it is closed in the argument; a moving variance needs the derivative of the \
        square root at a positive point, which Probability does not yet prove"
    if mentions ``Dual.Admissibility.Admissible then return ← admissibleExplanation body
    return m!"a premise along every related curve is open, and it does not hold by \
      computation"

/-- The explanation of a premise along related curves (`Continuous.alongRelated?`),
registered at `AlongRelated` and at `EnvRelated`. -/
meta def alongHoleExplanation : Core.Explain.HoleExplanation := fun goal _ => do
  let site ← instantiateMVars (← goal.getType)
  unless ← Density.Registry.alongRelated? site do return none
  return some (← alongExplanation site)

/-- The explanation of the directional plan's premise
(`Continuous.neighborhoodPremise?`). -/
meta def neighborhoodHoleExplanation : Core.Explain.HoleExplanation := fun goal _ => do
  let site ← instantiateMVars (← goal.getType)
  unless ← Density.Registry.neighborhoodPremise? site do return none
  return some m!"every line through a valid parameter must stay valid for a while; `derive` \
    closes it only when every parameter is valid"

/-- The explanation of an answer's regularity premise, `TargetRegular`. -/
meta def targetRegularExplanation : Core.Explain.HoleExplanation := fun goal _ => do
  let site ← instantiateMVars (← goal.getType)
  unless site.isAppOf ``Sound.TargetRegular do return none
  return some m!"the delivered mean slope must reverse sign on the opposite parameter line; \
    this answer premise needs a theorem and is not a samplewise derivative or domination \
    premise"

/-- The explanation of a site the fold refuses by name, `MissingRule`. -/
meta def missingRuleExplanation : Core.Explain.HoleExplanation := fun _ reduced => do
  unless reduced.isAppOf ``Plan.MissingRule do return none
  return some m!"the fold refuses this value site: its comparison's operand varies, and the \
    missing rule is `{← whnf reduced.appArg!}`"

/-- The explanation of a construct the fold has no rule for, `Built`. -/
meta def builtExplanation : Core.Explain.HoleExplanation := fun _ reduced => do
  unless reduced.isAppOf ``Plan.Built do return none
  let some program ← Ch.Registry.Arguments.argumentNamed? ``Plan.Built `program reduced
    | return none
  let program ← whnf program
  let construct := match program.getAppFn.constName? with
    | some name => m!"`{name.getString!}`"
    | none => m!"this construct"
  return some m!"the fold has no rule for {construct}\n\
    tools: a registered `@[church]` summary for the program that contains it"

meta initialize
  Core.Explain.registerHoleExplanation ``Sound.TargetRegular targetRegularExplanation
  Core.Explain.registerHoleExplanation ``Rules.AlongRelated alongHoleExplanation
  Core.Explain.registerHoleExplanation ``Dual.Relation.EnvRelated alongHoleExplanation
  Core.Explain.registerHoleExplanation ``ADEV.Requests.Directional.DirectionalNeighborhood neighborhoodHoleExplanation
  Core.Explain.registerHoleExplanation ``Plan.MissingRule missingRuleExplanation
  Core.Explain.registerHoleExplanation ``Plan.Built builtExplanation

end RePPL.Inference.ADEV.Explain

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
