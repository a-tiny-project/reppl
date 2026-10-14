import Lean
import RePPL.Ag.Ledger
import RePPL.Ag.Producer
import RePPL.Ag.Summary
import RePPL.Ag.Finite.Plan
import RePPL.Ag.Elimination
import RePPL.Ch.HigherOrder.Build
import RePPL.Ag.Continuous.Registry
import RePPL.Ag.Continuous.Bracket
import RePPL.Ag.Continuous.MonteCarlo
import RePPL.Ag.Continuous.Range
import RePPL.Ag.Continuous.ADEVSummary
import RePPL.Ch.Surface.Print

/-! The derivation trace and the report `derive?` prints from it.

`derive` records one entry for each step that fires, read from the term the
step assigned. An entry names the register of the site, what happened there,
the goal it happened at, and the declarations that fired, cut, or closed it.
Every declaration is a constant of the assigned term that the goal did not
already mention, so the trace cannot name a lemma the kernel does not check.
`derive?` checks that against the finished term on every run.

Entries hold expressions, not text. A site is printed only when `derive?`
shows it, through `RePPL.Ch.Surface.Print`, which this tactic-side module
imports so that Church programs read as surface syntax. The semantics never
imports it. The trace records how an answer was derived. What an answer
depends on stays in its `Ledger`, which names premises and no declarations.

A step contributes at most one entry per constant of its term, and `derive`
takes at most `deriveStepBound` steps, so a trace is bounded by the step bound
times the largest step. A hole entry is added for each goal left open.

This module imports `Lean`. `RePPL.Ag.Derive` imports it.
-/

set_option autoImplicit false

namespace RePPL.Ag

open Lean Meta Elab Tactic

/-- Which gap of the law side a premise moved to a derived kernel
interpretation covers: a data premise no law-side rule answers yet. -/
inductive FallbackGap where
  | data
  deriving DecidableEq, Repr, Inhabited

def FallbackGap.label : FallbackGap → String
  | .data => "data"

/-- What happened at one site of a derivation. -/
inductive TraceEvent : Type where
  /-- A structural rule or request plan fired. -/
  | rule
  /-- A registered summary, or a term the caller listed, cut the site. -/
  | cut
  /-- A premise closed, by a registered lemma or by computation. -/
  | closed
  /-- The ADEV fold took a node's own rule rather than a summary. The rule is
  not a constant of the term, so the entry names no declaration. -/
  | fold
  /-- The site is still open. -/
  | hole
  /-- An `Interpretable` site was restated at its children's own, so that a
  call among them meets its registered fact. -/
  | split
  /-- An `Interpretable` site was restated at a named program's body, so that
  a call in the body meets its registered fact. -/
  | unfold
  /-- The site, at the law side, moved to a derived kernel interpretation
  across the gap named. -/
  | fallback (gap : FallbackGap)
  deriving DecidableEq, Repr, Inhabited

/-- The proof of a step that split an `Interpretable` site, marked so the
trace reads the step as the split it is rather than as a closed premise. -/
theorem splitStep {Goal : Prop} (proof : Goal) : Goal := proof

/-- The proof of a step that unfolded a named program at an `Interpretable`
site, marked as `splitStep` is. -/
theorem unfoldStep {Goal : Prop} (proof : Goal) : Goal := proof

/-- One entry of the trace. -/
structure TraceEntry where
  register : Register
  event : TraceEvent
  /-- The goal the step acted on. -/
  site : Expr
  /-- The declaration that fired, cut, or closed the site, when one did. -/
  declaration : Option Name
  deriving Inhabited

/-- How strictly a run selects among registered templates. -/
inductive Mode where
  /-- `derive`: by rank, falling back to a lower rank that closes. -/
  | soft
  /-- `derive!`: the first rank the goal matched, chosen before any premise is
  derived. -/
  | strict
  deriving BEq, Inhabited

/-- Why a registered template the goal matched did not answer it. -/
inductive Obstruction where
  /-- It left this premise open, read as it stood in the attempt; that is not
  a proof the premise is false. -/
  | premise (role : Name) (type : MessageData)
  /-- The goal left these parameters open, and only a caller supplies them. -/
  | parameters (names : Array Name)
  /-- It ran past its budget, in thousands of heartbeats, with `none` for the
  recursion limit; `shared` when the run's search budget was the one that ran
  out. -/
  | budget (limit : Option Nat) (shared : Bool)
  /-- It closed as much as the kept template, at the same priority. -/
  | tied

/-- One template the goal matched, at its priority: the goal fixed its
parameters, or left some open. A template for another source shape is not an
attempt. -/
structure Attempt where
  template : Name
  rank : Nat := 0
  /-- What stopped it, when the run recorded a reason. The kept template has
  none. -/
  obstruction : Option Obstruction := none

/-- The template search at one goal: every template it matched, in the order
tried, and the one kept. -/
structure Selection where
  goal : MVarId
  site : Expr
  kept : Option Name := none
  attempts : Array Attempt

/-- The templates the goal fixed, which the search could apply. -/
def Selection.determined (selection : Selection) : Array Name :=
  selection.attempts.filterMap fun attempt =>
    if attempt.obstruction matches some (.parameters _) then none else some attempt.template

/-- The kept template and those tied with it, the kept one first. Empty when
nothing tied. -/
def Selection.tied (selection : Selection) : Array Name :=
  let others := selection.attempts.filterMap fun attempt =>
    if attempt.obstruction matches some .tied then some attempt.template else none
  match selection.kept with
  | some kept => if others.isEmpty then #[] else #[kept] ++ others
  | none => #[]

/-- Whether the attempt was derived and did not answer: it left a premise open
or ran past a budget. -/
def Attempt.tried (attempt : Attempt) : Bool :=
  match attempt.obstruction with
  | some (.premise ..) | some (.budget ..) => true
  | _ => false

/-- Whether the search passed this attempt over: it kept none, or kept a
template ranked below it. An attempt at the kept rank meets the tie rule
instead. -/
def Selection.passedOver (selection : Selection) (attempt : Attempt) : Bool :=
  match selection.kept.bind fun kept => selection.attempts.find? (·.template == kept) with
  | some kept => attempt.rank > kept.rank
  | none => true

/-- The steps one `derive` takes before it stops, the bound `repeat'` gave it. -/
def deriveStepBound : Nat := 100000

def Register.label : Register → String
  | .construct => "construct"
  | .rep => "rep"
  | .prf => "prf"
  | .ans => "ans"

def TraceEvent.label : TraceEvent → String
  | .rule => "rule"
  | .cut => "cut"
  | .closed => "closed"
  | .fold => "fold"
  | .hole => "hole"
  | .split => "split"
  | .unfold => "unfold"
  | .fallback gap => s!"fallback {gap.label}"

/-- The register of a registered summary, by the artifact it is. -/
def summaryRegister : Continuous.SummaryKind → Register
  | .law | .rewrite | .normalizable | .termination | .integral | .ceiling |
      .admission => .prf
  | .bound | .integrandBound => .rep
  | .answer => .ans
  | .adev | .interpretation | .certificate | .realizer => .construct

/-- The register of a goal, by the artifact that would close it: an answer, a
representation, a proposition, or a construction with its proof. -/
def registerOf (target : Expr) : MetaM Register := do
  let target ← instantiateMVars target
  let head := (← whnfR target).getAppFn.constName?.getD .anonymous
  if [``Answer, ``Sample, ``FiniteDensityRatio].contains head then
    return .ans
  if [``FiniteTable, ``ExactTable, ``TableRep, ``FiniteRepresentation,
      ``Continuous.ChurchBound, ``Continuous.IntegrandBound].contains head then
    return .rep
  if ← isProp target then
    return .prf
  return .construct

/-- The request plans and structural rules whose firing the trace records.
Each is a constant of the term its step assigns. -/
def ruleNames : List Name :=
  [``massPlan, ``integralPlan, ``finiteDensityPlan, ``samplerPlan,
    ``samplePlan, ``finiteRatioPlan, ``Continuous.samplePlan,
    ``Continuous.densityPlan, ``Continuous.integralPlan, ``Continuous.realIntegralPlan,
    ``Continuous.boundedPlan, ``Continuous.monteCarloPlan,
    ``Continuous.selfNormalizedImportancePlan, ``Continuous.ADEV.adevPlan,
    ``Continuous.ADEV.adevPlanAt,
    ``Continuous.IntegrandBound.expectation, ``Continuous.ChurchBound.ofRange,
    ``Continuous.ChurchBound.ofCeiling, ``Continuous.condition_normalizable_of_eq,
    ``Continuous.condition_lawNormalizable_of_eq,
    ``Continuous.condition_lawNormalizable_charged_of_eq,
    ``Ch.HigherOrder.FirstOrderInterpretation.kernel_normalizable_of_interpretation,
    ``Continuous.MassCeiling.normalizable_of_eq,
    ``Continuous.IntegrandBound.ofRange, ``Continuous.ChurchExpectation.throughReturn,
    ``Ch.Semantics.Interpretation.build?, ``Ch.Semantics.Interpretation.loopPlan,
    ``Ch.HigherOrder.Interpretable.build?,
    ``Ch.HigherOrder.SubstitutionInterpretable.closed,
    ``Ch.HigherOrder.SubstitutionInterpretable.lift,
    ``Ch.HigherOrder.SubstitutionInterpretable.comp,
    ``Ch.HigherOrder.SubstitutionInterpretable.single,
    ``Ch.Semantics.ValueEvidence.build?,
    ``Ch.Semantics.ValueMeasurable.build?, ``Continuous.Deliverable.self, ``reflectFinite,
    ``reflectExact,
    ``FiniteEquality.bool, ``FiniteEquality.real, ``FiniteEquality.atom,
    ``Ch.Phrase.subst_comp]

/-- The memo delivery rules, which `derive` applies by name. They live in
`RePPL.Ag.Memo.Deliver`, which this module does not import, so each is written
with a single backtick, beside the number of premises it leaves to `decide`.
`deriveMemoDelivery` applies the ones in scope, and `isRule` classifies them,
from this one list. -/
def memoDeliveryRules : List (Name × Nat) :=
  [(`RePPL.Ag.Continuous.Deliverable.ofMemReadsInterpreted, 1),
    (`RePPL.Ag.Continuous.Deliverable.ofMemReads, 2),
    (`RePPL.Ag.Continuous.Deliverable.ofMemAdaptive, 2)]

/-- Whether a constant is a rule the trace records: a plan above, a memo
delivery rule, or one of the finite fold's `Need` steps. -/
def isRule (name : Name) : Bool :=
  ruleNames.contains name || memoDeliveryRules.any (·.1 == name) ||
    (name != ``Need && (``Need).isPrefixOf name)

/-- The register a rule fires in. Finite reflection builds a table, which is a
representation, and the conditioning and sequential rules prove a
proposition. Every other rule builds a construction with its proof. -/
def ruleRegister (name : Name) : Register :=
  if name == ``reflectFinite then .rep
  else if name == ``Continuous.condition_normalizable_of_eq then .prf
  else if name == ``Continuous.MassCeiling.normalizable_of_eq then .prf
  else if name == ``Continuous.condition_lawNormalizable_of_eq then .prf
  else if name == ``Continuous.condition_lawNormalizable_charged_of_eq then .prf
  else if name == ``Ch.HigherOrder.FirstOrderInterpretation.kernel_normalizable_of_interpretation then
    .prf
  else .construct

/-- The entries one step contributes, read from the term it assigned. A
constant the goal already mentioned was not used by the step, so only the
term's new constants count. `listed` is the caller's term when one fired, with
its head constant when it has one. A step that names nothing closed a
proposition by computation. `True` is a unit like the structural ones and
records nothing. -/
def stepEntries (site value : Expr) (listed : Option (Option Name)) :
    MetaM (Array TraceEntry) := do
  let summaries := Continuous.summaries (← getEnv)
  let present := site.getUsedConstants
  let mut entries : Array TraceEntry := #[]
  for constant in value.getUsedConstants do
    if present.contains constant then
      continue
    if listed == some (some constant) then
      continue
    if constant == ``splitStep || constant == ``unfoldStep then
      let event := if constant == ``splitStep then TraceEvent.split else .unfold
      entries := entries.push { register := .prf, event, site, declaration := none }
      continue
    if let some summary := summaries.find? (·.declName == constant) then
      -- An admission decides syntax the step would otherwise reduce; the step
      -- still closed its proposition by computation, and reads so.
      if summary.kind == .admission then
        continue
      let event := if summary.kind == .normalizable || summary.kind == .termination then
          TraceEvent.closed
        else .cut
      entries := entries.push
        { register := summaryRegister summary.kind, event, site, declaration := some constant }
    else if isRule constant then
      entries := entries.push
        { register := ruleRegister constant, event := .rule, site, declaration := some constant }
  if let some name := listed then
    entries := entries.push
      { register := ← registerOf site, event := .cut, site, declaration := name }
  if (Continuous.adevSite? site).isSome && value.isAppOf ``PSum.inr then
    entries := entries.push { register := .construct, event := .fold, site, declaration := none }
  if entries.isEmpty && !site.isConstOf ``True && (← isProp site) then
    entries := entries.push { register := .prf, event := .closed, site, declaration := none }
  return entries

/-! ### The fold's premises -/

/-- Whether a proposition must hold along every curve and related dual
environment, as the fold's value premises do: `AlongRelated`, or the same
quantifiers written out, as a summary's premise states them. -/
def alongRelated? (target : Expr) : MetaM Bool := do
  if target.isAppOf ``Continuous.ADEV.AlongRelated then
    return true
  unless target.isForall do
    return false
  forallBoundedTelescope target (some 3) fun binders _ => do
    let some related := binders[2]? | return false
    return (← whnfR (← inferType related)).isAppOf ``Continuous.ADEV.EnvRelated

/-- Whether a proposition is the directional plan's premise: every line
through a valid parameter stays valid for a while. -/
def neighborhoodPremise? (target : Expr) : MetaM Bool := do
  unless target.isForall do
    return false
  forallTelescope target fun _ body =>
    return body.isAppOf ``Continuous.DirectionalNeighborhood

/-- Whether a proposition is one the fold states and `derive` decides. -/
def foldPremise? (claim : Expr) : MetaM Bool := do
  return (← alongRelated? claim) || (← neighborhoodPremise? claim)

/-- The operation a value node applies, when it is one whose admissibility
asks a fact: by its folded or surface name, or through `binary`, `unary` or
`reduce`. -/
def admissibleOperation? (node : Expr) : Option Name :=
  match node.getAppFn.constName? with
  | some ``Ch.Phrase.realLt | some ``Ch.Val.realLt => some ``Ch.BinaryOp.realLt
  | some ``Ch.Phrase.realDiv | some ``Ch.Val.realDiv => some ``Ch.BinaryOp.realDiv
  | some ``Ch.Phrase.toNNReal | some ``Ch.Val.toNNReal => some ``Ch.UnaryOp.toNNReal
  | some ``Ch.Phrase.reduce | some ``Ch.Val.reduce => some ``Ch.Phrase.reduce
  | some ``Ch.Phrase.binary => node.getArg! 4 |>.constName?
  | some ``Ch.Phrase.unary => node.getArg! 3 |>.constName?
  | _ => none

/-- The nodes of a value whose admissibility asks a fact, each once. -/
partial def admissibleSites (node : Expr) : Array Expr :=
  let below := node.getAppArgs.foldl (fun sites argument =>
    (admissibleSites argument).foldl (fun sites site =>
      if sites.contains site then sites else sites.push site) sites) #[]
  match admissibleOperation? node with
  | some operation =>
      if [``Ch.BinaryOp.realLt, ``Ch.BinaryOp.realDiv, ``Ch.UnaryOp.toNNReal,
          ``Ch.Phrase.reduce].contains operation && !below.contains node then
        #[node] ++ below
      else
        below
  | none => below

/-- What one site asks, and where it can fail. -/
def admissibleSiteExplanation (site : Expr) : MessageData :=
  match admissibleOperation? site with
  | some ``Ch.BinaryOp.realLt =>
      m!"the comparison{indentExpr site}\nmust have distinct operands or stay constant \
        along every related curve, so it fails only where its operands are equal"
  | some ``Ch.BinaryOp.realDiv =>
      m!"the division{indentExpr site}\nmust have a nonzero denominator or one that stays \
        zero along every related curve, so it fails only where the denominator is zero"
  | some ``Ch.UnaryOp.toNNReal =>
      m!"the clamp{indentExpr site}\nmust have a nonzero argument or one that stays zero \
        along every related curve, so it fails only where the argument is zero"
  | _ => m!"the reduction{indentExpr site}\nneeds the fact `ReduceAdmissible` names for \
      its operation"

/-- Why an admissibility premise is open: each site of the value that asks a
fact, with the fact and where it can fail. The value is `Admissible`'s third
argument from the end, before its purity and its environment. -/
def admissibleExplanation (body : Expr) : MetaM MessageData := do
  let fallback := m!"admissibility is open: the value must be admissible at every \
    environment on the curve, which `derive` decides only when it holds by computation"
  let some admissible := (← instantiateMVars body).find?
      (·.isAppOf ``Continuous.ADEV.Admissible)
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
def alongExplanation (target : Expr) : MetaM MessageData := do
  let unfolded ← whnf target
  forallBoundedTelescope unfolded (some 3) fun _ body => do
    let mentions := fun name => (body.find? (·.isConstOf name)).isSome
    if mentions ``Continuous.ADEV.BindIntegrable then
      return m!"bind integrability is open: the continuation's loss must be integrable \
        against the source's law along every related curve"
    if mentions ``Continuous.ADEV.Related then
      return m!"the mass relation is open: the normalizer's dual mass must track the \
        source's mass along every related curve"
    if mentions ``Problib.Analysis.Real.HasDominatedDifferenceQuotients then
      return m!"domination is open: the loss's difference quotients in the step must be \
        bounded by one integrable function of the draw along every related curve"
    if mentions ``Problib.Analysis.Real.DifferentiatesUnderIntegral then
      return m!"the interchange is open: the loss's derivative must pass under the draw's \
        integral along every related curve"
    if mentions ``Problib.Analysis.Real.HasDerivative ||
        mentions ``Ch.Semantics.RealFunction.Smooth then
      return m!"smoothness is open: the function must be differentiable at its argument \
        along every related curve"
    let fixed ← forallTelescope body fun steps equation =>
      return !steps.isEmpty && equation.isEq
    if fixed then
      return m!"the variance must stay fixed along every related curve, which `rfl` decides \
        when it is closed in the argument; a moving variance needs the derivative of the \
        square root at a positive point, which Problib does not yet prove"
    if mentions ``Continuous.ADEV.Admissible then
      return ← admissibleExplanation body
    return m!"a premise along every related curve is open, and it does not hold by \
      computation"

/-! ### The report -/

/-- The program a `normalize` node's premise is about, when a goal is one. -/
def normalizableSubject? (site : Expr) : MetaM (Option Expr) :=
  forallTelescopeReducing site fun _ body => do
    unless body.isAppOf ``Problib.Measure.Measure.IsNormalizable && body.isApp do
      return none
    if let some (program, _) ← Continuous.lawReadiness? body.appArg! then
      return if program.hasLooseBVars then none else some program
    let some interpretation ← Continuous.normalizedInterpretation? body.appArg! | return none
    let some program ← Continuous.interpretationProgram? interpretation | return none
    if program.hasLooseBVars then
      return none
    return some program

/-- A substitution the trace leaves unspelled. It prints as `⋯`, and hovering
shows the substitution itself. -/
def elided {source target : Ch.Ctx} (substitution : Ch.Substitution source target) :
    Ch.Substitution source target :=
  substitution

open PrettyPrinter.Delaborator in
/-- An elided substitution prints as `⋯`. -/
@[delab app.RePPL.Ag.elided]
def delabElided : Delab := do
  guard ((← SubExpr.getExpr).getAppNumArgs == 3)
  omission (.string "A substitution the derivation trace leaves unspelled.")

/-- A term with the substitution of each unmarked `Phrase.subst` elided. The
fold composes a call's substitution with the ones it meets under binders, and
the composite spans pages when printed. A marked call keeps its substitution,
which the surface printer reads as the call's arguments. -/
partial def elideSubstitutions (term : Expr) : Expr :=
  term.replace fun node =>
    if (Ch.Surface.callMark? node).isSome then
      some node
    else if node.isAppOfArity ``Ch.Phrase.subst 5 then
      let arguments := node.getAppArgs
      some (mkAppN node.getAppFn #[arguments[0]!, arguments[1]!,
        elideSubstitutions arguments[2]!, arguments[3]!,
        mkApp3 (.const ``elided []) arguments[0]! arguments[3]! arguments[4]!])
    else
      none

/-- What a site is about, spelled in full: the program of an interpretation, a
delivery, a density certificate's kernel, a law's left side, or a
normalizability premise, the integrand of an expectation or an integrand bound,
the phrase of a `Need`, the program a loop site reflects, the loop body of a
loop's acceptance premise, or else the goal. A value premise whose value is an
applied substitution reads with that value reduced. -/
def spelledSubject (site : Expr) : MetaM Expr := do
  let site ← instantiateMVars site
  if let some (program, _, _) ← Continuous.loopSite? site then
    return program
  if site.isAppOf ``Ch.Semantics.Meaning.LoopReady then
    if let some body ← Continuous.terminationBody? site then
      return body
  if site.isAppOfArity ``Ch.Semantics.ValueEvidence 5 then
    let value := site.appArg!
    if value.getAppFn.isLambda || value.isAppOf ``Ch.Substitution.comp then
      return site.updateApp! site.appFn!
        (← Ch.Surface.inlineCall value.headBeta Ch.Surface.depthLimit)
  if ← Continuous.isNormalizability site then
    if let some program ← normalizableSubject? site then
      return program
  if let some (program, _, _, _) := Continuous.adevSite? site then
    return program
  if let some semantic ← Continuous.semanticHead? site then
    unless semantic.kernel do
      return semantic.program
  -- The argument each head is about, by its binder's name, and whether it is a
  -- kernel whose program is read.
  let subjects : Array (Name × Name × Bool) := #[
    (``Need, `phrase, false),
    (``Continuous.ADEV.Built, `program, false),
    (``Continuous.Deliverable, `target, true),
    (``Continuous.DeliverableAt, `target, true),
    (``Continuous.ChurchExpectation, `integrand, false),
    (``Continuous.IntegrandBound, `integrand, false),
    (``Problib.Measure.Kernel.RadonNikodymDerivative, `kernel, true)]
  let head := site.getAppFn.constName
  match subjects.find? (·.1 == head) with
  | some (_, binder, kernel) =>
      let some argument ← Ch.argumentNamed? head binder site | return site
      unless kernel do
        return argument
      let program ← if head == ``Problib.Measure.Kernel.RadonNikodymDerivative then
          Continuous.kernelSource? argument
        else Continuous.interpretationSource? argument
      return program.getD site
  | none =>
      if let some (_, left, _) := site.eq? then
        if let some program ← Continuous.interpretationSource? left then
          return program
      return site

/-- What a site is about, for the reader, with each unmarked substitution
elided. -/
def siteSubject (site : Expr) : MetaM Expr :=
  return elideSubstitutions (← spelledSubject site)

/-- Edit distance between two names' last components, for the closest
registered heads. Quadratic in the two lengths. -/
def editDistance (left right : String) : Nat := Id.run do
  let right := right.toList
  let mut previous := (List.range (right.length + 1)).toArray
  for (character, row) in left.toList.zip (List.range left.length) do
    let mut current := #[row + 1]
    for (other, column) in right.zip (List.range right.length) do
      let substitution := previous[column]! + if character == other then 0 else 1
      current := current.push
        (min substitution (min (previous[column + 1]! + 1) (current[column]! + 1)))
    previous := current
  return previous[right.length]!

/-- The three registered heads closest to a missing one by name. -/
def closestHeads (head : Name) : MetaM (Array Name) := do
  let key := head.getString!
  let heads := Continuous.registeredHeads (← getEnv)
  let ranked := heads.qsort fun first second =>
    editDistance key first.getString! < editDistance key second.getString!
  return ranked.extract 0 3

/-- The summaries registered at a hole's head, or the missing head and the
closest registered ones. -/
def summaryReport (site : Expr) : MetaM MessageData := do
  let subject ← spelledSubject site
  if subject == site then
    return m!"summaries: none apply to a goal that names no program"
  let call := (Continuous.adevSite? site).isSome ||
    site.isAppOf ``Problib.Measure.Kernel.RadonNikodymDerivative
  let head ← if call then Continuous.callHead? subject else Continuous.termHead? subject
  let some head := head
    | return m!"summaries: the program names no head a summary could key on"
  let entries := Continuous.summariesAt (← getEnv) head
  if entries.isEmpty then
    let closest ← closestHeads head
    let shown := closest.toList.map fun name => m!"`{MessageData.ofConstName name}`"
    return m!"summaries: none is registered for `{MessageData.ofConstName head}`; the \
      closest registered heads are {MessageData.joinSep shown ", "}"
  let shown := entries.toList.map fun entry =>
    m!"`{MessageData.ofConstName entry.declName}` \
      ({Continuous.Summary.SummaryKind.label entry.kind})"
  return m!"summaries at `{MessageData.ofConstName head}`: {MessageData.joinSep shown ", "}"

/-- The value phrases directly below a phrase whose ranges its own range reads:
not a condition's Boolean, and not a tensor's index. -/
def rangeChildren (phrase : Expr) : MetaM (Array Expr) := do
  let mut children := #[]
  for argument in phrase.getAppArgs do
    let type ← whnf (← inferType argument)
    unless type.isAppOf ``Ch.Phrase && type.isApp do
      continue
    -- A phrase's type is indexed by its judgment last.
    let judgment := type.appArg!
    let some ty ← Ch.argumentNamed? ``Ch.Judgment.val `ty (← whnf judgment) | continue
    let ty ← whnf ty
    unless ty.isAppOf ``Ch.Ty.bool || ty.isAppOf ``Ch.Ty.index do
      children := children.push argument
  return children

/-- The phrase where reading a closed value's range stops: descending from the
root through children with no range, the first phrase whose children all have
one. That is a construct outside the fragment, a variable nothing bounds, or a
product of ranges that reach below zero. -/
partial def rangeStop (value : Expr) : MetaM Expr := do
  let value ← whnf value
  for child in ← rangeChildren value do
    if (← Continuous.readRange? child).isNone then
      return ← rangeStop child
  return value

/-- What a closed value's range says about bounding it, when that is why no bound
was found: the range and where it tops out, or where reading it stops. An open
value says nothing. -/
def rangeNote (value : Expr) (positive : Bool) : MetaM (Option MessageData) := do
  let value ← instantiateMVars value
  if value.hasFVar || value.hasMVar then
    return none
  if let some range ← Continuous.readRange? value then
    if positive && range.high ≤ 0 then
      return some m!"its range [{range.low}, {range.high}] tops out at or below zero, so no \
        positive bound covers it"
    return none
  let stop ← rangeStop value
  -- A scalar operation is named by its operation, as the printer reads it.
  if let some (operation, _) ← Ch.Surface.operationApp? stop then
    return some m!"its range stops at `{operation}`"
  let some name := stop.getAppFn.constName? | return none
  if name == ``Ch.Phrase.var then
    return some m!"its range stops at a variable nothing bounds"
  return some m!"its range stops at `{name.getString!}`"

/-- Why a `normalize` delivery took no registered bound, in the terms the
author wrote: no bound at the weight's head, a likelihood that is not a clamped
real weight, or a weight a computation produces. -/
def boundMiss (site : Expr) : MetaM (Option MessageData) := do
  let kernel? ← match site.getAppFn.constName with
    | ``Continuous.Deliverable => Ch.argumentNamed? ``Continuous.Deliverable `target site
    | ``Continuous.DeliverableAt =>
        Ch.argumentNamed? ``Continuous.DeliverableAt `target site
    | _ => pure none
  let some kernel := kernel? | return none
  let some program ← Continuous.interpretationSource? kernel | return none
  match ← Continuous.boundedSite program with
  | .bounded _ weight =>
      let note := match ← rangeNote weight true with
        | some note => m!", and {note}"
        | none => m!""
      let some head ← Continuous.termHead? weight
        | return some m!"rejection: the weight names no head a `@[church]` bound could key \
            on{note}"
      return some m!"rejection: no `@[church]` bound is registered for \
        `{MessageData.ofConstName head}`{note}"
  | .unclamped _ _ =>
      return some m!"rejection: the scored likelihood is a `.nnreal` value, not a clamped \
        real weight `toNNReal w`, so no `@[church]` bound covers it"
  | .computed computation =>
      let function := (← Ch.argumentNamed? ``Ch.Phrase.realFn `function computation).getD
        computation
      return some m!"rejection: the weight is computed by `realFn {function}` before it is \
        scored, so no `@[church]` bound on a value covers it"
  | .other => return none

/-- One line on why a hole is open, and the tools that apply there. -/
def holeExplanation (goal : MVarId) : TacticM MessageData := goal.withContext do
  let site ← instantiateMVars (← goal.getType)
  let reduced ← whnfR site
  if site.isAppOf ``Continuous.ADEV.TargetRegular then
    return m!"the delivered mean slope must reverse sign on the opposite parameter line; \
      this answer premise needs a theorem and is not a samplewise derivative or domination \
      premise"
  if ← alongRelated? site then
    return ← alongExplanation site
  if ← neighborhoodPremise? site then
    return m!"every line through a valid parameter must stay valid for a while; `derive` \
      closes it only when every parameter is valid"
  if let some body ← Continuous.terminationBody? site then
    return m!"almost-sure termination of the recursion at{indentExpr body}\na registered \
      `@[church]` termination fact closes it, and `derive` never assumes it"
  if ← Continuous.isNormalizability site then
    let saved ← saveState
    try
      Continuous.closeNormalizable goal
      saved.restore
      return m!"a registered normalizability lemma closes it"
    catch error =>
      saved.restore
      return error.toMessageData
  if reduced.isAppOf ``Continuous.Deliverable || reduced.isAppOf ``Continuous.DeliverableAt then
    let kernel ← Ch.argumentNamed? reduced.getAppFn.constName! `target reduced
    let source ← match kernel with
      | some kernel => Continuous.interpretationSource? kernel
      | none => pure none
    if let some source := source then
      if ← Continuous.allocatesMemo source then
        return m!"a memo table (`mem`) runs no sampler Choir can lower, so its reads must \
          be rewritten before it is delivered: read the table only at keys the program \
          holds, or bind each read as `let x := t k`, inner reads first"
    let miss := match ← boundMiss reduced with
      | some miss => m!"\n{miss}"
      | none => m!""
    return m!"a `normalize` runs no sampler, so a tool must rewrite it before it is \
      delivered{miss}\n\
      tools: a `@[church]` bound on the real weight `w` of `toNNReal w`, `loopPlan` or \
      `rejectionPlan` from an attempt and its evidence, `importancePlan` from a proposal \
      and its density, `quotientPlan` for an expectation, or a registered \
      `@[church]` answer for the program"
  if let some semantic ← Continuous.semanticHead? site then
    if semantic.side == .law && !semantic.kernel then
      return m!"the law-side fold gives this program no plan\n\
        tools: a held hypothesis of this type, or a `@[church]` `Interpretable` fact for \
        the program"
  if (← Continuous.semanticHead? reduced).any fun head => head.side == .kernel && !head.kernel then
    return m!"the fold has no rule at this program's head constructor\n\
      tools: a `@[church]` law on the program, or the bracket `⟦p ∣ h⟧` with its premise"
  if reduced.isAppOf ``Continuous.ChurchExpectation then
    let some integrand ←
        Ch.argumentNamed? ``Continuous.ChurchExpectation `integrand reduced
      | return m!"no step applies to this {(← registerOf site).label} premise"
    let named := match ← Continuous.termHead? integrand with
      | some head => m!"`{MessageData.ofConstName head}`"
      | none => m!"this integrand"
    let note := match ← rangeNote integrand false with
      | some note => m!", and {note}"
      | none => m!""
    return m!"the integrand's expectation is open: no `@[church]` bound on an \
      `IntegrandBound` is registered for {named}{note}\n\
      tools: a registered `IntegrandBound` for the integrand, whose bound makes the \
      expectation finite, or the expectation and its integral supplied by hand"
  if reduced.isAppOf ``Continuous.ADEV.MissingRule then
    return m!"the fold refuses this value site: its comparison's operand varies, and the \
      missing rule is `{← whnf reduced.appArg!}`"
  if reduced.isAppOf ``Continuous.ADEV.Built then
    let some program ← Ch.argumentNamed? ``Continuous.ADEV.Built `program reduced
      | return m!"no step applies to this {(← registerOf site).label} premise"
    let program ← whnf program
    let construct := match program.getAppFn.constName? with
      | some name => m!"`{name.getString!}`"
      | none => m!"this construct"
    return m!"the fold has no rule for {construct}\n\
      tools: a registered `@[church]` summary for the program that contains it"
  if reduced.isAppOf ``Continuous.MeanSquareConsistent then
    return m!"mean-square consistency is not proved here: a plain mean closes by \
      `monte_carlo_meanSquareConsistent` from a finite second moment, but a ratio of means \
      need not be mean-square consistent\n\
      tools: `self_normalized_consistent` proves a ratio of means consistent in probability \
      where the weight's expectation is nonzero"
  if site.isEq then
    return m!"no registered law cuts it and the equations of `church_semantics` do not \
      close it"
  return m!"no step applies to this {(← registerOf site).label} premise"

/-! ### Lets

`derive` fills a bind of a returned value, a let, with its continuation at the
value, which copies the value into every use of its variable. A chain of lets
that each use the last value twice would double at every step, so a let is
substituted only when the copies stay small. Otherwise the bind keeps its own
rule, which copies nothing. The fold's `fold` entry at such a let says why. -/

/-- The most nodes a substituted let may add: its value's size times its
variable's uses past the first. -/
def letCopyBudget : Nat := 32

/-- A phrase read to its constructor: an alias or a named phrase unfolds, and
so does a substitution not yet carried out. -/
def phraseNode (phrase : Expr) : MetaM Expr := do
  let phrase ← whnfR phrase.consumeMData
  if ← isConstructorApp phrase then
    return phrase
  whnf phrase

/-- The nodes of a phrase: each constructor counts once, and so does every
subterm of `Phrase` type below it. -/
partial def phraseSize (phrase : Expr) : MetaM Nat := do
  let mut size := 1
  for argument in (← phraseNode phrase).getAppArgs do
    if (← whnfR (← inferType argument)).isAppOf ``Ch.Phrase then
      size := size + (← phraseSize argument)
  return size

/-- The index a variable spells, from `Var.head` and `Var.tail`. -/
partial def varIndex? (boundVar : Expr) : MetaM (Option Nat) := do
  match (← whnfR boundVar.consumeMData).getAppFnArgs with
  | (``Ch.Var.head, _) => return some 0
  | (``Ch.Var.tail, arguments) =>
      let some rest := arguments.back? | return none
      return (← varIndex? rest).map (· + 1)
  | _ => return none

/-- The `List.cons` layers a context spells before its tail. -/
partial def consDepth (context : Expr) : MetaM Nat := do
  match (← whnfR context).getAppFnArgs with
  | (``List.cons, #[_, _, tail]) => return (← consDepth tail) + 1
  | _ => return 0

/-- The uses of the variable `index` binders out in a phrase. A subterm's
context spells the binders above it, so each child reads the index shifted by
the layers its context adds. -/
partial def boundUses (phrase : Expr) (index : Nat) : MetaM Nat := do
  let phrase ← phraseNode phrase
  let type ← whnfR (← inferType phrase)
  let some context := type.getAppArgs[0]? | return 0
  if phrase.isAppOf ``Ch.Phrase.var then
    return if (← varIndex? phrase.appArg!) == some index then 1 else 0
  let outer ← consDepth context
  let mut uses := 0
  for argument in phrase.getAppArgs do
    let argumentType ← whnfR (← inferType argument)
    if argumentType.isAppOf ``Ch.Phrase then
      let some inner := argumentType.getAppArgs[0]? | continue
      uses := uses + (← boundUses argument (index + (← consDepth inner) - outer))
  return uses

/-- A let's value and continuation, when a program is a bind of a return. -/
def letParts? (program : Expr) : MetaM (Option (Expr × Expr)) := do
  let some #[source, continuation] ←
      Continuous.explicitArguments? ``Ch.Phrase.bind (← whnf program) | return none
  let some #[value] ← Continuous.explicitArguments? ``Ch.Phrase.ret (← whnf source)
    | return none
  return some (value, continuation)

/-- A let's value size and its variable's uses. -/
def letCost (value continuation : Expr) : MetaM (Nat × Nat) :=
  return (← phraseSize value, ← boundUses continuation 0)

/-- Whether a let is substituted: its value is one node, a variable or a
literal, its variable is used at most once, or the copies stay within
`letCopyBudget`. -/
def letSubstitutes (size uses : Nat) : Bool :=
  size ≤ 1 || uses ≤ 1 || size * (uses - 1) ≤ letCopyBudget

/-- Why a fold site that is a let was not substituted, when it was not. -/
def letNote? (site : Expr) : MetaM (Option MessageData) := do
  let some (program, _, _, _) := Continuous.adevSite? site | return none
  let some (value, continuation) ← letParts? program | return none
  let (size, uses) ← letCost value continuation
  if letSubstitutes size uses then
    return none
  return some m!"the let is not substituted: its value has {size} nodes and its variable \
    {uses} uses, so the copies pass the budget of {letCopyBudget} nodes"

/-- The trace, one line per entry. -/
def renderTrace (entries : Array TraceEntry) : MetaM MessageData := do
  let lines ← entries.mapM fun entry => do
    let declaration := match entry.declaration with
      | some name => m!" `{MessageData.ofConstName name}`"
      | none => m!""
    let line := m!"{entry.register.label} {entry.event.label}{declaration} at \
      {← siteSubject entry.site}"
    if entry.event == .fold then
      if let some note ← letNote? entry.site then
        return m!"{line}\n{note}"
    return line
  return MessageData.joinSep lines.toList "\n"

/-- Why an attempt did not answer, in one line naming its template. A tie has
no line of its own: the kept template's line names it. -/
def Attempt.line (attempt : Attempt) : MetaM (Option MessageData) := do
  let template ← unresolveNameGlobal attempt.template
  match attempt.obstruction with
  | some (.premise role type) =>
      return some m!"`{template}` leaves its premise `{role}`: {type}"
  | some (.parameters parameters) =>
      let named := parameters.toList.map fun parameter => m!"({parameter} := …)"
      return some m!"`{template}` needs {parameters.toList}; \
        `cut_with {template} {MessageData.joinSep named " "}` supplies \
        {if parameters.size == 1 then "it" else "them"}"
  | some (.budget _ true) => return some m!"the search budget ran out before `{template}`"
  | some (.budget (some limit) false) =>
      return some m!"`{template}` was not established within {limit} thousand heartbeats"
  | some (.budget none false) => return some m!"`{template}` reached the maximum recursion depth"
  | some .tied | none => return none

/-- The template lines of a run's selections: each template that did not
answer, with why, once per site, then each goal that fixed more than one and
the one kept. Empty when there is none. -/
def renderSelections (selections : Array Selection) : MetaM MessageData := do
  let subject (selection : Selection) : MetaM MessageData :=
    selection.goal.withContext do addMessageContext m!"{← siteSubject selection.site}"
  let mut lines := m!""
  let mut seen : Array (Name × Expr) := #[]
  for selection in selections do
    for attempt in selection.attempts do
      if attempt.tried && !selection.passedOver attempt then
        continue
      let some line ← attempt.line | continue
      if seen.contains (attempt.template, selection.site) then
        continue
      seen := seen.push (attempt.template, selection.site)
      lines := m!"{lines}\n{line}, at{indentD (← subject selection)}"
  let mut shown := !seen.isEmpty
  for selection in selections do
    let determined := selection.determined
    let some kept := selection.kept | continue
    if determined.size ≤ 1 then
      continue
    shown := true
    let others ← (determined.filter (· != kept)).toList.mapM unresolveNameGlobal
    let tied ← (selection.tied.filter (· != kept)).toList.mapM unresolveNameGlobal
    let tie := if tied.isEmpty then m!""
      else m!", {tied} tied with it, which a plain `derive` rejects,"
    lines := m!"{lines}\n`{← unresolveNameGlobal kept}` applied; {others} also determined \
      by the goal{tie} and `derive using [t]` pins one, at{indentD (← subject selection)}"
  return if shown then m!"\ntemplates:{lines}" else m!""

/-- The residual telescope, one hole at a time: its register, its goal, why it
is open, and the summaries at its head. The first hole is the focused one.
`explain` gives the reason for a hole the tactic side knows better, such as a
fold site whose body the run undid. -/
def renderHoles (holes : List MVarId)
    (explain : MVarId → TacticM (Option MessageData) := fun _ => pure none) :
    TacticM MessageData := do
  if holes.isEmpty then
    return m!"holes: none"
  let reports ← holes.mapM fun hole => hole.withContext do
    let site ← instantiateMVars (← hole.getType)
    let explanation ← match ← explain hole with
      | some explanation => pure explanation
      | none => holeExplanation hole
    addMessageContext m!"{(← registerOf site).label} hole at {← siteSubject site}\n\
      {explanation}\n{← summaryReport site}"
  return m!"holes:\n{MessageData.joinSep reports "\n\n"}"

end RePPL.Ag
