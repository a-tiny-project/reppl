module

public import RePPL.Ch.Registry.Provenance
public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.Exact.Delivery
public import RePPL.Meta.Kernel
public import RePPL.Inference.Core.Tactic.LoadFault
public import RePPL.Inference.Density.Request
public import RePPL.Inference.Exact.Tools
public import RePPL.Inference.Exact.Forms.MonteCarlo
public import RePPL.Ch.Registry.Arguments
public import RePPL.Ch.Surface.Call
public import RePPL.Ch.Surface.Program.Layer
public import RePPL.Ch.Surface.Program.View
public import RePPL.Inference.Density.Likelihood
public import RePPL.Ch.Meaning.Retry.Rule
public import RePPL.Ch.Meaning.Retry.Kernel
public import RePPL.Inference.Density.Kind
public import RePPL.Ch.Meaning.Inversion
meta import Trust.Claim
public meta import RePPL.Ch.Registry.Provenance
public meta import RePPL.Ch.Registry.Arguments
public meta import RePPL.Ch.Surface.Call
public meta import RePPL.Ch.Surface.Program.Layer
public meta import RePPL.Inference.Density.Kind
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.ElabTerm
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.ElabTerm
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.ForEachExpr
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.ForEachExpr
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Tactic.Util
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Util
import all Lean.Parser.Extension
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Extension
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Registered summaries for continuous derivation.

A derivation cuts at a code index when a registered fact covers it. This module
holds those facts and the search that finds them. Each fact is an ordinary Lean
declaration that a person can read, cite, and reuse. One attribute, `@[church]`,
registers it, because registering is one act: telling `derive` a fact about a
named Church function. The attribute reads which of ten kinds the fact is from
the declaration's type:

- A law `⟦f args⟧ = K args` names the library kernel a named Church function
  denotes.
- A rewrite `∀ input, D input → ⟦lhs⟧ input = ⟦rhs⟧ input` names a program
  rewrite that preserves the kernel on the domain `D`. The global forms
  `⟦lhs⟧ = ⟦rhs⟧` and `∀ input, ⟦lhs⟧ input = ⟦rhs⟧ input` are the domain
  `fun _ => True`. A law and a rewrite are both equations, and the right side
  tells them apart: a rewrite's is another program's kernel, and a law's is a
  library kernel. Under normalization, an equality up to a positive finite scalar
  is also measure preserving, and `scaledRewrite` states that form.
- An ADEV summary `… → Built environment result (f args) loss` names the ADEV
  fold's whole build at a call of `f`: its interpretation, its generated
  program, and their soundness. A call elaborates to `f.subst σ`, so the entry
  is keyed by `f` read through the substitution.
- A safety fact `Safe (f args) univ`, or a reading `FirstOrderInterpretation
  environment result (f args)`, names a program's safety everywhere, for a
  program reflection does not close, such as a promoted retry whose mass one
  reflection leaves open. `derive` cites it at every call of `f`, on any
  region.
- A density certificate `… → Kernel.RadonNikodymDerivative (⟦i⟧.precomp encode
  measurable) reference` names a density of `f`, at any interpretation `i` and
  any request encoding, so one certificate serves every call site. The
  reference is a Lean kernel or another program's kernel.
- An integral certificate `… → ∀ parameter, HasRealIntegral ((⟦i⟧.precomp
  encode measurable).toFun parameter) f (value parameter)` names the finite
  signed integral of `f` under a named program at each point a request encodes,
  at any interpretation `i`. `derive` closes a real-integral request's law from
  it, and the value it names is delivered by a registered realizer.
- A density realizer `… → Realizer interface density` names how a density is
  delivered, keyed by the density's head, which is how the certificate names it.
- A complete `Answer` names an answer family indexed by the library kernel
  family it answers about.
- A `ChurchBound w` names a pure positive real bound on the real Church weight
  `w`. At a sampling request on `promote (normalizeOk (condition proposal
  (toNNReal w)))`, `derive` synthesizes the rejection attempt from it and
  delivers the promoted retry.
- An `IntegrandBound f` names a two-sided bound on the real Church integrand
  `f`. At an unbiased estimate of `f`'s expectation, `derive` closes the
  expectation from it. The two bounds are separate kinds, so each tool consumes
  only its own.
- A normalizability lemma `IsNormalizable (⟦f args⟧ input)` names the positive
  finite evidence of a named Church function. `church_premise` closes the
  mass premise a normalized delivery leaves with one.
- A retry acceptance names an attempt `a` that accepts with positive
  probability at every environment, on the meaning side as `∀ point, 0 <
  ((denoteOn a univ).get safe point).val.val (retryAccepted ty)`, or on the law
  side as `∀ r : FirstOrderInterpretation e (.sum .unit o) a, RetryAccepts r`.
  `derive` closes a promoted retry of `a` from either, through
  `promote_retry_safe` or `promote_retry`.

- An inversion `… → Inverts value _ expected outer current _ recover _` names
  how a value a program returns is read back to a value its scope binds, one
  construct at a time. It is keyed by the constructor at the value's head, and
  `derive` applies it when a density certificate asks which phrase recovers a
  bound value from a result.

Each entry is keyed by the head constant of the Church term or kernel family it
is about, so a search asks for one head rather than folding over the whole
registry. Matching stays syntactic: nothing is reified from a kernel back into
code.

The registry is a flat array and a search filters it by head. The array holds
one entry per registered declaration, which is tens of entries, so the scan is
bounded by the library's own size and not by the program being derived.

This module imports `Lean`. It is loaded by `RePPL.Inference.Derive`, which `RePPL`
already imports, so `import RePPL` still loads exactly the compiler modules an
elaborator needs.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Registry

open Kind

open Lean Meta
open Probability.Measure Probability.Real
open RePPL.Ch.Syntax.Core (Ctx)
open RePPL.Ch.Syntax.Type (Grade Ty)
open RePPL.Ch.Registry.Arguments (argumentNamed?)

/-- A registered fact: the declaration, its kind, and the head constant of the
Church term or kernel family it is about. A law or rewrite that states its
program as a call `f.subst σ` is keyed by `f` and marked `call`. It is a
candidate only at calls of `f` (`callSummariesFor`), and every other lookup
sees only the facts stated at `f` itself: matching a fact about `f` against a
call of `f`, or the reverse, would reduce the substitution through `f`'s body. -/
structure Summary where
  declName : Name
  kind : Kind.SummaryKind
  head : Name
  call : Bool := false
  deriving Inhabited, BEq, Repr

namespace Summary

/-- The word `derive?` prints for each kind. -/
def SummaryKind.label : Kind.SummaryKind → String
  | .law => "law"
  | .rewrite => "rewrite"
  | .answer => "answer"
  | .bound => "bound"
  | .integrandBound => "integrand bound"
  | .normalizable => "normalizable"
  | .termination => "termination"
  | .adev => "adev summary"
  | .interpretation => "interpretation"
  | .certificate => "certificate"
  | .integral => "integral certificate"
  | .realizer => "realizer"
  | .ceiling => "ceiling"
  | .admission => "admission"
  | .inversion => "inversion"

end Summary

/-- How `derive` tries a registered fact at a goal with its head. -/
inductive SummaryCut where
  /-- Read by its own step, never tried as a cut. -/
  | step
  /-- `exact f`, or `exact f ..`. -/
  | exact
  /-- `exact f`, or `apply f`. -/
  | exactOrApply
  deriving BEq, Inhabited, Repr

/-- How `derive` tries a fact of this kind at a goal with its head. A
normalizability lemma, an ADEV summary, a certificate, a retry acceptance, a
ceiling and an admission are each read by their own step. -/
def _root_.RePPL.Inference.Density.Kind.SummaryKind.cut : SummaryKind → SummaryCut
  | .law | .rewrite | .answer | .interpretation | .integral | .realizer => .exact
  | .bound | .integrandBound => .exactOrApply
  | .normalizable | .termination | .adev | .certificate | .ceiling | .admission | .inversion =>
      .step

/-- Whether the failure report lists the head of a fact of this kind. A retry
acceptance, a ceiling or an admission closes no goal the report is about. -/
def _root_.RePPL.Inference.Density.Kind.SummaryKind.reported : SummaryKind → Bool
  | .termination | .ceiling | .admission | .inversion => false
  | .law | .rewrite | .answer | .bound | .integrandBound | .normalizable | .adev
    | .interpretation | .certificate | .integral | .realizer => true

/-- What the trace records when a step uses a registered fact. -/
inductive SummaryFiring where
  /-- Nothing: the step still closed its goal by computation. -/
  | unrecorded
  /-- A proposition the fact closed. -/
  | closed
  /-- A cut at the fact. -/
  | cut
  deriving BEq, Inhabited, Repr

/-- What the trace records for a fact of this kind. An admission decides syntax
the step would otherwise reduce, so the step reads as computation; a
normalizability lemma and a retry acceptance close their propositions. -/
def _root_.RePPL.Inference.Density.Kind.SummaryKind.firing : SummaryKind → SummaryFiring
  | .admission | .inversion => .unrecorded
  | .normalizable | .termination => .closed
  | .law | .rewrite | .answer | .bound | .integrandBound | .adev | .interpretation
    | .certificate | .integral | .realizer | .ceiling => .cut

/-- Every kind, in the order `summaryOf?` reads a statement against them. A law
and a rewrite share the equation shape, so they come after every kind whose
reader looks for a constant of its own. -/
def _root_.RePPL.Inference.Density.Kind.SummaryKind.all : List SummaryKind :=
  [.adev, .interpretation, .certificate, .integral, .realizer, .answer, .bound, .integrandBound,
    .normalizable, .termination, .ceiling, .admission, .inversion, .law, .rewrite]

/-- `SummaryKind.all` lists every kind, so a ranked lookup over it leaves none
out. -/
theorem Kind.SummaryKind.mem_all (kind : SummaryKind) : kind ∈ Kind.SummaryKind.all := by
  cases kind <;> simp [Kind.SummaryKind.all]

/-- The statement a fact of this kind makes, as the refusal of a statement no
reader recognizes lists it. -/
def _root_.RePPL.Inference.Density.Kind.SummaryKind.shape : SummaryKind → String
  | .law => "a law `⟦f args⟧ = K args`"
  | .rewrite => "a rewrite `⟦lhs⟧ = ⟦rhs⟧` (pointwise or on a domain as well)"
  | .adev => "an ADEV summary concluding `Built environment result (f args) loss`"
  | .interpretation => "a `FirstOrderInterpretation environment result (f args)`"
  | .certificate =>
      "a density certificate `RadonNikodymDerivative (⟦i⟧.precomp encode measurable) reference`"
  | .integral =>
      "an integral certificate `∀ parameter, HasRealIntegral \
      ((⟦i⟧.precomp encode measurable).toFun parameter) f (value parameter)`"
  | .realizer => "a density `Realizer`"
  | .answer => "an `Answer`"
  | .bound => "a `ChurchBound w`"
  | .integrandBound => "an `IntegrandBound f`"
  | .normalizable => "`IsNormalizable (⟦f args⟧ input)`"
  | .termination =>
      "a retry acceptance \
      `∀ point, 0 < ((denoteOn a univ).get safe point).val.val (retryAccepted ty)`"
  | .ceiling => "a ceiling `CeilingFact f c`"
  | .admission => "an admission `f.admitted = true`"
  | .inversion => "an inversion `Inverts value _ expected outer current _ recover _`"

/-- Every shape `@[church]` accepts, in reading order. -/
def _root_.RePPL.Inference.Density.Kind.SummaryKind.accepted : String :=
  let shapes := SummaryKind.all.map Kind.SummaryKind.shape
  ", ".intercalate shapes.dropLast ++ ", or " ++ shapes.getLast!

/-- The registered summaries, in the order `derive` tries them. Imported global
registrations come in import order, then the module's own, in registration
order. A `local` registration holds until the end of the enclosing section,
namespace or file, and no importer sees it. A `scoped` one holds while its
namespace is open, in its module and in any importer that opens it, after the
global registrations present when the namespace opened. -/
initialize summaryExtension : ScopedEnvExtension Summary Summary (Array Summary) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := fun _ entry => pure entry
    toOLeanEntry := id
    addEntry := Array.push
  }

/-- Every registered summary, in registration order. -/
@[trust_claim] def summaries (environment : Environment) : Array Summary :=
  summaryExtension.getState environment

/-- The registered summaries about one head constant, of one kind. -/
@[trust_claim] def summariesFor (environment : Environment) (kind : Kind.SummaryKind)
    (head : Name) : Array Summary :=
  (summaries environment).filter fun entry =>
    entry.kind == kind && entry.head == head && !entry.call

/-- The registered summaries about one head constant, of any kind. -/
@[trust_claim] def summariesAt (environment : Environment) (head : Name) : Array Summary :=
  (summaries environment).filter fun entry => entry.head == head && !entry.call

/-- The laws or rewrites of one kind stated at calls of one head constant. -/
@[trust_claim] def callSummariesFor (environment : Environment) (kind : Kind.SummaryKind)
    (head : Name) : Array Summary :=
  (summaries environment).filter fun entry => entry.kind == kind && entry.head == head && entry.call

/-- `summariesFor` in the current environment. -/
def consultFor (kind : Kind.SummaryKind) (head : Name) : CoreM (Array Summary) := do
  return summariesFor (← getEnv) kind head

/-- `callSummariesFor` in the current environment. -/
def consultCalls (kind : Kind.SummaryKind) (head : Name) : CoreM (Array Summary) := do
  return callSummariesFor (← getEnv) kind head

/-- The summaries of any of `kinds` about one head, for a request that ranks
them together. -/
def consultAt (kinds : Array Kind.SummaryKind) (head : Name) : CoreM (Array Summary) := do
  return (summariesAt (← getEnv) head).filter (kinds.contains ·.kind)

/-- The heads the registry knows, for the failure report: those of the kinds
it reports (`SummaryKind.reported`). -/
@[trust_claim] def registeredHeads (environment : Environment) : Array Name :=
  (summaries environment).foldl (init := #[]) fun heads entry =>
    if !entry.kind.reported || heads.contains entry.head then heads else heads.push entry.head

/-- Law evidence is a program's safety; first-order observations read its
kernel through HigherOrder.FirstOrderInterpretation. -/
inductive SemanticSide where
  | law
  deriving BEq, Inhabited

/-- An interpretation head as `derive` reads one: a kernel read from an
interpretation (`⟦i⟧` or `⟦i⟧ input`), or a goal or premise asking for one. -/
structure SemanticHead where
  side : SemanticSide
  /-- The constant at the head: a kernel's projection, or the goal's type. -/
  head : Name
  /-- Whether the head is a kernel rather than a goal. -/
  kernel : Bool
  /-- The Church program interpreted. -/
  program : Expr
  /-- The interpretation a kernel is read from. -/
  interpretation? : Option Expr := none

/-- A kernel projection as written, `⟦i⟧`, on either side, with the
interpretation it reads, the projection's `i`. Nothing is unwrapped or
reduced. -/
def kernelProjection? (expression : Expr) : MetaM (Option (SemanticSide × Expr)) := do
  let some interpretation ←
      argumentNamed? ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel `i expression
    | return none
  return some (.law, interpretation)

/-- A kernel applied to an environment, `⟦i⟧ input`, read as the kernel,
`Kernel.toFun`'s `self`. -/
def unappliedKernel (expression : Expr) : MetaM Expr := do
  return (← argumentNamed? ``Probability.Measure.Kernel.toFun `self expression).getD expression

/-- A safety goal `Safe p region` as written, before `Safe` unfolds: its
program and its region, at any region. -/
def safeGoal? (target : Expr) : MetaM (Option (Expr × Expr)) := do
  let some program ← argumentNamed? ``Ch.Meaning.Safe `phrase target | return none
  let some region ← argumentNamed? ``Ch.Meaning.Safe `region target | return none
  return some (program, region)

/-- The one matcher every reader of an interpretation head in `derive`
reaches. A kernel is `⟦i⟧` or `⟦i⟧ input` of a safe reading, and a goal is
`FirstOrderInterpretation e o p` or `Safe p univ`; safety on a smaller region
is not a law's domain and is not matched here (`Continuous.safeGoal?` in
`RePPL/Inference/Derive/Continuous.lean` reads it). A kernel names its program among
its own arguments. Goals are read before any reduction, since `Safe` is an
abbreviation. -/
@[trust_claim] def semanticHead? (expression : Expr) : MetaM (Option SemanticHead) := do
  let expression ← instantiateMVars expression
  let kernel ← unappliedKernel expression
  if let some (side, interpretation) ← kernelProjection? kernel then
    let some program ← argumentNamed? ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel `p kernel
      | return none
    return some {
      side, head := ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel, kernel := true, program,
      interpretation? := interpretation }
  let goal (head : Name) (program : Expr) : SemanticHead :=
    { side := .law, head, kernel := false, program }
  if let some program ← argumentNamed? ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation `p expression then
    return some (goal ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation program)
  let some (program, region) ← safeGoal? expression | return none
  return if region.isAppOf ``Probability.Measure.Set.univ then
      some (goal ``Ch.Meaning.Safe program)
    else none

/-- A `fix` node's condition, as `FixHeld` states it. A split that reduced the
abbreviation leaves its existential, which is read back here by unifying it
with `FixHeld` at fresh arguments. Anything else is `none`, in a state left as
it was. -/
def fixHeldGoal? (target : Expr) : MetaM (Option Expr) := do
  let target ← instantiateMVars target
  if target.consumeMData.isAppOf ``Ch.Meaning.Safe.FixHeld then return some target.consumeMData
  unless target.consumeMData.isAppOf ``Exists do return none
  let saved ← saveState
  let held ← mkConstWithFreshMVarLevels ``Ch.Meaning.Safe.FixHeld
  let (arguments, _, _) ← forallMetaTelescopeReducing (← inferType held)
  let candidate := mkAppN held arguments
  if ← isDefEq candidate target then
    let candidate ← instantiateMVars candidate
    unless candidate.hasExprMVar do return some candidate
  saved.restore
  return none

/-- Whether a region is `univ` as written. -/
def isUniv (region : Expr) : MetaM Bool := do
  return (← instantiateMVars region).consumeMData.isAppOf ``Probability.Measure.Set.univ

/-- The whole space of a program's environments, at the carrier its context's
`Region` names. -/
def wholeSpace (program : Expr) : MetaM Expr := do
  let (``Ch.Syntax.Core.Phrase, #[context, _]) := (← whnfR (← inferType program)).getAppFnArgs
    | throwError "derive: not a Church phrase{indentExpr program}"
  let some region ← unfoldDefinition? (mkApp (mkConst ``Ch.Meaning.Safe.Region) context)
    | throwError "derive: `Region` does not unfold"
  let (``Probability.Measure.Set, #[carrier]) := region.getAppFnArgs
    | throwError "derive: a region that is not a set of environments{indentExpr region}"
  mkAppOptM ``Probability.Measure.Set.univ #[carrier]

/-- `Safe program univ`, the domain a law fact states. -/
def safeEverywhere (program : Expr) : MetaM Expr := do
  mkAppM ``Ch.Meaning.Safe #[program, ← wholeSpace program]

/-- A proof of `Safe program univ` read on `region`: itself at `univ`, and
through `safe_restrict` on any other region, every point of which `univ`
holds. -/
def safeOn (proof program region : Expr) : MetaM Expr := do
  if ← isUniv region then return proof
  let some (_, univ) ← safeGoal? (← inferType proof)
    | throwError "derive: not a safety proof"
  let .forallE _ carrier _ _ ← whnfR (← whnfR (← inferType region))
    | throwError "derive: a region that is not a set of environments"
  let included ← withLocalDeclD `point carrier fun point =>
    withLocalDeclD `held (mkApp region point) fun held =>
      mkLambdaFVars #[point, held] (mkConst ``True.intro)
  mkAppOptM ``Ch.Meaning.Safe.safe_restrict
    #[none, none, program, univ, region, included, proof]

/-- The Church program a kernel is read from, on either side. A registered law
or rewrite states its left side as `⟦i⟧` or as `⟦i⟧ input`, so a kernel applied
to an environment is unwrapped first. Nothing else is reduced. -/
@[trust_claim] def interpretationSource? (expression : Expr) : MetaM (Option Expr) := do
  let some head ← semanticHead? expression | return none
  return if head.kernel then some head.program else none

def lawDeliveryTarget? (expression : Expr) : MetaM (Option Expr) := do
  let expression ← instantiateMVars expression
  unless expression.isAppOf ``Core.Answer || expression.isAppOf ``Exact.Delivery.At do
    return none
  let expression ← whnfR expression
  let some subject ← argumentNamed? ``Core.Answer `S expression | return none
  unless subject.isAppOf ``Core.Answer.identitySubject do return none
  let some request ← argumentNamed? ``Core.Answer `r expression | return none
  unless request.isAppOf ``Exact.Delivery.requestAt do return none
  argumentNamed? ``Core.Answer `source expression

def deliveryLawSource? (law : Expr) : MetaM (Option (Expr × Expr)) := do
  let some program ← argumentNamed? ``Exact.Delivery.law `program law | return none
  let some safe ← argumentNamed? ``Exact.Delivery.law `safe law | return none
  return some (program, safe)

def lawDeliverySource? (expression : Expr) : MetaM (Option (Expr × Expr)) := do
  let some law ← lawDeliveryTarget? expression | return none
  deliveryLawSource? law

/-- The head constant of a Church term, as written. Nothing is reduced: a
summary is about a named Church function, and unfolding that name would key
every summary by the constructor its body happens to start with. Matching a
goal therefore matches the name the goal spells, which is what makes the search
syntactic. -/
@[trust_claim] def termHead? (expression : Expr) : MetaM (Option Name) := do
  return (← instantiateMVars expression).getAppFn.constName?

/-- The head of a program the ADEV fold meets. A call of a named Church
function elaborates to a call of `f` beneath metadata (`Surface.Call`, in either
spelling), and reducing it unfolds `f`'s body, so the call's arguments are
looked through and nothing else is. -/
@[trust_claim] def callHead? (program : Expr) : MetaM (Option Name) := do
  let program := (← instantiateMVars program).consumeMData
  if let some call := Ch.Surface.Call.read? program then
    return ← termHead? call.callee.consumeMData
  termHead? program

/-- The arguments of the ADEV fold read at a plan: written `adevBuild p environment
result loss`, as an arm reads its child, `(adevStep p).plan environment result loss`,
or as a promoted bind reads its total normalizer's source, `(adevStep
(normalizeTotal p)).inner environment result loss`. -/
@[trust_claim] def adevPlanArguments? (plan : Expr) : Option (Array Expr) := do
  -- A dependent plan states its next site applied to the earlier result.
  match plan.consumeMData.headBeta.getAppFnArgs with
  | (`RePPL.Inference.ADEV.Plan.adevBuild, arguments) =>
      guard (arguments.size == 7)
      return arguments
  | (`RePPL.Inference.ADEV.Plan.AdevStep.plan, #[_, _, _, step, environment, result, side, loss]) =>
      let (`RePPL.Inference.ADEV.Plan.adevStep, #[context, judgment, program]) :=
          step.consumeMData.getAppFnArgs | none
      return #[context, judgment, program, environment, result, side, loss]
  | (`RePPL.Inference.ADEV.Plan.AdevStep.inner, #[_, _, _, step, environment, result, side, loss]) =>
      let (`RePPL.Inference.ADEV.Plan.adevStep, #[_, _, phrase]) := step.consumeMData.getAppFnArgs | none
      let (head, #[context, value, source]) := phrase.consumeMData.getAppFnArgs | none
      guard (head == ``Ch.Syntax.Core.Phrase.normalizeTotal || head == ``Ch.Syntax.Core.Code.normalizeTotal)
      let judgment := mkApp2 (mkConst ``Ch.Syntax.Core.Judgment.code) (mkConst ``Grade.sfin) value
      return #[context, judgment, source, environment, result, side, loss]
  | _ => none

/-- A site of the ADEV fold: the unreduced premise `(adevBuild p environment
result loss).Premise`, read as its program, environment, result, and loss.
`derive` decides here, before reduction unfolds `p`. -/
@[trust_claim] def adevSite? (target : Expr) : Option (Expr × Expr × Expr × Expr) := do
  let (``Refinement.Premise, #[_, plan]) := target.consumeMData.getAppFnArgs | none
  let #[_, _, program, environment, result, _, loss] ← adevPlanArguments? plan | none
  return (program, environment, result, loss)

/-- Whether a proposition must hold along every curve and related dual
environment, as the ADEV fold's value premises do: `AlongRelated`, or the same
quantifiers written out, as a summary's premise states them. -/
@[trust_claim] def alongRelated? (target : Expr) : MetaM Bool := do
  if target.isAppOf `RePPL.Inference.ADEV.Rules.AlongRelated then return true
  unless target.isForall do return false
  forallBoundedTelescope target (some 3) fun binders _ => do
    let some related := binders[2]? | return false
    return (← whnfR (← inferType related)).isAppOf `RePPL.Inference.ADEV.Dual.Relation.EnvRelated

/-- Whether a proposition is the directional plan's premise: every line
through a valid parameter stays valid for a while. -/
@[trust_claim] def neighborhoodPremise? (target : Expr) : MetaM Bool := do
  unless target.isForall do return false
  forallTelescope target fun _ body =>
    return body.isAppOf `RePPL.Inference.ADEV.Requests.Directional.DirectionalNeighborhood

/-- Whether a proposition is one the ADEV fold states and `derive` decides. -/
@[trust_claim] def foldPremise? (claim : Expr) : MetaM Bool := do
  return (← alongRelated? claim) || (← neighborhoodPremise? claim)

def definitionBody? (program : Expr) : MetaM (Option Expr) := do
  return (← Ch.Surface.Program.View.ProgramView.definitionEquation? program).map Prod.fst

/-- The interpretations `derive` keeps at names (`keepInterpretations`,
`RePPL/Inference/Derive.lean`). The set is exported, so a file that imports a kept name
reads it as one. Its mode is `noncomputable`'s, since a name is kept on whichever
branch elaborates the request. -/
initialize keptInterpretationTag : TagDeclarationExtension ←
  mkTagDeclarationExtension (asyncMode := .sync)

/-- Record `name` as an interpretation `derive` keeps. -/
def markKeptInterpretation (env : Environment) (name : Name) : Environment :=
  keptInterpretationTag.tag env name

/-- The kept interpretations whose run held `reppl.derive.production` and passed
its check (`Production.keptUnderProduction`, `RePPL/Inference/Derive/Production.lean`).
Exported, as `keptInterpretationTag` is. -/
initialize keptUnderProductionTag : TagDeclarationExtension ←
  mkTagDeclarationExtension (asyncMode := .sync)

/-- Record that the run that kept `name` held `reppl.derive.production` and
passed its check. -/
def markKeptUnderProduction (env : Environment) (name : Name) : Environment :=
  keptUnderProductionTag.tag env name

/-- A kept interpretation's body, when `interpretation` is a name `derive` kept,
read by one delta step. A definition of the same type and shape written or
registered by hand is not read: a reader sees through only the names `derive`
added for terms it derived. -/
def keptInterpretationBody? (interpretation : Expr) : MetaM (Option Expr) := do
  let .const head levels := interpretation | return none
  unless keptInterpretationTag.isTagged (← getEnv) head do
    return none
  let .defnInfo info ← getConstInfo head | return none
  return some (info.value.instantiateLevelParams info.levelParams levels)

/-- A fact `derive` proved for a named callee of this file
(`RePPL/Inference/Derive.lean`). `citeCallee` proves `Safe callee univ` at an
auxiliary theorem `aux` and leaves `statement` empty. `recordRootFacts` names
the declaration a run was proving as `aux` and keeps the run's root as
`statement`: `Safe callee univ` or an interpretation of `callee`. `record` is
every declaration the fact's own derivation named, the earlier facts it cited
among them. -/
structure CalleeFact where
  callee : Expr
  aux : Name
  record : Array Name
  statement : Option Expr := none

/-- The callee facts of this file. The state is not exported, an auxiliary
theorem carries no attribute or tag, and nothing reads an imported one into the
state, so a file derives its own facts whatever it imports, in whatever order.

Within the file the facts are file-wide, in declaration order: a request sees
every fact an earlier declaration proved, under either elaboration mode, a
fact proved inside a theorem's proof among them. That is `.sync`, the mode the
keep registry uses. Its price is that each read waits for
every earlier declaration's proof branch. Under `.local` a fact proved in a
theorem's branch stayed there, so reuse, the citing declaration, and the work
done all changed with `Elab.async`. A fact's name still does: Lean's name
generator gives a declaration proved on a branch the branch's index, so
`r._callee_7` becomes `r._callee_1_7`. -/
initialize calleeFacts : EnvExtension (Array CalleeFact) ←
  registerEnvExtension (pure #[]) (asyncMode := .sync)

/-- This file's fact for `callee`, when the environment still holds it and, for
a fact that names a declaration by its root, the declaration states that root. -/
def calleeFact? (env : Environment) (callee : Expr) : Option CalleeFact :=
  (calleeFacts.getState env).find? fun fact => fact.callee == callee &&
    (env.find? fact.aux).any fun info => fact.statement.all (· == info.type)

/-- The record of the fact this file derived at `aux`. -/
def calleeRecord? (env : Environment) (aux : Name) : Option (Array Name) :=
  ((calleeFacts.getState env).find? (·.aux == aux)).map (·.record)

/-- The constants of `term`, with those of the proof of each theorem among
them that `follow` accepts, and so on through those proofs. -/
partial def constantsThrough (env : Environment) (follow : Name → Bool) (term : Expr)
    (seen : NameSet := {}) : NameSet :=
  term.getUsedConstants.foldl (init := seen) fun seen name =>
    if seen.contains name then seen
    else
      match follow name, env.find? name with
      | true, some (.thmInfo fact) => constantsThrough env follow fact.value (seen.insert name)
      | _, _ => seen.insert name

def memoAllocationFuel : Nat := 1024

/-- A program at its head constructor, read from its syntax: each reducible
alias and registered named program is read as its definition's body at its
arguments, one at a time, as `unfold` would, until a `Phrase` constant heads
it. Nothing is reduced, so a program the reading cannot follow within `fuel`
has no head. -/
def phraseHead? (fuel : Nat) (program : Expr) : MetaM (Option Expr) := do
  let view ← Ch.Surface.Program.View.ProgramView.read fuel program
    (fun current => return current.getAppFn.constName?.any ((``Ch.Syntax.Core.Phrase).isPrefixOf ·))
    true
  return if view.program.getAppFn.constName?.any ((``Ch.Syntax.Core.Phrase).isPrefixOf ·) then
    some view.program else none

/-- A memo allocation `bind (mem κ body) continuation` as `phraseHead?` reads
it, restated with the allocation at the head of the bind's source. The
restatement equals the program by definition. -/
def memoAllocation? (program : Expr) : MetaM (Option Expr) := do
  let some view ← phraseHead? memoAllocationFuel (← instantiateMVars program) | return none
  let (``Ch.Syntax.Core.Phrase.bind, arguments) := view.getAppFnArgs | return none
  let some source := arguments[5]? | return none
  let some allocation ← phraseHead? memoAllocationFuel source | return none
  unless allocation.isAppOf ``Ch.Syntax.Core.Phrase.mem do
    return none
  return some (mkAppN view.getAppFn (arguments.set! 5 allocation))

inductive MemoObservation where
  | present
  | absent
  | unknown
  deriving BEq, Repr

namespace MemoObservation

def join : MemoObservation → MemoObservation → MemoObservation
  | .present, _ | _, .present => .present
  | .unknown, _ | _, .unknown => .unknown
  | .absent, .absent => .absent

end MemoObservation

structure MemoScanState where
  seen : NameSet := {}
  bound : Std.HashSet FVarId := {}
  views : Std.HashMap Expr MemoObservation := {}
  schemas : Std.HashMap Expr MemoObservation := {}
  pending : Std.HashMap Expr Nat := {}
  stack : Array Expr := #[]
  provisional : Std.HashMap Expr MemoObservation := {}
  sources : Std.HashMap ExprStructEq MemoObservation := {}

def memoScanStep : StateT MemoScanState MetaM Unit :=
  checkSystem "memo observation"

def lowestPending : Option Nat → Option Nat → Option Nat
  | some first, some second => some (min first second)
  | some position, none | none, some position => some position
  | none, none => none

mutual

partial def memoTypeView (type : Expr) :
    StateT MemoScanState MetaM (MemoObservation × Option Nat) := do
  let type := type.consumeMData.headBeta
  if let some known := (← get).views.get? type then return (known, none)
  let (found, low) ← memoTypeStep type
  if low.isNone then
    modify fun state => { state with views := state.views.insert type found }
  return (found, low)

partial def memoTypeStep (type : Expr) :
    StateT MemoScanState MetaM (MemoObservation × Option Nat) := do
  if type.isBVar || type.isMVar then return (.unknown, none)
  let sort ← inferType type
  if sort.isProp then return (.absent, none)
  unless (← whnfR sort).isSort do
    let (holds, reach) ← memoTypeView sort
    if holds == .absent then return (.absent, reach)
  if let .const name levels := type.getAppFn then
    if name == ``Ch.Syntax.Core.Phrase ||
        name == ``Ch.Syntax.Core.Code ||
        name == ``Ch.Syntax.Core.Val then
      return (.present, none)
    let arguments := type.getAppArgs
    match (← getEnv).find? name with
    | some (.defnInfo info) =>
        if !(← isReducible name) then return (.unknown, none)
        memoScanStep
        return ← memoTypeView ((info.value.instantiateLevelParams info.levelParams levels).beta arguments)
    | some (.inductInfo info) =>
        let mut found := MemoObservation.absent
        let mut low : Option Nat := none
        for argument in arguments do
          let (view, reach) ← memoTypeView argument
          found := found.join view
          low := lowestPending low reach
          if found == .present then return (.present, none)
        let key := mkAppN (mkConst name levels) (arguments.extract 0 info.numParams)
        let state ← get
        if let some known := state.schemas.get? key then return (found.join known, low)
        if let some position := state.pending.get? key then
          return (found, lowestPending low (some position))
        memoScanStep
        let position := state.stack.size
        modify fun state =>
          { state with
            pending := state.pending.insert key position
            stack := state.stack.push key }
        let mut own := MemoObservation.absent
        let mut ownLow : Option Nat := none
        for constructor in info.ctors do
          let constructor ← getConstInfo constructor
          let mut signature :=
            constructor.type.instantiateLevelParams constructor.levelParams levels
          for argument in arguments[:info.numParams] do
            let .forallE _ _ body _ := signature | break
            signature := body.instantiate1 argument
          let (view, reach) ← memoTypeView signature
          own := own.join view
          ownLow := lowestPending ownLow reach
          if own == .present then break
        unless own == .present || ownLow.all (· ≥ position) do
          modify fun state => { state with provisional := state.provisional.insert key own }
          return (found.join own, lowestPending low ownLow)
        let state ← get
        let members := state.stack.extract position state.stack.size
        let total :=
          members.foldl (fun total member => total.join (state.provisional.getD member .absent)) own
        set
          { state with
            stack := state.stack.shrink position
            pending := members.foldl (·.erase ·) state.pending
            provisional := members.foldl (·.erase ·) state.provisional
            schemas := members.foldl (·.insert · total) state.schemas }
        return (found.join total, low)
    | some (.opaqueInfo _) | some (.axiomInfo _) => return (.unknown, none)
    | _ =>
        let mut found := MemoObservation.absent
        let mut low : Option Nat := none
        for argument in arguments do
          let (view, reach) ← memoTypeView argument
          found := found.join view
          low := lowestPending low reach
          if found == .present then return (.present, none)
        return (found, low)
  match type with
  | .app function argument =>
      let (function, reach) ← memoTypeView function
      if function == .present then return (.present, none)
      let (argument, reach') ← memoTypeView argument
      return (function.join argument, lowestPending reach reach')
  | .forallE name domain body binder | .lam name domain body binder =>
      let (domainView, reach) ← memoTypeView domain
      if domainView == .present then return (.present, none)
      withLocalDecl name binder domain fun bound => do
        let (bodyView, reach') ← memoTypeView (body.instantiate1 bound)
        return (domainView.join bodyView, lowestPending reach reach')
  | .letE _ _ value body _ => memoTypeView (body.instantiate1 value)
  | .mdata _ inner | .proj _ _ inner => memoTypeView inner
  | .fvar _ =>
      let type ← inferType type
      if type.getForallBody.isSort then return (.unknown, none)
      memoTypeView type
  | .sort _ | .bvar _ | .mvar _ => return (.unknown, none)
  | _ => return (.absent, none)

end

def memoTypeObservation (type : Expr) : StateT MemoScanState MetaM MemoObservation := do
  let (found, _) ← memoTypeView type
  modify fun state => { state with pending := {}, stack := #[], provisional := {} }
  return found

def memoReadArguments (environment : Environment) : Option ConstantInfo → Array Expr → Array Expr
  | some (.defnInfo definition), arguments =>
      if isMatcherCore environment definition.name then arguments
      else Id.run do
        let mut value := definition.value
        let mut read := #[]
        for argument in arguments do
          if let .lam _ _ body _ := value then
            if body.hasLooseBVar 0 then read := read.push argument
            value := body
          else read := read.push argument
        return read
  | _, arguments => arguments

def memoProjectedField? (term : Expr) : MetaM (Option Expr) := do
  match term with
  | .proj _ index record => projectCore? (← whnf record) index
  | _ =>
      let .const name _ := term.getAppFn | return none
      let some projection ← getProjectionFnInfo? name | return none
      let arguments := term.getAppArgs
      let some record := arguments[projection.numParams]? | return none
      let some field ← projectCore? (← whnf record) projection.i | return none
      return some
        (mkAppN field (arguments.extract (projection.numParams + 1) arguments.size)).headBeta

mutual

partial def memoSourceView (term : Expr) : StateT MemoScanState MetaM MemoObservation := do
  let term := term.consumeMData.headBeta
  if term.hasMVar then return ← memoSourceStep term
  if let some known := (← get).sources.get? ⟨term⟩ then return known
  let found ← memoSourceStep term
  modify fun state => { state with sources := state.sources.insert ⟨term⟩ found }
  return found

partial def memoSourceStep (term : Expr) : StateT MemoScanState MetaM MemoObservation := do
  let type ← whnfR (← inferType term)
  if type.isSort then return .absent
  if (← memoTypeObservation type) == .absent then return .absent
  if let some field ← memoProjectedField? term then return ← memoSourceView field
  if let some (layer, inner) ← Ch.Surface.Program.Layer.PhraseLayer.peel? term then
    let inner ← memoSourceView inner
    if inner == .present then return .present
    let operand ← match layer with
      | .subst substitution => memoSourceView substitution
      | .rename _ => pure .absent
      | .weaken _ _ => pure .absent
    return inner.join operand
  if let .const name levels := term.getAppFn then
    if name == ``Ch.Syntax.Core.Phrase.mem || name == ``Ch.Syntax.Core.Phrase.memRec then return .present
    let info := (← getEnv).find? name
    let mut arguments := MemoObservation.absent
    for argument in memoReadArguments (← getEnv) info term.getAppArgs do
      arguments := arguments.join (← memoSourceView argument)
      if arguments == .present then return .present
    let state ← get
    if state.seen.contains name then return arguments
    memoScanStep
    modify fun state => { state with seen := state.seen.insert name }
    let some info := info | return arguments.join .unknown
    let body ← match info with
      | .ctorInfo _ | .recInfo _ | .inductInfo _ | .thmInfo _ => pure .absent
      | .defnInfo definition => do
          if isMatcherCore (← getEnv) name then pure .absent else
            let relevant ← memoTypeObservation definition.type
            if relevant == .absent then pure .absent else
              if ← isIrreducible name then pure .unknown else
                memoSourceView (definition.value.instantiateLevelParams
                  definition.levelParams levels)
      | _ => do
          let relevant ← memoTypeObservation info.type
          pure (if relevant == .absent then .absent else .unknown)
    return arguments.join body
  match term with
  | .app function argument =>
      let function ← memoSourceView function
      if function == .present then return .present
      return function.join (← memoSourceView argument)
  | .lam name type body binder =>
      withLocalDecl name binder type fun bound => do
        modify fun state => { state with bound := state.bound.insert bound.fvarId! }
        memoSourceView (body.instantiate1 bound)
  | .letE _ _ value body _ =>
      let valueView ← memoSourceView value
      if valueView == .present then return .present
      return valueView.join (← memoSourceView (body.instantiate1 value))
  | .mdata _ inner | .proj _ _ inner => memoSourceView inner
  | .fvar free =>
      if (← get).bound.contains free then return .absent
      let relevant ← memoTypeObservation (← inferType term)
      return if relevant == .absent then .absent else .unknown
  | .bvar _ | .mvar _ => return .unknown
  | _ => return .absent

end

def observeMemo (program : Expr) : MetaM MemoObservation := do
  return (← (memoSourceView (← instantiateMVars program)).run {}).1

/-- The phrase at an unreduced safety-fold premise. Reading it here preserves
named calls before the fold computes their substitutions. -/
def foldProgram? (target : Expr) : Option Expr := do
  let (``Refinement.Premise, #[_, plan]) := target.consumeMData.getAppFnArgs | none
  let (``Ch.Meaning.Safe.build?, #[_, _, program, _]) :=
      plan.consumeMData.headBeta.getAppFnArgs
    | none
  return program

/-- Whether a term is a named program: a constant outside `Ch.Phrase` that is
not reducible. A closed named program is a constant, and a constructor alias
takes arguments. -/
def namedProgram (program : Expr) : MetaM Bool := do
  match program with
  | .const head _ => return !(``Ch.Syntax.Core.Phrase).isPrefixOf head && !(← isReducible head)
  | _ => return false

/-- A program as one call `f.subst σ` of a named program `f`, with the equation
`program = f.subst σ`: the call itself, a named program renamed or weakened, or
any stack of renamings, weakenings and substitutions over either, read
innermost first (`Ch.PhraseLayer`). A weakening is the renaming it unfolds to.
A renaming moves into the call's substitution by `Phrase.rename_subst`, and a
substitution composes with it by `Phrase.subst_comp`; `Phrase.subst_ofRenaming`
makes a renamed named program a call. -/
partial def layeredCall? (program : Expr) : MetaM (Option (Expr × Expr)) := do
  let program := (← instantiateMVars program).consumeMData
  let layered (inner : Expr) (wrap : Expr → MetaM Expr) (collapse : Expr →
    Expr →
    MetaM (Expr × Expr)) := do
    let some (call, equation) ← layeredCall? inner | return none
    let some (.subst substitution, function) ← Ch.Surface.Program.Layer.PhraseLayer.peel? call | return none
    let motive ← withLocalDeclD `phrase (← inferType inner) fun phrase => do
      mkLambdaFVars #[phrase] (← wrap phrase)
    let (collapsed, step) ← collapse function substitution
    return some (collapsed, ← mkEqTrans (← mkCongrArg motive equation) step)
  match ← Ch.Surface.Program.Layer.PhraseLayer.peel? program with
  | some (.subst second, inner) =>
      if ← namedProgram inner then return some (program, ← mkEqRefl program)
      layered inner (fun phrase => mkAppM ``Ch.Syntax.Core.Phrase.subst #[phrase, second])
        fun function first => do
          let composed ← mkAppM ``Ch.Syntax.Binding.Substitution.comp #[first, second]
          return (← mkAppM ``Ch.Syntax.Core.Phrase.subst #[function, composed],
            ← mkAppM ``Ch.Syntax.Core.Phrase.subst_comp #[function, first, second])
  | some (layer, inner) =>
      let some contextMap := layer.renaming? | return none
      let read ← if ← namedProgram inner then
          let substitution ← mkAppM ``Ch.Syntax.Binding.Substitution.ofRenaming #[contextMap]
          pure (some (← mkAppM ``Ch.Syntax.Core.Phrase.subst #[inner, substitution],
            ← mkEqSymm (← mkAppM ``Ch.Syntax.Core.Phrase.subst_ofRenaming #[inner, contextMap])))
        else
          layered inner (fun phrase => mkAppM ``Ch.Syntax.Core.Phrase.rename #[phrase, contextMap])
            fun function substitution => do
              let moved ← mkAppM ``Ch.Syntax.Binding.Substitution.rename #[substitution, contextMap]
              return (← mkAppM ``Ch.Syntax.Core.Phrase.subst #[function, moved],
                ← mkAppM ``Ch.Syntax.Core.Phrase.rename_subst #[function, substitution, contextMap])
      let some (call, equation) := read | return none
      let .weaken .. := layer | return some (call, equation)
      return some (call, ← mkExpectedTypeHint equation (← mkEq program call))
  | none => return none

/-- A call of a named program beneath at least one renaming, weakening or
substitution past its own, as the one call `f.subst σ'` it equals, with the
equation (`layeredCall?`). Reduction would instead push the layers through
`f`'s whole body, since `rename` and `subst` must see a constructor;
`Code.keepBlock` renames its block step this way, and a fold step renames its
body's calls. -/
def renamedCall? (program : Expr) : MetaM (Option (Expr × Expr)) := do
  let program := (← instantiateMVars program).consumeMData
  let some (call, equation) ← layeredCall? program | return none
  return if call == program then none else some (call, equation)

/-- A law-fold premise at a renamed call. It is restated before reduction
pushes the renaming through the named program's body. -/
def renamedSite? (target : Expr) : MetaM (Option Expr) := do
  let some program := foldProgram? target | return none
  return (← renamedCall? program).map fun _ => program

/-- The variable a value names, when it names one. -/
def variableOf? (value : Expr) : Option Expr :=
  match value.consumeMData.getAppFnArgs with
  | (``Ch.Syntax.Core.Val.var, #[_, _, boundVar]) | (``Ch.Syntax.Core.Phrase.var, #[_, _, boundVar]) =>
      some boundVar
  | _ => none

/-- Beta-reduce the head of every body beneath a term's leading binders. -/
def betaUnderBinders : Expr → Expr
  | .lam name domain body info => .lam name domain (betaUnderBinders body) info
  | expression => expression.headBeta

/-- The most eta-expansions `substitutionCore` takes off one substitution. -/
def etaDepth : Nat := 16

/-- A substitution or renaming with its eta-expansions taken off.
Elaboration and `Phrase.subst`'s own recursion wrap a combinator in
`fun {ty} => (fun {ty} => σ ty) ty` and the like, so the reading matches the
combinator beneath. Each layer equals the next by beta and eta, which the
kernel checks without unfolding anything. -/
def substitutionCore (substitution : Expr) : Expr := Id.run do
  let mut current := substitution.consumeMData
  for _ in [0:etaDepth] do
    let next := (betaUnderBinders current).eta.consumeMData
    if next == current then return current
    current := next
  return current

/-- A phrase weakened beneath one binder, `p.weaken bound` or the renaming
`p.rename (Renaming.weaken bound)` it unfolds to: the phrase and the bound. A
renaming that crosses several binders at once, `p.rename (skip bound rest)`, is
the outermost binder's weakening of `p.rename rest`. -/
def weakeningOf? (phrase : Expr) : MetaM (Option (Expr × Expr)) := do
  match ← Ch.Surface.Program.Layer.PhraseLayer.peel? phrase with
  | some (.weaken _ bound, inner) => return some (inner, bound)
  | some (.rename contextMap, inner) =>
      let contextMap := substitutionCore contextMap
      if let some bound ← argumentNamed? ``Ch.Syntax.Binding.Renaming.weaken `bound contextMap then
        return some (inner, bound)
      let some bound ← argumentNamed? ``Ch.Syntax.Binding.Renaming.skip `bound contextMap | return none
      let some rest ← argumentNamed? ``Ch.Syntax.Binding.Renaming.skip `rename contextMap | return none
      return some (← mkAppM ``Ch.Syntax.Core.Phrase.rename #[inner, rest], bound)
  | _ => return none

/-- The steps `substitutedImage?` may take down a phrase and its
substitutions: one per `lift`, `comp`, `single`, substitution and weakening it
passes. -/
def substitutionImageSteps : Nat := 64

/-- A variable read through substitutions and weakenings, such as
`((Val.var v).subst σ).subst τ` or `(Val.var v).call arguments`, as the value
it reads. An environment that writes values (`Surface.Under.assignment?`: a call's
arguments, in either spelling) reads a variable as the value written for it,
or, past the values, as the variable itself over the caller's context or as
the base substitution's image. Any other environment is read through its tower
of `Substitution.lift`, `comp` and `single`, as the pushes under binders build
it. Each step is definitional and the value is built from syntax, so Meta
reduces nothing. A substitution of another shape is left applied, and the value
below it is left as it is. The value equals the phrase by definition, which the
kernel checks: an equation would cast the goal, a premise the fold computes
with, and the cast stops that computation. -/
def substitutedImage? (phrase : Expr) : MetaM (Option Expr) := do
  imageOf substitutionImageSteps (← instantiateMVars phrase)
where
  /-- `substitution boundVar`, applied at the variable's type. -/
  applied (substitution boundVar : Expr) : MetaM Expr := do
    return mkApp2 substitution (← inferType boundVar).appArg! boundVar
  /-- `image.weaken bound`, as the next variable when `image` is a variable. -/
  weakened (bound image : Expr) : MetaM Expr := do
    let some moved := variableOf? image | mkAppM ``Ch.Syntax.Core.Phrase.weaken #[bound, image]
    mkAppM ``Ch.Syntax.Core.Phrase.var #[← mkAppOptM ``Ch.Syntax.Core.Var.tail #[none, none, bound, moved]]
  /-- The value a phrase reads, when reading it makes progress. -/
  imageOf : Nat → Expr → MetaM (Option Expr)
    | 0, _ => return none
    | fuel + 1, phrase => do
      if let some (.subst substitution, inner) ← Ch.Surface.Program.Layer.PhraseLayer.peel? phrase then
        let read ← imageOf fuel inner
        if let some image ← substituted fuel (read.getD inner) substitution then
          return some image
        return ← read.mapM fun image => mkAppM ``Ch.Syntax.Core.Phrase.subst #[image, substitution]
      let some (inner, bound) ← weakeningOf? phrase | return none
      let some image ← imageOf fuel inner | return none
      return some (← weakened bound image)
  /-- The value `substitution boundVar` reads. -/
  read : Nat → Expr → Expr → MetaM (Option Expr)
    | 0, _, _ => return none
    | fuel + 1, substitution, boundVar => do
      let boundVar := boundVar.consumeMData
      let atHead := boundVar.isAppOfArity ``Ch.Syntax.Core.Var.head 2
      let tail? := if boundVar.isAppOfArity ``Ch.Syntax.Core.Var.tail 4 then some boundVar.appArg! else none
      let core := substitutionCore substitution
      if let (``Ch.Syntax.Binding.Substitution, #[source, target]) :=
          (← instantiateMVars (← inferType core)).consumeMData.getAppFnArgs then
        if let some (arguments, _) := Ch.Surface.Under.assignment? source target core then
          let some (values, base) := Ch.Surface.Under.written arguments | return none
          let mut rest := boundVar
          for value in values do
            if rest.isAppOfArity ``Ch.Syntax.Core.Var.head 2 then return some value
            unless rest.isAppOfArity ``Ch.Syntax.Core.Var.tail 4 do return none
            rest := rest.appArg!.consumeMData
          match base with
          | .empty => return none
          | .caller => return some (← mkAppM ``Ch.Syntax.Core.Phrase.var #[rest])
          | .images images => return some ((← read fuel images rest).getD (← applied images rest))
      match core.getAppFnArgs with
      | (``Ch.Syntax.Binding.Substitution.lift, #[_, target, bound, inner]) =>
        if atHead then
          return some (← mkAppM ``Ch.Syntax.Core.Phrase.var #[← mkAppOptM ``Ch.Syntax.Core.Var.head #[target, bound]])
        let some rest := tail? | return none
        let image := (← read fuel inner rest).getD (← applied inner rest)
        return some (← weakened bound image)
      | (``Ch.Syntax.Binding.Substitution.comp, #[_, _, _, first, second]) =>
        let image := (← read fuel first boundVar).getD (← applied first boundVar)
        if let some moved ← substituted fuel image second then
          return some moved
        return some (← mkAppM ``Ch.Syntax.Core.Phrase.subst #[image, second])
      | (``Ch.Syntax.Binding.Substitution.single, #[_, _, replacement]) =>
        if atHead then
          return some replacement
        let some rest := tail? | return none
        return some (← mkAppM ``Ch.Syntax.Core.Phrase.var #[rest])
      | _ => return none
  /-- The value `phrase.subst substitution` reads, when `phrase` is a variable
  or a weakening that the substitution's `single` undoes. -/
  substituted : Nat → Expr → Expr → MetaM (Option Expr)
    | 0, _, _ => return none
    | fuel + 1, phrase, substitution => do
      if let some boundVar := variableOf? phrase then
        return some ((← read fuel substitution boundVar).getD (← applied substitution boundVar))
      let some (inner, _) ← weakeningOf? phrase | return none
      let (``Ch.Syntax.Binding.Substitution.single, #[_, _, _]) := (substitutionCore substitution).getAppFnArgs
        | return none
      return some inner

/-- Whether a phrase is a variable beneath substitutions and weakenings, the
shape `substitutedImage?` reads. -/
def readsVariable : Nat → Expr → MetaM Bool
  | 0, _ => return false
  | fuel + 1, value =>
      do
        if (variableOf? value).isSome then return true
        if let some (.subst _, inner) ← Ch.Surface.Program.Layer.PhraseLayer.peel? value then
          return ← readsVariable fuel inner
        let some (inner, _) ← weakeningOf? value | return false
        readsVariable fuel inner

/-- A site of the interpretation fold at a substituted variable, the unreduced
premise `(buildPlan ((Val.var v).subst σ) environment result).Premise`, read as
its phrase. The variable may sit beneath further substitutions and weakenings.
`derive` restates it at the value `substitutedImage?` reads rather than
reducing the substitutions' towers. -/
def substitutedVarSite? (target : Expr) : MetaM (Option Expr) := do
  let some phrase := foldProgram? target | return none
  let some (.subst _, value) ← Ch.Surface.Program.Layer.PhraseLayer.peel? phrase | return none
  unless ← readsVariable substitutionImageSteps value do
    return none
  return some phrase

/-- The head an ADEV summary is keyed by: the program its `Built` names. -/
@[trust_claim] def adevHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let conclusion ← instantiateMVars conclusion
  let some program ← argumentNamed? `RePPL.Inference.ADEV.Plan.Built `program conclusion | return none
  callHead? program

/-- How a registered rewrite states its equation. -/
inductive RewriteForm where
  /-- `⟦lhs⟧ = ⟦rhs⟧`, one kernel equation. -/
  | kernel
  /-- `∀ input, ⟦lhs⟧ input = ⟦rhs⟧ input`, the same equation at every input. -/
  | pointwise
  /-- `∀ input, D input → ⟦lhs⟧ input = ⟦rhs⟧ input`, the equation on `D`. -/
  | onDomain
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Read how a rewrite states its equation, or nothing when it takes none of
the three forms. The first two hold on the domain `fun _ => True`. Binders
before the input, such as parameters, may be anything; after it, the only
binder allowed is the one hypothesis that mentions the input. -/
@[trust_claim] def rewriteForm? (type : Expr) : MetaM (Option RewriteForm) :=
  forallTelescope type fun binders conclusion => do
    let some (_, left, _) := (← instantiateMVars conclusion).eq? | return none
    let (``Probability.Measure.Kernel.toFun, applied) := left.getAppFnArgs
      | return if (← kernelProjection? left).isSome then some .kernel else none
    let some input := applied[5]? | return none
    let some position := binders.findIdx? (· == input) | return none
    let after := binders.extract (position + 1) binders.size
    if after.isEmpty then
      return some .pointwise
    let #[hypothesis] := after | return none
    return if (← inferType hypothesis).containsFVar input.fvarId! then some .onDomain else none

/-- A `kernel` rewrite in the `pointwise` form: the equation at every input. -/
@[trust_claim] theorem RewriteForm.kernel_pointwise {inputs outputs : Type}
    {inputSpace : Space inputs} {outputSpace : Space outputs}
    {left right : Kernel inputSpace outputSpace} (same : left = right) :
    ∀ input, left input = right input :=
  fun _ => same ▸ rfl

/-- A `pointwise` rewrite in the `onDomain` form, on the domain of every input. -/
@[trust_claim] theorem RewriteForm.pointwise_onDomain {inputs outputs : Type}
    {inputSpace : Space inputs} {outputSpace : Space outputs}
    {left right : Kernel inputSpace outputSpace} (same : ∀ input, left input = right input) :
    ∀ input, (fun _ => True) input → left input = right input :=
  fun input _ => same input

/-- Whether a program is a call, beneath the surface's metadata (`Surface.Call`). -/
def isCall (program : Expr) : Bool := (Ch.Surface.Call.read? program.consumeMData).isSome

/-- The program on the left of an equation's statement. -/
def equationProgram? (type : Expr) : MetaM (Option Expr) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some (_, left, _) := (← instantiateMVars conclusion).eq? | return none
  interpretationSource? left

/-- The head a law or rewrite is keyed by: the program on the left of its
equation, read through a call's substitution. A law about a call states the
call as written, `ch% f args`, and is keyed by `f`. -/
@[trust_claim] def equationHead? (type : Expr) : MetaM (Option Name) := do
  let some program ← equationProgram? type | return none
  callHead? program
/-- The head an answer is keyed by: the source its `Answer` names. -/
@[trust_claim] def answerHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some source ← argumentNamed? ``Core.Answer `source (← whnf (← instantiateMVars conclusion))
    | return none
  termHead? source

/-- The head a bound is keyed by: the weight it dominates. -/
@[trust_claim] def boundHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some weight ← argumentNamed? ``Exact.Tools.ChurchBound `weight
      (← whnf (← instantiateMVars conclusion)) | return none
  termHead? weight.consumeMData

/-- The head a ceiling is keyed by: the positive value it dominates. -/
def ceilingHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some value ← argumentNamed? ``Likelihood.CeilingFact `value
      (← whnfR (← instantiateMVars conclusion)) | return none
  termHead? value.consumeMData

/-- The head an admission is keyed by: the program `p.admitted = true` names.
A call of that program is admitted when its substitution admits
(`Phrase.admitted_subst`), so the program's own syntax is decided once, where
the fact is proved. -/
def admissionHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some (_, left, right) := (← whnfR (← instantiateMVars conclusion)).eq? | return none
  unless left.isAppOfArity ``Ch.Syntax.Core.Phrase.admitted 3 && right.isConstOf ``Bool.true do
    return none
  termHead? left.appArg!.consumeMData

/-- The head an integrand bound is keyed by: the integrand it bounds. -/
@[trust_claim] def integrandBoundHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some integrand ← argumentNamed? ``Exact.Forms.MonteCarlo.IntegrandBound `integrand
      (← whnf (← instantiateMVars conclusion)) | return none
  termHead? integrand.consumeMData

/-- The head an interpretation is keyed by: the program it interprets, read
through a call's substitution. -/
def interpretationHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some head ← semanticHead? conclusion | return none
  if head.kernel then
    return none
  callHead? head.program

/-- The program a kernel is read from: `⟦i⟧`, or `⟦i⟧` precomposed with a
request's encoding. -/
def kernelSource? (kernel : Expr) : MetaM (Option Expr) := do
  let kernel ← instantiateMVars kernel
  let reduced ← whnfR kernel
  if reduced.isAppOf ``Probability.Measure.Kernel.precomp then
    let some program ← argumentNamed? ``Probability.Measure.Kernel.precomp `kernel reduced
      | return none
    return ← interpretationSource? program
  interpretationSource? kernel

/-- The program an integral is about, when its measure is a precomposed program
kernel read at a parameter, `(⟦i⟧.precomp encode measurable).toFun parameter`. -/
def integralSource? (integral : Expr) : MetaM (Option Expr) := do
  let some measure ← argumentNamed? ``HasRealIntegral `measure integral | return none
  let some kernel ← argumentNamed? ``Kernel.toFun `self measure | return none
  let kernel ← whnfR (← instantiateMVars kernel)
  let some program ← argumentNamed? ``Kernel.precomp `kernel kernel | return none
  interpretationSource? program

/-- The head an integral certificate is keyed by: the program whose precomposed
kernel it integrates against. -/
def integralHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some program ← integralSource? (← instantiateMVars conclusion) | return none
  termHead? program

/-- The head a density certificate is keyed by: the program whose kernel it
differentiates, read through a call's substitution. The certificate states
`Kernel.RadonNikodymDerivative (⟦i⟧.precomp encode measurable) reference`. -/
def certificateHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some kernel ← argumentNamed? ``Probability.Measure.Kernel.RadonNikodymDerivative `kernel
      (← instantiateMVars conclusion) | return none
  let some program ← kernelSource? kernel | return none
  callHead? program

/-- The head a density realizer is keyed by: the density it realizes, as the
certificate that produced it names that density. -/
def realizerHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some density ← argumentNamed? ``Core.Request.Realizer `w (← instantiateMVars conclusion) | return none
  termHead? density.consumeMData

/-- The head an inversion is keyed by: the constructor, or the named function,
at the head of the value it inverts. -/
def inversionHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some value ← argumentNamed? ``Ch.Meaning.Inversion.Inverts `value
      (← instantiateMVars conclusion) | return none
  return (← instantiateMVars value).consumeMData.getAppFn.constName?

/-- The first-order law reading a source kernel projects, before reduction.
Every source reader uses the canonical semantic-head matcher. -/
@[trust_claim] def interpretationOf? (expression : Expr) : MetaM (Option Expr) := do
  let some head ← semanticHead? expression | return none
  return if head.kernel && head.side == .law then head.interpretation? else none

/-- Read a code body's checked total-normalizer projection, including its
expanded bind after substitution or renaming. Non-code subjects and other
tails have no normalized source. The source keeps the spelling the program
gives it: only the view's cast is reduced, so a summary keyed by a named head
such as `Code.lift` still matches (`termHead?` reads heads as written). -/
def normalizedBodySource? (body : Expr) : MetaM (Option Expr) := do
  let (``Ch.Syntax.Core.Phrase, #[_, judgment]) := (← whnfR (← inferType body)).getAppFnArgs
    | return none
  let (``Ch.Syntax.Core.Judgment.code, #[_, _]) := (← whnfR judgment).getAppFnArgs | return none
  let viewed ← whnf (← mkAppM ``Ch.Syntax.Core.Code.normalizeOk? #[body])
  let (``Option.some, #[_, view]) := viewed.getAppFnArgs | return none
  let (``Ch.Syntax.Core.Code.NormalizeOkView.mk, fields) := (← whnfR view).getAppFnArgs | return none
  let some source := fields[4]? | return none
  return some (← whnfCore source)

/-- The source a normalized program normalizes, `promote (normalizeOk s)`,
with named programs and metadata reduced on the way to the promotion. The
projection is recognized by its canonical typed view, including the bind
exposed by substitution or renaming. Its checked tail must still be `okTail`. -/
@[trust_claim] def normalizedSource? (program : Expr) : MetaM (Option Expr) := do
  let program ← whnf (← instantiateMVars program)
  let (``Ch.Syntax.Core.Phrase.promote, #[_, _, normalized]) := program.getAppFnArgs | return none
  normalizedBodySource? normalized

/-- How a normalized site stands toward a registered bound. Only the first
shape can take one. The next two are the misses the failure report names: a
likelihood that is already `.nnreal` rather than a clamped real, and a weight
that a computation produces, which is where `exp`, `log`, and `sqrt` put a
density likelihood such as the Gaussian's. -/
inductive BoundedSite where
  /-- `promote (normalizeOk (condition proposal (toNNReal weight)))`, in either
  spelling. -/
  | bounded (proposal weight : Expr)
  /-- The scored likelihood is not `toNNReal` of a real weight. It is a
  nonnegative value, which `nnrealToReal` reads as a real weight. -/
  | unclamped (proposal likelihood : Expr)
  | computed (computation : Expr)
  | other

/-- Read a program as a normalized conditioned proposal. Named programs,
`Code.condition`, and its bind-score-return expansion all reduce to the same
constructors, and reduction also looks through metadata. -/
@[trust_claim] def boundedSite (program : Expr) : MetaM BoundedSite := do
  let some source ← normalizedSource? program | return .other
  let (``Ch.Syntax.Core.Phrase.bind, outer) := (← whnf source).getAppFnArgs | return .other
  let some proposal := outer[5]? | return .other
  let some continuation := outer[6]? | return .other
  let (``Ch.Syntax.Core.Phrase.bind, inner) := (← whnf continuation).getAppFnArgs | return .other
  let some first := inner[5]? | return .other
  let first ← whnf first
  match first.getAppFnArgs with
  | (``Ch.Syntax.Core.Phrase.score, #[_, likelihood]) =>
      let some arguments ← Ch.Registry.Arguments.argumentsNamed? ``Ch.Syntax.Core.Phrase.unary (← whnf likelihood)
        | return .unclamped proposal likelihood
      let read (binder : Name) := (arguments.find? (·.1 == binder)).map (·.2)
      let (some op, some weight) := (read `op, read `operand)
        | return .unclamped proposal likelihood
      unless (← whnf op).isConstOf ``Ch.Syntax.Core.UnaryOp.clamp do return .unclamped proposal likelihood
      return .bounded proposal weight.consumeMData
  | (``Ch.Syntax.Core.Phrase.ret, #[_, _, value]) =>
      let value ← whnf value
      if value.isAppOf ``Ch.Syntax.Core.Phrase.unary || value.isAppOf ``Ch.Syntax.Core.Phrase.binary then
        return .computed first
      return .other
  | _ => return .other

/-- The head a normalizability lemma is keyed by: the program whose kernel it
says is normalizable. -/
def normalizableHead? (type : Expr) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some measure ← argumentNamed? ``Measure.IsNormalizable `measure
      (← instantiateMVars conclusion) | return none
  let some program ← interpretationSource? measure | return none
  termHead? program

/-- The denotation applied to the bound point, paired with the evidence for reading it. -/
def pointReading? (statement : Expr) : Option (Expr × Expr) := do
  let applied ← statement.find? fun node =>
    node.isApp && node.appArg! == .bvar 0 && node.appFn!.isApp &&
      (gotten? node.appFn!.appArg!).isSome
  gotten? applied.appFn!.appArg!
where
  gotten? (kernel : Expr) : Option (Expr × Expr) := do
    let kernel := kernel.consumeMData
    guard (kernel.isAppOfArity ``Ch.Meaning.Space.Values.Denotation.get 3)
    let denotation := kernel.getArg! 1
    guard (denotation.isAppOfArity ``Ch.Meaning.Safe.denoteOn 4)
    return (denotation, kernel.getArg! 2)

/-- The denotation a statement about the points of a region reads at its point,
by position: `(denoteOn phrase region).get safe` applied to the bound point. A
case region holds its scrutinee's denotation, so a search for the first
`denoteOn` would find that one first. -/
def pointDenotation? (statement : Expr) : Option Expr :=
  return (← pointReading? statement).1

/-- A retry acceptance as `derive` reads one, `∀ point, 0 < ((denoteOn a univ).get
safe point).val.val (retryAccepted ty)`: the attempt `a` whose every
environment accepts with positive probability. -/
def acceptanceAttempt? (statement : Expr) : Option Expr := do
  let .forallE _ _ body _ := statement.consumeMData | none
  guard (body.find? (·.isAppOf ``Ch.Meaning.Retry.Rule.retryAccepted)).isSome
  let denotation ← pointDenotation? body
  return denotation.getArg! 2

/-- A law-side retry acceptance, `∀ r, RetryAccepts r` at a reading `r` of the
attempt: the attempt is the program the reading reads. -/
def lawAcceptanceAttempt? (statement : Expr) : Option Expr := do
  let .forallE _ reading body _ := statement.consumeMData | none
  guard (body.consumeMData.isAppOf ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts)
  let reading := reading.consumeMData
  guard (reading.isAppOfArity ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation 6)
  return reading.getArg! 5

/-- The attempt a registered retry acceptance describes, read beneath the
acceptance's own premises. Only the attempt's head constant is read, so a
premise it names stays a bound variable. -/
partial def terminationHead? (type : Expr) : MetaM (Option Name) := do
  if let some attempt := acceptanceAttempt? type then return ← termHead? attempt
  if let some attempt := lawAcceptanceAttempt? type then return ← termHead? attempt
  let .forallE _ _ body _ := type.consumeMData | return none
  terminationHead? body

/-- The denotation and its safety proof at the bound point of a mass premise. -/
def massReading? (target : Expr) : Option (Expr × Expr) := do
  let .forallE _ _ statement _ := target.consumeMData | none
  guard (statement.isAppOf ``Probability.Measure.Measure.IsProbability)
  pointReading? statement

/-- The denotation of a promotion's body whose mass one at every environment is
being requested, read at the region the request ranges over (`pointDenotation?`). -/
def massDenotation? (target : Expr) : Option Expr :=
  return (← massReading? target).1

/-- The body of a promotion whose mass one at every environment is being
requested, `∀ point, IsProbability ((denoteOn body region).get safe point).val`,
as reflection leaves it at a `promote` it cannot close. -/
def massBody? (target : Expr) : Option Expr :=
  return (← massDenotation? target).getArg! 2

/-- Whether an equation's right side is a program's kernel, `⟦i⟧` or
`⟦i⟧ input`, as a rewrite's is. A law's right side is a library kernel. -/
@[trust_claim] def rewritesProgram (type : Expr) : MetaM Bool := do
  let (_, _, conclusion) ← forallMetaTelescope type
  let some (_, _, right) := (← instantiateMVars conclusion).eq? | return false
  return (← kernelProjection? (← unappliedKernel (← instantiateMVars right))).isSome

/-- The head a fact of this kind is keyed by, read from its statement, or
nothing when the statement is not of this kind. A law and a rewrite are both
equations, and `rewritesProgram` splits them. -/
def _root_.RePPL.Inference.Density.Kind.SummaryKind.head? (kind : SummaryKind) (type : Expr) : MetaM (Option Name) := do
  match kind with
  | .adev => adevHead? type
  | .interpretation => interpretationHead? type
  | .certificate => certificateHead? type
  | .integral => integralHead? type
  | .realizer => realizerHead? type
  | .answer => answerHead? type
  | .bound => boundHead? type
  | .integrandBound => integrandBoundHead? type
  | .normalizable => normalizableHead? type
  | .termination => terminationHead? type
  | .ceiling => ceilingHead? type
  | .admission => admissionHead? type
  | .inversion => inversionHead? type
  | .law =>
      let some head ← equationHead? type | return none
      return if (← rewritesProgram type) then none else some head
  | .rewrite =>
      let some head ← equationHead? type | return none
      return if (← rewritesProgram type) then some head else none

/-- What a declaration registers, read from its statement: its kind and the
head it is keyed by, from the first kind in `SummaryKind.all` whose reader
answers. -/
@[trust_claim] def summaryOf? (type : Expr) : MetaM (Option (Kind.SummaryKind × Name)) := do
  for kind in Kind.SummaryKind.all do
    if let some head ← kind.head? type then return some (kind, head)
  return none

/-- Register one declaration under the kind and head its statement names, for
the reach `attributeKind` gives it. A rewrite must take one of its three forms,
and a statement no reader recognizes is refused with every shape `@[church]`
accepts. -/
def addSummary (declName : Name) (attributeKind : AttributeKind) : AttrM Unit := do
  let read ← MetaM.run' do
    let type ← inferType (← mkConstWithFreshMVarLevels declName)
    let some (kind, head) ← summaryOf? type | return none
    let call ← if kind == .law || kind == .rewrite then
        pure ((← equationProgram? type).any isCall)
      else pure false
    return some (kind, head, call, kind != .rewrite || (← rewriteForm? type).isSome)
  let some (kind, head, call, formed) := read
    | throwError "{declName}: `@[church]` reads what it registers from the statement, \
        keyed by the named Church function the statement is about. It accepts \
        {Kind.SummaryKind.accepted}."
  unless formed do
    throwError "{declName}: a rewrite states `⟦lhs⟧ = ⟦rhs⟧`, \
      `∀ input, ⟦lhs⟧ input = ⟦rhs⟧ input`, or \
      `∀ input, D input → ⟦lhs⟧ input = ⟦rhs⟧ input`. After the input, its only \
      binder is the one hypothesis `D input` that names the domain."
  summaryExtension.add { declName := declName, kind := kind, head := head, call := call }
    attributeKind
  RePPL.Ch.Registry.Provenance.record `church declName attributeKind

initialize registerBuiltinAttribute {
  name := `church
  descr := "register a fact about a named Church function for `derive`: a law, rewrite, \
    ADEV summary, interpretation, density or integral certificate, realizer, answer, \
    bound, normalizability lemma, retry acceptance, ceiling, or admission, each read from the \
    declaration's type"
  applicationTime := .afterCompilation
  add := fun declName stx attributeKind => do
    Attribute.Builtin.ensureNoArgs stx
    addSummary declName attributeKind
}

/-- The measurable carrier of a type, read off `firstOrder?`. -/
def carrierOf (ty : Expr) : MetaM Expr := do
  let decided ← whnfD (mkApp (mkConst ``Ch.Syntax.FirstOrderDecision.firstOrder?) ty)
  let some lifted ← argumentNamed? ``Option.some `val decided
    | throwError "⟦⟧: the type{indentExpr ty}\nhas no measurable carrier"
  mkAppM ``PLift.down #[lifted]

/-- The evidence `Safe.build` asks of a judgment's result (`ResultEvidence`):
none at a value, and at a computation its carrier, which `firstOrder?` decides.
An argument list has none. -/
def resultEvidence? (judgment : Expr) : MetaM (Option Expr) := do
  match (← whnfR judgment).getAppFnArgs with
  | (``Ch.Syntax.Core.Judgment.val, _) => return some (mkConst ``True.intro)
  | (``Ch.Syntax.Core.Judgment.code, #[_, ty]) =>
      try return some (← carrierOf ty) catch _ => return none
  | _ => return none

/-- Close `Safe p region` at a closed program the builder reconstructs with
nothing left to supply, by `Safe.build`, read on the region by `safeOn`. The
kernel decides `buildable p` once, and `Safe.discharge`, which the library
proves once, supplies the premise. Reflection through `Safe.build?` closes that
premise term by term, and the kernel reduces the plan along the whole program to
type it. A program with a free variable, metavariable or universe parameter, a
result `firstOrder?` does not decide, or a node that leaves something to supply
answers nothing, in a state left as it was. -/
def closeBuildableSafe (program region : Expr) : Lean.Elab.Tactic.TacticM Bool := do
  let program ← instantiateMVars program
  if program.hasFVar || program.hasMVar || program.hasLevelParam then return false
  let goal ← Lean.Elab.Tactic.getMainGoal
  Core.Tactic.LoadFault.keepWhen do
    let build ← mkConstWithFreshMVarLevels ``Ch.Meaning.Safe.build
    let (arguments, _, conclusion) ← forallMetaTelescopeReducing (← inferType build)
    let #[_, judgment, _, evidence, buildable] := arguments | return false
    let some (stated, _) ← safeGoal? conclusion | return false
    unless ← isDefEq stated program do
      return false
    let some held ← resultEvidence? (← instantiateMVars judgment) | return false
    unless ← isDefEq (← inferType held) (← instantiateMVars (← inferType evidence)) do
      return false
    evidence.mvarId!.assign held
    -- The side condition is an `autoParam` around an abbreviated equation.
    let some (_, left, right) := (← whnfR (← instantiateMVars (← inferType buildable))).eq?
      | return false
    let left ← instantiateMVars left
    let right ← instantiateMVars right
    if left.hasMVar || right.hasMVar then
      return false
    let names ← getDeclNGen
    let checked ← try
      setDeclNGen { names with namePrefix := names.namePrefix ++ `_buildable }
      RePPL.Meta.Kernel.kernelEquation (← mkEq left right)
    finally
      setDeclNGen names
    buildable.mvarId!.assign checked
    let proof ← safeOn (← instantiateMVars (mkAppN build arguments)) program region
    unless ← isDefEq (← inferType proof) (← goal.getType) do
      return false
    goal.assign proof
    Lean.Elab.Tactic.replaceMainGoal []
    return true

end RePPL.Inference.Density.Registry

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
