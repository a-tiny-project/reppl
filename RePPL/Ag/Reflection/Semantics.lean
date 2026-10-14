import RePPL.Ag.Reflection.External
import RePPL.Ag.Guarantee
import RePPL.Ag.Continuous.Differentiation
import RePPL.Ch.Retry
import RePPL.Ch.Finite.Rename
import RePPL.Ch.Finite.Threshold
import RePPL.Ch.Shape
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

/-!
# Request forms, node semantics and cut sites

The data a reflective answer folds over. A seat says where a program is asked.
A request form is one of the four primitive requests, exact or qualified
through a guarantee on its witness. A node semantics is a dependent certificate
algebra over code: what a parent demands of a child, the child's certificate at
that demand, and when a certificate is sound for an interpretation of the
child. A form semantics reads the root certificate as the form's exhibit.

A handler record gives one plan per code constructor with its local soundness
equation, and a policy chooses a handler and a cut mode at each occurrence. A
cut site is an occurrence the policy does not expand. A site adapter turns a
contribution's contract at a site into the node certificate there, and a site
binding ties the contribution to the subterm's meaning.
-/

namespace RePPL.Ag.Reflection

open Problib.Measure Problib.Measure.Real Problib.Real
open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous

/-! ### Seats and the four requests -/

/-- Where a program is asked: its first-order environment and result, and the
measurable encoding of the request's parameters into that environment. -/
@[trust_claim] structure Seat {α : Type} (source : Space α) (context : Ctx) (ty : Ty) : Type where
  environment : FirstOrderContext context
  result : FirstOrder ty
  encode : α → Env base context
  measurable : MeasurableMap source environment.space encode

/-- The seat of a gradient: the valid parameter is the program's only variable,
and its result is real. -/
@[trust_claim] def Seat.parameter {θ : Ty} (euclidean : Euclidean θ) (valid : θ.denote base → Prop) :
    Seat (euclidean.validSpace valid) [θ] (ty% ℝ) where
  environment := euclidean.parameter_context
  result := .real
  encode := encodeParameter valid
  measurable := encodeParameter_measurable euclidean valid

/-- An expectation's integrand, nonnegative or signed. The kind does not know
the program's law, so it carries only the integrand's measurability.
Integrability under the law is part of the signed request's relation. -/
@[trust_claim] inductive ExpectationCarrier {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
    (seat : Seat source context ty) : Type
  | nonnegative (integrand : ty.denote base → ENNReal)
      (measurable : ENNRealMeasurable seat.result.space integrand)
  | signed (integrand : α → ty.denote base → Carrier)
      (measurable : ∀ input, MeasurableMap seat.result.space borel (integrand input))

/-- Exactly four primitive requests, each asked of the seat's family kernel. -/
@[trust_claim] inductive RequestKind : {α : Type} → {source : Space α} → {context : Ctx} → {ty : Ty} →
    Seat source context ty → Grade → Type 1
  | sample {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
      {seat : Seat source context ty} : RequestKind seat .prob
  | density {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
      {seat : Seat source context ty} {grade : Grade}
      (reference : Kernel source seat.result.space) : RequestKind seat grade
  | expectation {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
      {seat : Seat source context ty} {grade : Grade}
      (carrier : ExpectationCarrier seat) : RequestKind seat grade
  | gradient {θ : Ty} {grade : Grade} (euclidean : Euclidean θ)
      (valid : θ.denote base → Prop) : RequestKind (Seat.parameter euclidean valid) grade

/-- The request a kind asks. Samplers and densities are delivered as Church
code, and exact expectations and gradients as mathematical values. A gradient
delivered as an estimator is a qualified form of the gradient kind. -/
@[trust_claim] noncomputable def RequestKind.request : {α : Type} → {source : Space α} → {context : Ctx} → {ty : Ty} →
    {seat : Seat source context ty} → {grade : Grade} → RequestKind seat grade →
      Request (Kernel source seat.result.space)
  | _, source, _, _, seat, _, .sample =>
      sampleRequest (churchFamily source seat.environment seat.result .prob seat.encode
        seat.measurable)
  | _, _, _, _, seat, _, .density reference =>
      densityRequest (churchDensityFamily seat.environment seat.result seat.encode) reference
  | _, _, _, _, _, _, .expectation (.nonnegative integrand _) =>
      integralRequest (semanticValue _) integrand
  | _, _, _, _, _, _, .expectation (.signed integrand _) =>
      realIntegralRequest (semanticValue _) integrand
  | _, _, _, _, _, _, .gradient euclidean valid =>
      directionalRequest euclidean valid (semanticValue _)

/-- A request form: a primitive request, or a qualification of one through a
guarantee on its witness. No other request enters. -/
@[trust_claim] inductive RequestForm {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
    (seat : Seat source context ty) (grade : Grade) : Type 1
  | exact (kind : RequestKind seat grade)
  | qualified (kind : RequestKind seat grade) {Delivered : Type}
      (delivery : Interface Delivered) (guarantee : Guarantee (Wit kind.request) Delivered)

namespace RequestForm

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
  {seat : Seat source context ty} {grade : Grade}

/-- The request a form asks. -/
@[trust_claim] noncomputable def request : RequestForm seat grade → Request (Kernel source seat.result.space)
  | .exact kind => kind.request
  | .qualified kind delivery guarantee => qualify kind.request delivery guarantee

/-- What an answer to the form delivers. -/
@[trust_claim] abbrev Carrier (form : RequestForm seat grade) : Type :=
  RequestExh form.request

/-- The output of answering a form: an exhibit and the ledger its premises
name. The witness it realizes is existential, as in a core answer. -/
@[trust_claim] structure Candidate (form : RequestForm seat grade) : Type where
  exhibit : form.Carrier
  ledger : Ledger

end RequestForm

/-! ### Node semantics and roots -/

/-- A dependent certificate algebra over code. `Demand` is what a parent asks
of a child at the child's first-order environment and result, `Node` is the
child's certificate at that demand, and `Sound` says when a certificate is
sound for an interpretation of the child. -/
@[trust_claim] structure NodeSemantics where
  Demand : {context : Ctx} → FirstOrderContext context → {ty : Ty} → FirstOrder ty → Type
  Node : {context : Ctx} → {grade : Grade} → {ty : Ty} →
    (environment : FirstOrderContext context) → (result : FirstOrder ty) →
      Code context grade ty → Demand environment result → Type
  Sound : {context : Ctx} → {grade : Grade} → {ty : Ty} →
    {environment : FirstOrderContext context} → {result : FirstOrder ty} →
    {program : Code context grade ty} → {demand : Demand environment result} →
      Node environment result program demand → Interpretation environment result program → Prop

/-- A plan for one code node at every first-order reading and demand. -/
@[trust_claim] abbrev NodePlan (nodes : NodeSemantics) {context : Ctx} {grade : Grade} {ty : Ty}
    (program : Code context grade ty) : Type 1 :=
  (environment : FirstOrderContext context) → (result : FirstOrder ty) →
    (demand : nodes.Demand environment result) →
      Refinement.{1, 1} (nodes.Node environment result program demand)

/-- A plan is sound when every premise reconstructs a certificate that is
sound for some interpretation of its code. -/
@[trust_claim] def NodePlan.Sound {nodes : NodeSemantics} {context : Ctx} {grade : Grade} {ty : Ty}
    {program : Code context grade ty} (plan : NodePlan nodes program) : Prop :=
  ∀ environment result demand premise, ∃ interpretation,
    nodes.Sound ((plan environment result demand).reconstruct premise) interpretation

/-- The root of a form over a node semantics: the demand the root is planned
at, the condition the program's kernel must meet, and how a sound root
certificate answers the form. -/
@[trust_claim] structure FormSemantics (nodes : NodeSemantics) {α : Type} {source : Space α} {context : Ctx}
    {ty : Ty} {seat : Seat source context ty} {grade : Grade} (program : Code context grade ty)
    (form : RequestForm seat grade) where
  rootDemand : nodes.Demand seat.environment seat.result
  RootCondition : Kernel source seat.result.space → Prop
  root : nodes.Node seat.environment seat.result program rootDemand → form.Carrier
  root_sound : ∀ node interpretation, nodes.Sound node interpretation →
    RootCondition (⟦interpretation⟧.precomp seat.encode seat.measurable) →
      ∃ witness, Sat form.request (⟦interpretation⟧.precomp seat.encode seat.measurable) witness ∧
        Realizes (Iface form.request) (root node) witness

/-- How a form is answered from an answer to a primitive request at the same
target: a condition on the target, the exhibit map, and its soundness. The
routes provided here take leaf evidence, and `Need` shows any route's
condition by name. -/
@[trust_claim] structure FormRoute {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
    {seat : Seat source context ty} {grade : Grade} (form : RequestForm seat grade)
    (via : RequestKind seat grade) where
  Condition : Kernel source seat.result.space → Prop
  exhibit : RequestExh via.request → form.Carrier
  sound : ∀ target, Condition target → ∀ viaExhibit witness, Sat via.request target witness →
    Realizes (Iface via.request) viaExhibit witness →
      ∃ formWitness, Sat form.request target formWitness ∧
        Realizes (Iface form.request) (exhibit viaExhibit) formWitness

/-- The exact form is answered by its own kind. -/
@[trust_claim] def FormRoute.exact {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
    {seat : Seat source context ty} {grade : Grade} (kind : RequestKind seat grade) :
    FormRoute (.exact kind) kind where
  Condition := fun _ => True
  exhibit := id
  sound := fun _ _ _ witness satisfied realized => ⟨witness, satisfied, realized⟩

/-- A form's semantics from its route kind's semantics. The nodes are the
kind's, so the kind's handlers and bindings serve the form unchanged. -/
@[trust_claim] def FormSemantics.ofRoute {nodes : NodeSemantics} {α : Type} {source : Space α} {context : Ctx}
    {ty : Ty} {seat : Seat source context ty} {grade : Grade} {program : Code context grade ty}
    {kind : RequestKind seat grade} {form : RequestForm seat grade}
    (via : FormSemantics nodes program (.exact kind)) (route : FormRoute form kind) :
    FormSemantics nodes program form where
  rootDemand := via.rootDemand
  RootCondition := fun target => via.RootCondition target ∧ route.Condition target
  root := fun node => route.exhibit (via.root node)
  root_sound := by
    intro node interpretation sound ⟨viaCondition, routeCondition⟩
    obtain ⟨witness, satisfied, realized⟩ := via.root_sound node interpretation sound viaCondition
    exact route.sound _ routeCondition _ witness satisfied realized

/-! ### Recognized recursion -/

/-- A recursive body the fold recognizes. The guarded loop is recognized, and
the fold plans its attempt. -/
@[trust_claim] inductive Recognized {context : Ctx} {ty : Ty} :
    {grade : Grade} → Code (.thunk grade ty :: context) grade ty → Type
  | loop (attempt : context ⊢ Prob (Option ty)) : Recognized (Code.loopBody attempt)

/-- A child the fold plans inside a recognized body, as code at its own
context. -/
@[trust_claim] structure RecurChild : Type where
  context : Ctx
  grade : Grade
  ty : Ty
  code : Code context grade ty

/-- The children of a recognized body. -/
@[trust_claim] def Recognized.children {context : Ctx} {ty : Ty} {grade : Grade}
    {body : Code (.thunk grade ty :: context) grade ty} : Recognized body → List RecurChild
  | .loop attempt => [⟨_, _, _, attempt⟩]

/-- A child of a recognized body. -/
@[trust_claim] abbrev Recognized.Child {context : Ctx} {ty : Ty} {grade : Grade}
    {body : Code (.thunk grade ty :: context) grade ty} (recognized : Recognized body) : Type :=
  { child : RecurChild // child ∈ recognized.children }

/-- Drop the newest binder, where a phrase does not read it. -/
@[trust_claim] def dropHead {context : Ctx} {bound : Ty} : Finite.PartialRenaming (bound :: context) context
  | _, .head => none
  | _, .tail boundVar => some boundVar

/-- A phrase that does not read the newest binder is its dropped phrase
weakened. -/
@[trust_claim] theorem weaken_of_dropHead {context : Ctx} {bound : Ty} {judgment : Judgment}
    {phrase : Phrase (bound :: context) judgment} {dropped : Phrase context judgment}
    (found : Finite.renameOption phrase dropHead = some dropped) :
    dropped.weaken bound = phrase :=
  Finite.rename_of_renameOption phrase dropHead (Renaming.weaken bound)
    (fun boundVar image defined => by
      cases boundVar with
      | head => cases defined
      | tail boundVar => cases defined; rfl)
    found

/-- Recognize a recursive body by its syntax. A guarded loop body whose attempt
does not read the recursion thunk is recognized, and every other body is not. -/
@[trust_claim] def recognize? {context : Ctx} {ty : Ty} : {grade : Grade} →
    (body : Code (.thunk grade ty :: context) grade ty) → Option (Recognized body)
  | _, .bind (left := .prob) (right := .prob) source
      (.sumCases (left := .unit) (.var .head) (.force (.var (.tail (.tail .head))))
        (.ret (.var .head))) =>
      match found : Finite.renameOption source dropHead with
      | some attempt =>
          have shape : Code.loopBody attempt = .bind source
              (.sumCases (.var .head) (.force (.var (.tail (.tail .head)))) (.ret (.var .head))) := by
            rw [← weaken_of_dropHead found]
            rfl
          some (shape ▸ Recognized.loop attempt)
      | none => none
  | _, _ => none

/-! ### Handlers and policies -/

/-- One plan per code constructor, indexed by the policy's choice, each with
its local soundness equation. Values enter through their constructors' own
premises, so value syntax needs no handler. At a recognized recursion the
handler reads its children's plans. At any other recursion it reads the body's
syntax only. -/
@[trust_claim] structure Handlers (nodes : NodeSemantics) where
  Choice : Type
  ret : Choice → {context : Ctx} → {ty : Ty} → (value : context ⊢ ty) →
    NodePlan nodes (.ret value)
  realFn : Choice → {context : Ctx} → (function : RealFunction) → (argument : context ⊢ ℝ) →
    NodePlan nodes (.realFn function argument)
  prim : Choice → {context : Ctx} → (primitive : Prim) →
    (arguments : Args context primitive.parameters) → NodePlan nodes (.prim primitive arguments)
  lift : Choice → {context : Ctx} → {ty : Ty} → {inner : context ⊢ Prob ty} →
    NodePlan nodes inner → NodePlan nodes (.lift inner)
  bind : Choice → {context : Ctx} → {first ty : Ty} → {left right : Grade} →
    {source : Code context left first} → {continuation : Code (first :: context) right ty} →
    NodePlan nodes source → NodePlan nodes continuation →
      NodePlan nodes (.bind source continuation)
  score : Choice → {context : Ctx} → (weight : context ⊢ ℝ≥0) →
    NodePlan nodes (.score weight)
  normalize : Choice → {context : Ctx} → {ty : Ty} → {inner : context ⊢ Measure ty} →
    NodePlan nodes inner → NodePlan nodes (.normalize inner)
  sumCases : Choice → {context : Ctx} → {left right ty : Ty} → {grade : Grade} →
    (scrutinee : context ⊢ left ⊕ right) →
    {first : Code (left :: context) grade ty} → {second : Code (right :: context) grade ty} →
    NodePlan nodes first → NodePlan nodes second →
      NodePlan nodes (.sumCases scrutinee first second)
  superpose : Choice → {context : Ctx} → {index ty : Ty} → (countable : Countable index) →
    {branch : (context, index) ⊢ Measure ty} → NodePlan nodes branch →
      NodePlan nodes (.superpose countable branch)
  mem : Choice → {context : Ctx} → {key ty : Ty} → (keyed : Key key) →
    {branch : (context, key) ⊢ Prob ty} → NodePlan nodes branch →
      NodePlan nodes (.mem keyed branch)
  vmap : Choice → {context : Ctx} → {shape : Shape} → {argument ty : Ty} → {grade : Grade} →
    (values : context ⊢ argument^shape) →
    {branch : Code (argument :: context) grade ty} → NodePlan nodes branch →
      NodePlan nodes (.vmap values branch)
  force : Choice → {context : Ctx} → {grade : Grade} → {ty : Ty} →
    (thunk : Val context (.thunk grade ty)) → NodePlan nodes (.force thunk)
  recur : Choice → {context : Ctx} → {grade : Grade} → {ty : Ty} →
    {body : Code (.thunk grade ty :: context) grade ty} → (recognized : Recognized body) →
    ((child : recognized.Child) → NodePlan nodes child.val.code) →
      NodePlan nodes (.recur body)
  unrecognized : Choice → {context : Ctx} → {grade : Grade} → {ty : Ty} →
    (body : Code (.thunk grade ty :: context) grade ty) → NodePlan nodes (.recur body)
  ret_sound : ∀ choice {context ty} (value : context ⊢ ty), (ret choice value).Sound
  realFn_sound : ∀ choice {context} function (argument : context ⊢ ℝ),
    (realFn choice function argument).Sound
  prim_sound : ∀ choice {context} primitive (arguments : Args context primitive.parameters),
    (prim choice primitive arguments).Sound
  lift_sound : ∀ choice {context ty} {inner : context ⊢ Prob ty}
    (plan : NodePlan nodes inner), plan.Sound → (lift choice plan).Sound
  bind_sound : ∀ choice {context first ty left right} {source : Code context left first}
    {continuation : Code (first :: context) right ty}
    (sourcePlan : NodePlan nodes source) (continuationPlan : NodePlan nodes continuation),
    sourcePlan.Sound → continuationPlan.Sound → (bind choice sourcePlan continuationPlan).Sound
  score_sound : ∀ choice {context} (weight : context ⊢ ℝ≥0), (score choice weight).Sound
  normalize_sound : ∀ choice {context ty} {inner : context ⊢ Measure ty}
    (plan : NodePlan nodes inner), plan.Sound → (normalize choice plan).Sound
  sumCases_sound : ∀ choice {context left right ty grade}
    (scrutinee : context ⊢ left ⊕ right)
    {first : Code (left :: context) grade ty} {second : Code (right :: context) grade ty}
    (firstPlan : NodePlan nodes first) (secondPlan : NodePlan nodes second),
    firstPlan.Sound → secondPlan.Sound → (sumCases choice scrutinee firstPlan secondPlan).Sound
  superpose_sound : ∀ choice {context index ty} (countable : Countable index)
    {branch : (context, index) ⊢ Measure ty} (plan : NodePlan nodes branch),
    plan.Sound → (superpose choice countable plan).Sound
  mem_sound : ∀ choice {context key ty} (keyed : Key key)
    {branch : (context, key) ⊢ Prob ty} (plan : NodePlan nodes branch),
    plan.Sound → (mem choice keyed plan).Sound
  vmap_sound : ∀ choice {context shape argument ty grade}
    (values : context ⊢ argument^shape)
    {branch : Code (argument :: context) grade ty} (plan : NodePlan nodes branch),
    plan.Sound → (vmap choice values plan).Sound
  force_sound : ∀ choice {context grade ty} (thunk : Val context (.thunk grade ty)),
    (force choice thunk).Sound
  recur_sound : ∀ choice {context grade ty} {body : Code (.thunk grade ty :: context) grade ty}
    (recognized : Recognized body)
    (childPlans : (child : recognized.Child) → NodePlan nodes child.val.code),
    (∀ child, (childPlans child).Sound) → (recur choice recognized childPlans).Sound
  unrecognized_sound : ∀ choice {context grade ty}
    (body : Code (.thunk grade ty :: context) grade ty), (unrecognized choice body).Sound

/-- What a policy does at an occurrence. `offer` uses a supplied contribution
and otherwise expands. `select` uses one and otherwise refuses by name. -/
@[trust_claim] inductive CutMode
  | expand
  | offer
  | select
  deriving DecidableEq

/-- A policy chooses, for each code node, a cut mode and a handler choice. -/
@[trust_claim] structure AnswerPolicy {nodes : NodeSemantics} (handlers : Handlers nodes) where
  cut : {context : Ctx} → {grade : Grade} → {ty : Ty} → Code context grade ty → CutMode
  choose : {context : Ctx} → {grade : Grade} → {ty : Ty} → Code context grade ty →
    handlers.Choice

/-! ### Occurrences and cut sites -/

/-- A code occurrence in a program. It descends through the code children of
code constructors and into the children of recognized recursive bodies. Value
positions hold no code. -/
@[trust_claim] inductive Occurrence {context : Ctx} {grade : Grade} {ty : Ty} (program : Code context grade ty) :
    {context' : Ctx} → {grade' : Grade} → {ty' : Ty} → Code context' grade' ty' → Type
  | here : Occurrence program program
  | lift {context' : Ctx} {ty' : Ty} {inner : context' ⊢ Prob ty'} :
      Occurrence program (.lift inner) → Occurrence program inner
  | bindSource {context' : Ctx} {first ty' : Ty} {left right : Grade}
      {source : Code context' left first} {continuation : Code (first :: context') right ty'} :
      Occurrence program (.bind source continuation) → Occurrence program source
  | bindContinuation {context' : Ctx} {first ty' : Ty} {left right : Grade}
      {source : Code context' left first} {continuation : Code (first :: context') right ty'} :
      Occurrence program (.bind source continuation) → Occurrence program continuation
  | normalize {context' : Ctx} {ty' : Ty} {inner : context' ⊢ Measure ty'} :
      Occurrence program (.normalize inner) → Occurrence program inner
  | sumFirst {context' : Ctx} {left right ty' : Ty} {grade' : Grade}
      {scrutinee : context' ⊢ left ⊕ right}
      {first : Code (left :: context') grade' ty'} {second : Code (right :: context') grade' ty'} :
      Occurrence program (.sumCases scrutinee first second) → Occurrence program first
  | sumSecond {context' : Ctx} {left right ty' : Ty} {grade' : Grade}
      {scrutinee : context' ⊢ left ⊕ right}
      {first : Code (left :: context') grade' ty'} {second : Code (right :: context') grade' ty'} :
      Occurrence program (.sumCases scrutinee first second) → Occurrence program second
  | superpose {context' : Ctx} {index ty' : Ty} {countable : Countable index}
      {branch : (context', index) ⊢ Measure ty'} :
      Occurrence program (.superpose countable branch) → Occurrence program branch
  | mem {context' : Ctx} {key ty' : Ty} {keyed : Key key}
      {branch : (context', key) ⊢ Prob ty'} :
      Occurrence program (.mem keyed branch) → Occurrence program branch
  | vmap {context' : Ctx} {shape : Shape} {argument ty' : Ty} {grade' : Grade}
      {values : context' ⊢ argument^shape}
      {branch : Code (argument :: context') grade' ty'} :
      Occurrence program (.vmap values branch) → Occurrence program branch
  | recurChild {context' : Ctx} {grade' : Grade} {ty' : Ty}
      {body : Code (.thunk grade' ty' :: context') grade' ty'}
      (recognized : Recognized body) (child : recognized.Child) :
      Occurrence program (.recur body) → Occurrence program child.val.code

/-- A cut site: an occurrence the policy does not expand, at a first-order
reading of its context and result. -/
@[trust_claim] structure CutSite {context : Ctx} {grade : Grade} {ty : Ty}
    (cut : {context' : Ctx} → {grade' : Grade} → {ty' : Ty} → Code context' grade' ty' → CutMode)
    (program : Code context grade ty) : Type where
  context' : Ctx
  grade' : Grade
  ty' : Ty
  subterm : Code context' grade' ty'
  occurrence : Occurrence program subterm
  environment : FirstOrderContext context'
  result : FirstOrder ty'
  cutting : cut subterm ≠ .expand

variable {context : Ctx} {grade : Grade} {ty : Ty}
  {cut : {context' : Ctx} → {grade' : Grade} → {ty' : Ty} → Code context' grade' ty' → CutMode}
  {program : Code context grade ty}

/-- What a contribution at a site is about: the subterm's kernel. -/
@[trust_claim] abbrev siteCarrier (site : CutSite cut program) : Type :=
  Kernel site.environment.space site.result.space

/-- How a contribution's contract becomes the node certificate at its site.
The conditions are Props indexed by the demand, and the certificate reads only
the contribution's exhibit. -/
@[trust_claim] structure SiteAdapter (nodes : NodeSemantics) (site : CutSite cut program)
    (request : Request (siteCarrier site)) where
  Condition : nodes.Demand site.environment site.result → Prop
  node : (demand : nodes.Demand site.environment site.result) → RequestExh request →
    nodes.Node site.environment site.result site.subterm demand
  sound : ∀ demand (interpretation : Interpretation site.environment site.result site.subterm),
    Condition demand → ∀ exhibit witness, Sat request ⟦interpretation⟧ witness →
      Realizes (Iface request) exhibit witness → nodes.Sound (node demand exhibit) interpretation

/-- What a supplied contribution carries besides its artifact: an
interpretation of the subterm, the contract's target as that interpretation's
kernel, and an adapter into the node certificate. -/
@[trust_claim] structure SiteBinding (nodes : NodeSemantics) (site : CutSite cut program)
    (spec : ContributionSpec (siteCarrier site)) where
  interpretation : Interpretation site.environment site.result site.subterm
  target_eq : spec.target = ⟦interpretation⟧
  adapter : SiteAdapter nodes site spec.request

/-- A selected site with nothing supplied. It has no constructor. -/
@[trust_claim] inductive MissingContribution (site : CutSite cut program) : Type

end RePPL.Ag.Reflection
