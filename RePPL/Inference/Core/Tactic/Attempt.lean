module

public import Init
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Init.Meta.Defs
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Meta.Defs
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section
set_option autoImplicit false

set_option autoImplicit false

namespace RePPL.Inference.Core.Tactic.Attempt

inductive Role where
  | source
  | derived
  | request
  | rule
  | producer
  | operand
  | evidence
  | policy
  | resource
  | invariant
  | operation
  | specification
  | premise
  deriving Repr, DecidableEq

structure Scope where
  Object : Type
  root : Object
  Key : Type
  lookup : Key → Option Object
  Admissible : Role → Object → Prop
  Specifies : Object → Prop → Prop
  rootSource : Admissible .source root
  renderKey : Key → String

inductive Reference (scope : Scope) : Role → Type where
  | root : Reference scope .source
  | entry {role : Role} (key : scope.Key) (resolved : (scope.lookup key).isSome = true)
      (admissible : scope.Admissible role ((scope.lookup key).get resolved)) : Reference scope role

def Reference.resolve {scope : Scope} {role : Role} : Reference scope role → scope.Object
  | .root => scope.root
  | .entry key resolved _ => (scope.lookup key).get resolved

theorem Reference.admissible {scope : Scope} {role : Role} (reference : Reference scope role) :
    scope.Admissible role reference.resolve := by
  cases reference with
  | root => exact scope.rootSource
  | entry _ _ admitted => exact admitted

variable {scope : Scope}

def Reference.render {role : Role} : Reference scope role → String
  | .root => "source root"
  | .entry key _ _ => "entry " ++ scope.renderKey key

instance {role : Role} : Repr (Reference scope role) where
  reprPrec reference _ := reference.render

inductive Builtin where
  | rows
  | prim
  | affine
  | threshold
  | strengthen
  | substitute
  | ret
  | score
  | fail
  | lift
  | bind
  | scoreBind
  | sumCases
  | categorical
  | foldM
  | normalizeOk
  | superpose
  | mem
  | memRec
  | vmap
  | force
  | promote
  | fix
  | normalizeTotal
  | resourceBudget
  | referenceLookup
  deriving Repr, DecidableEq

def Builtin.role : Builtin → Role
  | .rows | .affine => .producer
  | .resourceBudget => .policy
  | .referenceLookup => .operation
  | _ => .rule

inductive Identity (scope : Scope) (role : Role) where
  | builtin (name : Builtin) (valid : name.role = role)
  | registered (reference : Reference scope role)
  deriving Repr

def Identity.render {role : Role} : Identity scope role → String
  | .builtin name _ => reprStr name
  | .registered reference => reference.render

inductive Capability (scope : Scope) where
  | finiteRows
  | affineThreshold
  | exactComparison
  | pure
  | firstOrder
  | total
  | drawFree
  | nonzero
  | positive
  | intervalBand
  | rulePremise (identity : Reference scope .premise)
  deriving Repr

structure Location where
  binders : Array UInt32
  bounded : binders.size ≤ 64
  omitted : Nat
  deriving Repr

structure Evidence (scope : Scope) where
  artifact : Reference scope .evidence
  source : Reference scope .source
  producer : Identity scope .producer
  capability : Capability scope
  deriving Repr

structure Reusable (scope : Scope) where
  items : Array (Evidence scope)
  bounded : items.size ≤ 16
  deriving Repr

theorem Reusable.ext {first second : Reusable scope} (items : first.items = second.items) :
    first = second := by
  cases first
  cases second
  cases items
  rfl

structure Charges where
  construction : Option Nat := none
  nodes : Option Nat := none
  typePayload : Option Nat := none
  literalPayload : Option Nat := none
  tensorPayload : Option Nat := none
  atomPayload : Option Nat := none
  resource : Option Nat := none
  deriving Repr

inductive RequestIdentity (scope : Scope) where
  | sourceOnly
  | registered (identity : Reference scope .request)
  deriving Repr

abbrev SourceReference (scope : Scope) := Reference scope .source

def SourceReference.render (reference : SourceReference scope) : String :=
  Reference.render reference

structure _root_.RePPL.Inference.Core.Tactic.Attempt (scope : Scope) where
  source : Reference scope .source
  site : SourceReference scope
  request : RequestIdentity scope
  rule : Identity scope .rule
  producer : Identity scope .producer
  location : Location
  capability : Capability scope
  reusable : Reusable scope
  charges : Charges
  deriving Repr

inductive ResourceUnit where
  | constructionSteps
  | nodes
  | payloadBytes
  | arenaBytes
  | heartbeats
  | stackFrames
  deriving Repr

structure ResourceExcess (scope : Scope) where
  owner : Identity scope .producer
  policy : Identity scope .policy
  unit : ResourceUnit
  used : Nat
  requested : Nat
  limit : Nat
  exceeded : limit < used + requested
  deriving Repr

def ResourceExcess.available (excess : ResourceExcess scope) : Nat := excess.limit - excess.used

def ResourceExcess.excess (excess : ResourceExcess scope) : Nat :=
  excess.used + excess.requested - excess.limit

theorem ResourceExcess.excess_positive (excess : ResourceExcess scope) : 0 < excess.excess :=
  Nat.sub_pos_of_lt excess.exceeded

structure Budget (scope : Scope) where
  owner : Identity scope .producer
  policy : Identity scope .policy
  unit : ResourceUnit
  used : Nat
  limit : Nat
  within : used ≤ limit
  deriving Repr

inductive Relation where
  | less
  | atMost
  | equal
  deriving Repr

structure Comparison (scope : Scope) where
  relation : Relation
  left : Reference scope .operand
  right : Reference scope .operand
  deriving Repr

inductive SubjectProjection where
  | value
  | resultType
  | contextBinder (offset : Nat)
  | sumLeftType
  | sumRightType
  deriving Repr, DecidableEq

def SubjectProjection.render : SubjectProjection → String
  | .value => "value"
  | .resultType => "result type"
  | .contextBinder offset => "context binder " ++ toString offset
  | .sumLeftType => "left summand type"
  | .sumRightType => "right summand type"

inductive MissingPremise (scope : Scope) where
  | grammar (capability : Capability scope)
  | capability (sought : Capability scope) (subject : Reference scope .source)
      (projection : SubjectProjection := .value)
  | exactTarget (specification : Reference scope .specification)
  | supplied (premise : Reference scope .premise)
  deriving Repr

structure NegativeFact (scope : Scope) where
  specification : Reference scope .specification
  predicate : Prop
  registered : scope.Specifies specification.resolve predicate
  denied : ¬ predicate

inductive Reason (scope : Scope) where
  | shapeNotRecognized (missing : MissingPremise scope) (negative : Option (NegativeFact scope) := none)
  | comparisonUndecided (operands : Comparison scope)
  | resourceExhausted (excess : ResourceExcess scope)

inductive FailureCause (scope : Scope) where
  | interrupted
  | allocation (resource : Reference scope .resource)
  | backend (operation : Reference scope .operation)
  | invariant (expected : Reference scope .invariant)
  deriving Repr

structure Failure (scope : Scope) where
  attempt : Attempt scope
  cause : FailureCause scope
  deriving Repr

inductive Result (scope : Scope) (certificate : Type) where
  | proved (evidence : certificate)
  | noEvidence (attempt : Attempt scope) (reason : Reason scope)
  | operationalFailure (failure : Failure scope)

namespace Result

variable {α β : Type}

def bind (result : Result scope α) (next : α → Result scope β) : Result scope β :=
  match result with
  | .proved evidence => next evidence
  | .noEvidence attempt reason => .noEvidence attempt reason
  | .operationalFailure failure => .operationalFailure failure

instance : Monad (Result scope) where
  pure := .proved
  bind := bind

def isProved : Result scope α → Bool
  | .proved _ => true
  | .noEvidence _ _ | .operationalFailure _ => false

def evidence (result : Result scope α) (proved : result.isProved = true) : α :=
  match result, proved with
  | .proved certificate, _ => certificate
  | .noEvidence _ _, impossible | .operationalFailure _, impossible =>
      absurd impossible Bool.false_ne_true

def toOption : Result scope α → Option α
  | .proved certificate => some certificate
  | .noEvidence _ _ | .operationalFailure _ => none

end Result

def Budget.spend (budget : Budget scope) (attempt : Attempt scope) (amount : Nat) :
    Result scope (Budget scope) :=
  if enough : budget.used + amount ≤ budget.limit then
    .proved { budget with used := budget.used + amount, within := enough }
  else
    .noEvidence attempt
      (.resourceExhausted ⟨budget.owner, budget.policy, budget.unit, budget.used, amount,
        budget.limit, Nat.lt_of_not_ge enough⟩)

def Capability.render : Capability scope → String
  | .finiteRows => "finite rows"
  | .affineThreshold => "affine threshold"
  | .exactComparison => "exact comparison"
  | .pure => "purity"
  | .firstOrder => "first-order reading"
  | .total => "totality"
  | .drawFree => "draw-freedom"
  | .nonzero => "nonzero denominator"
  | .positive => "positive coefficient"
  | .intervalBand => "interval band"
  | .rulePremise identity => "rule premise " ++ identity.render

def MissingPremise.render : MissingPremise scope → String
  | .grammar sought => "grammar for " ++ sought.render
  | .capability sought subject projection =>
      sought.render ++ " of " ++ projection.render ++ " at " ++ subject.render
  | .exactTarget specification => "exact target " ++ specification.render
  | .supplied premise => "premise " ++ premise.render

def Relation.render : Relation → String
  | .less => "<"
  | .atMost => "≤"
  | .equal => "="

def ResourceUnit.render : ResourceUnit → String
  | .constructionSteps => "construction steps"
  | .nodes => "nodes"
  | .payloadBytes => "payload bytes"
  | .arenaBytes => "arena bytes"
  | .heartbeats => "heartbeats"
  | .stackFrames => "stack frames"

def Reason.render : Reason scope → String
  | .shapeNotRecognized missing negative =>
      "shape not recognized; missing " ++
        missing.render ++
        (match negative with
        | none => ""
        | some fact => "; negative fact only for " ++ fact.specification.render)
  | .comparisonUndecided operands =>
      "comparison undecided: " ++
        operands.left.render ++
        " " ++
        operands.relation.render ++
        " " ++
        operands.right.render
  | .resourceExhausted excess =>
      "resource exhausted: owner " ++
        excess.owner.render ++
        ", policy " ++
        excess.policy.render ++
        ", " ++
        excess.unit.render ++
        ", used " ++
        toString excess.used ++
        ", requested " ++
        toString excess.requested ++
        ", limit " ++
        toString excess.limit ++
        ", available " ++
        toString excess.available ++
        ", excess " ++
        toString excess.excess

def RequestIdentity.render : RequestIdentity scope → String
  | .sourceOnly => "source-only"
  | .registered identity => identity.render

def render (attempt : Attempt scope) : String :=
  "source " ++
    attempt.source.render ++
    ", site " ++
    attempt.site.render ++
    ", request " ++
    attempt.request.render ++
    ", rule " ++
    attempt.rule.render ++
    ", producer " ++
    attempt.producer.render ++
    ", capability " ++
    attempt.capability.render ++
    ", binders " ++
    reprStr attempt.location.binders ++
    ", omitted " ++
    toString attempt.location.omitted ++
    ", reusable " ++
    reprStr attempt.reusable.items ++
    ", charges " ++
    reprStr attempt.charges

def FailureCause.render : FailureCause scope → String
  | .interrupted => "interrupted"
  | .allocation resource => "allocation failed for " ++ resource.render
  | .backend operation => "backend failed for " ++ operation.render
  | .invariant expected => "invariant failed: " ++ expected.render

def Result.render {α : Type} : Result scope α → String
  | .proved _ => "proved"
  | .noEvidence attempt reason => attempt.render ++ ": " ++ reason.render
  | .operationalFailure failure =>
      failure.attempt.render ++ ": operational failure: " ++ failure.cause.render

end RePPL.Inference.Core.Tactic.Attempt
namespace RePPL.Inference.Core.Tactic.Attempt

structure ScopeMap (source target : Scope) where
  object : source.Object → target.Object
  reference : {role : Role} → Reference source role → Reference target role
  resolves : ∀ {role : Role} (input : Reference source role),
    (reference input).resolve = object input.resolve
  specifications : ∀ (input : source.Object) (predicate : Prop),
    source.Specifies input predicate → target.Specifies (object input) predicate

variable {source middle target : Scope}

def ScopeMap.id (scope : Scope) : ScopeMap scope scope where
  object := _root_.id
  reference := _root_.id
  resolves _ := rfl
  specifications _ _ registered := registered

def ScopeMap.comp (following : ScopeMap middle target) (first : ScopeMap source middle) :
    ScopeMap source target where
  object := following.object ∘ first.object
  reference := following.reference ∘ first.reference
  resolves reference := (following.resolves (first.reference reference)).trans
    (congrArg following.object (first.resolves reference))
  specifications input predicate registered := following.specifications _ _
    (first.specifications input predicate registered)

def Identity.reindex (mapping : ScopeMap source target) {role : Role} :
    Identity source role → Identity target role
  | .builtin name valid => .builtin name valid
  | .registered reference => .registered (mapping.reference reference)

def Capability.reindex (mapping : ScopeMap source target) : Capability source → Capability target
  | .finiteRows => .finiteRows
  | .affineThreshold => .affineThreshold
  | .exactComparison => .exactComparison
  | .pure => .pure
  | .firstOrder => .firstOrder
  | .total => .total
  | .drawFree => .drawFree
  | .nonzero => .nonzero
  | .positive => .positive
  | .intervalBand => .intervalBand
  | .rulePremise premise => .rulePremise (mapping.reference premise)

def Evidence.reindex (mapping : ScopeMap source target) (evidence : Evidence source) :
    Evidence target where
  artifact := mapping.reference evidence.artifact
  source := mapping.reference evidence.source
  producer := evidence.producer.reindex mapping
  capability := evidence.capability.reindex mapping

def Reusable.reindex (mapping : ScopeMap source target) (reusable : Reusable source) :
    Reusable target where
  items := reusable.items.map (Evidence.reindex mapping)
  bounded := by simpa only [Array.size_map] using reusable.bounded

def RequestIdentity.reindex (mapping : ScopeMap source target) :
    RequestIdentity source → RequestIdentity target
  | .sourceOnly => .sourceOnly
  | .registered request => .registered (mapping.reference request)

def SourceReference.reindex (mapping : ScopeMap source target)
    (reference : SourceReference source) : SourceReference target :=
  mapping.reference reference

def reindex (mapping : ScopeMap source target) (attempt : Attempt source) : Attempt target where
  source := mapping.reference attempt.source
  site := attempt.site.reindex mapping
  request := attempt.request.reindex mapping
  rule := attempt.rule.reindex mapping
  producer := attempt.producer.reindex mapping
  location := attempt.location
  capability := attempt.capability.reindex mapping
  reusable := attempt.reusable.reindex mapping
  charges := attempt.charges

def ResourceExcess.reindex (mapping : ScopeMap source target) (excess : ResourceExcess source) :
    ResourceExcess target where
  owner := excess.owner.reindex mapping
  policy := excess.policy.reindex mapping
  unit := excess.unit
  used := excess.used
  requested := excess.requested
  limit := excess.limit
  exceeded := excess.exceeded

def NegativeFact.reindex (mapping : ScopeMap source target) (fact : NegativeFact source) :
    NegativeFact target where
  specification := mapping.reference fact.specification
  predicate := fact.predicate
  registered := by
    rw [mapping.resolves]
    exact mapping.specifications _ _ fact.registered
  denied := fact.denied

def MissingPremise.reindex (mapping : ScopeMap source target) :
    MissingPremise source → MissingPremise target
  | .grammar sought => .grammar (sought.reindex mapping)
  | .capability sought subject projection =>
      .capability (sought.reindex mapping) (mapping.reference subject) projection
  | .exactTarget specification => .exactTarget (mapping.reference specification)
  | .supplied premise => .supplied (mapping.reference premise)

def Comparison.reindex (mapping : ScopeMap source target) (operands : Comparison source) :
    Comparison target :=
  ⟨operands.relation, mapping.reference operands.left, mapping.reference operands.right⟩

def Reason.reindex (mapping : ScopeMap source target) : Reason source → Reason target
  | .shapeNotRecognized missing negative =>
      .shapeNotRecognized (missing.reindex mapping) (negative.map (NegativeFact.reindex mapping))
  | .comparisonUndecided operands => .comparisonUndecided (operands.reindex mapping)
  | .resourceExhausted excess => .resourceExhausted (excess.reindex mapping)

def FailureCause.reindex (mapping : ScopeMap source target) :
    FailureCause source → FailureCause target
  | .interrupted => .interrupted
  | .allocation resource => .allocation (mapping.reference resource)
  | .backend operation => .backend (mapping.reference operation)
  | .invariant expected => .invariant (mapping.reference expected)

def Failure.reindex (mapping : ScopeMap source target) (failure : Failure source) :
    Failure target :=
  ⟨failure.attempt.reindex mapping, failure.cause.reindex mapping⟩

def Result.reindex {α : Type} (mapping : ScopeMap source target) : Result source α → Result target α
  | .proved certificate => .proved certificate
  | .noEvidence attempt reason => .noEvidence (attempt.reindex mapping) (reason.reindex mapping)
  | .operationalFailure failure => .operationalFailure (failure.reindex mapping)

end RePPL.Inference.Core.Tactic.Attempt
namespace RePPL.Inference.Core.Tactic.Attempt

variable {source middle target : Scope}

theorem Identity.reindex_comp (first : ScopeMap source middle) (second : ScopeMap middle target)
    {role : Role} (identity : Identity source role) :
    (identity.reindex first).reindex second = identity.reindex (second.comp first) := by
  cases identity <;> rfl

theorem Capability.reindex_comp (first : ScopeMap source middle) (second : ScopeMap middle target)
    (capability : Capability source) :
    (capability.reindex first).reindex second = capability.reindex (second.comp first) := by
  cases capability <;> rfl

theorem Evidence.reindex_comp (first : ScopeMap source middle) (second : ScopeMap middle target)
    (evidence : Evidence source) :
    (evidence.reindex first).reindex second = evidence.reindex (second.comp first) := by
  simp only [Evidence.reindex, Identity.reindex_comp, Capability.reindex_comp]
  rfl

theorem Reusable.reindex_comp (first : ScopeMap source middle) (second : ScopeMap middle target)
    (reusable : Reusable source) :
    (reusable.reindex first).reindex second = reusable.reindex (second.comp first) := by
  apply Reusable.ext
  simp only [Reusable.reindex, Array.map_map]
  congr 1
  funext evidence
  exact evidence.reindex_comp first second

theorem RequestIdentity.reindex_comp (first : ScopeMap source middle)
    (second : ScopeMap middle target) (request : RequestIdentity source) :
    (request.reindex first).reindex second = request.reindex (second.comp first) := by
  cases request <;> rfl

theorem SourceReference.reindex_comp (first : ScopeMap source middle)
    (second : ScopeMap middle target) (reference : SourceReference source) :
    (reference.reindex first).reindex second = reference.reindex (second.comp first) :=
  rfl

theorem reindex_comp (first : ScopeMap source middle) (second : ScopeMap middle target)
    (attempt : Attempt source) :
    (attempt.reindex first).reindex second = attempt.reindex (second.comp first) := by
  simp only [Attempt.reindex, SourceReference.reindex_comp, RequestIdentity.reindex_comp,
    Identity.reindex_comp, Capability.reindex_comp, Reusable.reindex_comp]
  rfl

theorem ResourceExcess.reindex_comp (first : ScopeMap source middle)
    (second : ScopeMap middle target) (excess : ResourceExcess source) :
    (excess.reindex first).reindex second = excess.reindex (second.comp first) := by
  simp only [ResourceExcess.reindex, Identity.reindex_comp]

theorem NegativeFact.reindex_comp (first : ScopeMap source middle) (second : ScopeMap middle target)
    (fact : NegativeFact source) :
    (fact.reindex first).reindex second = fact.reindex (second.comp first) :=
  rfl

theorem MissingPremise.reindex_comp (first : ScopeMap source middle)
    (second : ScopeMap middle target) (missing : MissingPremise source) :
    (missing.reindex first).reindex second = missing.reindex (second.comp first) := by
  cases missing <;> simp only [MissingPremise.reindex, Capability.reindex_comp] <;> rfl

theorem Comparison.reindex_comp (first : ScopeMap source middle) (second : ScopeMap middle target)
    (operands : Comparison source) :
    (operands.reindex first).reindex second = operands.reindex (second.comp first) :=
  rfl

theorem Reason.reindex_comp (first : ScopeMap source middle) (second : ScopeMap middle target)
    (reason : Reason source) :
    (reason.reindex first).reindex second = reason.reindex (second.comp first) := by
  cases reason with
  | shapeNotRecognized missing negative =>
      simp only [Reason.reindex, MissingPremise.reindex_comp, Option.map_map]
      cases negative <;> rfl
  | comparisonUndecided operands => rfl
  | resourceExhausted excess => simp only [Reason.reindex, ResourceExcess.reindex_comp]

theorem FailureCause.reindex_comp (first : ScopeMap source middle) (second : ScopeMap middle target)
    (cause : FailureCause source) :
    (cause.reindex first).reindex second = cause.reindex (second.comp first) := by
  cases cause <;> rfl

theorem Failure.reindex_comp (first : ScopeMap source middle) (second : ScopeMap middle target)
    (failure : Failure source) :
    (failure.reindex first).reindex second = failure.reindex (second.comp first) := by
  simp only [Failure.reindex, Attempt.reindex_comp, FailureCause.reindex_comp]

theorem Result.reindex_comp {α : Type} (first : ScopeMap source middle)
    (second : ScopeMap middle target) (result : Result source α) :
    (result.reindex first).reindex second = result.reindex (second.comp first) := by
  cases result <;>
    simp only [Result.reindex, Attempt.reindex_comp, Reason.reindex_comp, Failure.reindex_comp]

end RePPL.Inference.Core.Tactic.Attempt
namespace RePPL.Inference.Core.Tactic.Attempt

variable {source target : Scope}

def Location.underBinder (location : Location) : Location :=
  if room : location.binders.size < 64 then
    { binders := #[location.binders.size.toUInt32] ++ location.binders
      bounded := by
        simp only [Array.size_append]
        change 1 + location.binders.size ≤ 64
        rw [Nat.add_comm]
        exact Nat.succ_le_of_lt room
      omitted := location.omitted }
  else { location with omitted := location.omitted + 1 }

def Location.under (location : Location) (binders : Nat) : Location :=
  binders.fold (fun _ _ location => location.underBinder) location

def atOriginal (attempt : Attempt target) (original : Reference target .source) (binders : Nat) :
    Attempt target :=
  { attempt with source := original, location := attempt.location.under binders }

def Result.atOriginal {α : Type} (original : Reference target .source) (binders : Nat) :
    Result target α → Result target α
  | .proved certificate => .proved certificate
  | .noEvidence attempt reason => .noEvidence (attempt.atOriginal original binders) reason
  | .operationalFailure failure =>
      .operationalFailure { failure with attempt := failure.attempt.atOriginal original binders }

def Result.rebase {α : Type} (mapping : ScopeMap source target)
    (original : Reference target .source) (binders : Nat) (result : Result source α) :
    Result target α :=
  (result.reindex mapping).atOriginal original binders

end RePPL.Inference.Core.Tactic.Attempt

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
