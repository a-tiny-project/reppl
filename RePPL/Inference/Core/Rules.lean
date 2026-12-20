module
import Lean.Elab.InfoTree.Main

public import RePPL.Inference.Core.Agreement
public import RePPL.Inference.Core.Guarantee
public import RePPL.Refinement
public import Probability.Measure.Additive.SFinite
public import RePPL.Ch.Registry.Reads
import RePPL.Ch.Registry.Provenance
public import Lean.Meta.Tactic.Util
public import Lean.Meta.Offset
public import RePPL.Inference.Core.RequestMetadata
public meta import RePPL.Ch.Registry.Provenance
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.PPGoal
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.PPGoal
import all Lean.Parser.Extension
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Extension
import all Lean.PrettyPrinter.Delaborator.TopDownAnalyze
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.PrettyPrinter.Delaborator.TopDownAnalyze
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # Template registrations

The registries a template declares itself in, where the template is defined.
`derive` reads them in `RePPL/Inference/Derive.lean`. The templates need only this module.
-/

set_option autoImplicit false

namespace RePPL.Inference.Core.Rules

open Lean Meta

/-- A hole a template may leave empty. A template states an optional premise at
this type with the default `none`. `apply_rule` opens the premise's value as a
goal, and when no `case` written directly after the `apply_rule` fills that goal,
it passes `none`. -/
abbrev OptionalHole.{u} (α : Type u) : Type u := Option α

/-! ### Algorithms and conversions keyed by request

`@[algorithm]` and `@[conversion]` register a declaration for `derive` to apply
by itself at a goal that asks the request its conclusion asks. The key is the
request's head constant, read through every `Request.pullback` and `qualify`
around it: a pullback asks its request along a map, and every qualified request
is `qualify` of its guarantee's. `derive` applies a registered declaration only
where the goal determines every parameter; one that would leave a parameter open
is reported, never applied. Registrations are `local`, `scoped` or global, as
`@[church]` registrations are, and `@[algorithm p]` / `@[conversion p]` gives a
priority, 1000 by default. `@[algorithm r]` / `@[conversion r]` registers at a
named rank `r`, a `PolicyRank` of the request's category, and takes the rank's
value as its priority.

The registration order never chooses the algorithm. A listed template
(`derive using [t]`) is pinned. Otherwise `derive` first derives the
composition rules at each construct the goal's program reads as, in the order
its head unfolds, a later construct only when the earlier ones' rules refuse
(`Decompose.Select.candidates`), then the bridges between keys at the goal's
program by rank (`Decompose.Select.bridges`), and only when none finishes the
templates.
Among templates it derives every determined template of the highest priority
at which one finishes, prefers those that close every premise over those that
leave propositions, and fails when more than one is left, naming them and the
`derive using` that pins one. -/

/-- Which band of a category's rank ladder a registration occupies.
The `registered` band holds algorithms and conversions; the `rule` band sits
strictly below `registered` at every value, priority 0 included. -/
inductive Band where
  | registered
  | rule
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Numeric order of a rank band, larger tried first. -/
def Band.rankOrder : Band → Nat
  | .registered => 1
  | .rule => 0

/-- Whether `left` ranks strictly above `right` by band and value. -/
def Band.above (left right : Band) (leftValue rightValue : Nat) : Bool :=
  left.rankOrder > right.rankOrder || (left == right && leftValue > rightValue)

/-- Whether a registered declaration is an inference algorithm or a request
conversion. -/
inductive RegistrationKind where
  | algorithm
  | conversion
  deriving BEq, DecidableEq, Repr, Inhabited

/-- One registered algorithm or conversion and the request it is keyed under. -/
structure Registration where
  key : Name
  declaration : Name
  kind : RegistrationKind := .algorithm
  priority : Nat := eval_prio default
  /-- Which band of the request's rank ladder this registration occupies. -/
  band : Band := .registered
  /-- The named rank it was registered at, if any. -/
  rank : Option Name := none
  /-- For an agreement route, the equivalence whose reverse direction it is
  (`routeEquivalence?`). -/
  equivalence : Option Name := none
  deriving Inhabited

initialize registrationExtension :
    ScopedEnvExtension Registration Registration (Array Registration) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := fun _ entry => pure entry
    toOLeanEntry := id
    addEntry := Array.push
  }

/-- An obligation a law states as its own subgoal, keyed like a request. A
structure tagged `@[obligation]` is its own key, so a template concluding it is
a route `derive` takes at the subgoal by the template rules: the highest
priority that closes, unless the caller pins another. -/
initialize obligationAttribute : TagAttribute ←
  registerTagAttribute `obligation "an obligation structure, whose templates are its routes"

/-- The head of the request an answer, a plan of one, or an exhibit's agreement
asks, the key its templates are registered under. An agreement is keyed by its
request's head, as an answer to that request is: the request's agreement routes
and its producers share the key, and each applies only at a goal of its own
kind. An obligation is keyed by its own head. -/
def requestKey? (type : Expr) : MetaM (Option Name) := do
  let mut type ← whnfR type
  if type.isAppOfArity ``Refinement 1 then type ← whnfR type.appArg!
  unless type.isAppOfArity ``Answer 4 || type.isAppOfArity ``Agreement.Answers 5 do
    let some head := type.getAppFn.constName? | return none
    return if obligationAttribute.hasTag (← getEnv) head then some head else none
  let mut request ← instantiateMVars (type.getArg! 2)
  -- A pullback asks its request along a map, and a qualified request asks its
  -- guarantee's: both are read through, in any order and to any depth.
  while request.isAppOf ``Request.pullback || request.isAppOf ``Guarantee.qualify do
    request := request.appArg!
  return request.getAppFn.constName?

/-- The algorithms and conversions registered under a request, with their bands
and priorities, in registration order. A declaration registered more than once,
as a local registration over a global one is, appears once at its highest band
and priority. -/
def registrationsWithBandFor (environment : Environment) (key : Name) :
    Array (Name × Band × Nat) :=
  (registrationExtension.getState environment).foldl (init := #[]) fun found entry =>
    if entry.key != key then found
    else
      match found.findIdx? (·.1 == entry.declaration) with
      | some index => found.modify index fun (name, band, priority) =>
          if Band.above entry.band band entry.priority priority then
            (name, entry.band, entry.priority)
          else (name, band, priority)
      | none => found.push (entry.declaration, entry.band, entry.priority)

/-- The algorithms and conversions registered under a request, with their
priorities, in registration order. A declaration registered more than once, as
a local registration over a global one is, appears once at its highest priority. -/
def registrationsFor (environment : Environment) (key : Name) : Array (Name × Nat) :=
  (registrationsWithBandFor environment key).map fun (name, _, priority) => (name, priority)

/-- Whether a declaration is registered as an algorithm or conversion. -/
def isRegistered (environment : Environment) (declaration : Name) : Bool :=
  (registrationExtension.getState environment).any (·.declaration == declaration)

/-- The equivalence a registered agreement route is the reverse direction of,
so that its premise is necessary as well as sufficient. `none` for any other
declaration. -/
def agreementEquivalence? (environment : Environment) (declaration : Name) : Option Name :=
  (registrationExtension.getState environment).findSome? fun entry =>
    if entry.declaration == declaration then entry.equivalence else none

/-- The equivalence an agreement route is proved by: the route's value is
`(equivalence …).mpr agreement`, where `agreement` is its last binder. The
kernel checked that value against the route's statement, so the equivalence
relates the route's conclusion to that binder's type, and the binder is
necessary as well as sufficient. `none` for a route proved any other way,
which may be sufficient only. -/
def routeEquivalence? (declaration : Name) : MetaM (Option Name) := do
  -- A public theorem's attributes run while exporting, which shows the theorem
  -- as an axiom, and `value?` reads a theorem's proof only when asked.
  let some value ← withoutExporting do
      return (← getConstInfo declaration).value? (allowOpaque := true)
    | return none
  lambdaTelescope value fun binders body => do
    let body := body.consumeMData
    unless body.isAppOfArity ``Iff.mpr 4 && binders.back? == some body.appArg! do
      return none
    return body.appFn!.appArg!.getAppFn.constName?

/-- `registrationsFor` and `isRegistered` as the notebook driver recomputes a
recorded search (`RePPL.Ch.Reads`): a registration search under its request key,
and a check of one declaration under its own name. -/
initialize
  Ch.Registry.Reads.registerReader `template registrationsFor
  Ch.Registry.Reads.registerReader `template.declaration fun environment declaration =>
    if isRegistered environment declaration then #[(declaration, 0)] else #[]

/-- The first encoding binder a template's conclusion does not state, if any.
An encoding counts as stated where it appears as itself, not only through its
map or its measurability: unifying the conclusion with a goal then assigns it,
so `derive` never leaves an encoding open or searches for one. The encoding is
named rather than imported, since the templates' encoding module imports the
estimators this registry precedes. -/
def unstatedEncoding? (type : Expr) : MetaM (Option Name) :=
  forallTelescopeReducing type fun binders conclusion => do
    let projections :=
      [`RePPL.Inference.Exact.Encoded.Encoding.encode, `RePPL.Inference.Exact.Encoded.Encoding.measurable]
    let stated := conclusion.replace fun term =>
      if projections.any term.isAppOf then some (mkConst `projected) else none
    for binder in binders do
      let binderType ← whnfR (← inferType binder)
      if binderType.isAppOf `RePPL.Inference.Exact.Encoded.Encoding &&
          !stated.containsFVar binder.fvarId! then
        return some (← binder.fvarId!.getUserName)
    return none

/-- A named rank: the category it orders, its value, and the band it occupies.
A declaration `def r : PolicyRank := { category := c, value := v }` names one
in the `registered` band, and `{ category := c, value := v, band := .rule }`
names one in the `rule` band, which sits strictly below every `registered`
rank, priority 0 included. Ranks are values, so a rung goes between two others
by a new declaration, with no edit here. -/
structure PolicyRank where
  category : RequestMetadata.State.Category
  value : Nat
  band : Band := .registered
  deriving BEq, Repr

/-- Whether `left` ranks strictly above `right` on its category's ladder:
ordered first by band (`registered` above `rule`) and then by value. -/
def PolicyRank.above (left right : PolicyRank) : Bool :=
  Band.above left.band right.band left.value right.value

/-! The library's ranks, one per place a registered template holds. -/
namespace Rank

/-- An exact sampler at unit weight, below every other weighted producer. -/
def weightedUnit : PolicyRank := { category := .weightedDraw, value := 500 }
/-- An exact answer against the program's own law, tried before the same
answer against a reference. -/
def exactOwnLaw : PolicyRank := { category := .exact, value := 2000 }
/-- An exact answer read from one the goal already delivers. -/
def exactDelivered : PolicyRank := { category := .exact, value := 1100 }
/-- An exact answer computed from the program. -/
def exactComputed : PolicyRank := { category := .exact, value := 1000 }
/-- An exact answer that qualifies itself. -/
def qualifiedExact : PolicyRank := { category := .qualified, value := 2000 }
/-- An estimate against the program's own law, tried before the same estimate
against a reference. -/
def qualifiedOwnLaw : PolicyRank := { category := .qualified, value := 1800 }
/-- An estimate assembled from estimates of a program's parts. -/
def qualifiedComposite : PolicyRank := { category := .qualified, value := 1500 }
/-- An estimate from a weighted sampler or through a lift. -/
def qualifiedGeneral : PolicyRank := { category := .qualified, value := 1000 }

end Rank

/-- The category of a request key, when its facts state one. -/
def categoryOf? (environment : Environment) (key : Name) : Option RequestMetadata.State.Category :=
  (RequestMetadata.State.requestFactsFor? environment key).bind (·.category)

/-- The rank a declaration of type `PolicyRank` names, read from its value. -/
def policyRank? (declaration : Name) : MetaM (Option PolicyRank) := do
  unless (← getConstInfo declaration).type.isConstOf ``PolicyRank do return none
  let value ← whnf (mkConst declaration)
  let #[category, rank, bandExpr] := value.getAppArgs | return none
  let category : Option RequestMetadata.State.Category := match (← whnf category).constName? with
    | some ``RequestMetadata.State.Category.exactSampler => some .exactSampler
    | some ``RequestMetadata.State.Category.weightedDraw => some .weightedDraw
    | some ``RequestMetadata.State.Category.invariant => some .invariant
    | some ``RequestMetadata.State.Category.exact => some .exact
    | some ``RequestMetadata.State.Category.qualified => some .qualified
    | some ``RequestMetadata.State.Category.obligation => some .obligation
    | _ => none
  let some category := category | return none
  let some value ← evalNat (← whnf rank) |>.run | return none
  let band : Option Band := match (← whnf bandExpr).constName? with
    | some ``Band.registered => some .registered
    | some ``Band.rule => some .rule
    | _ => none
  let some band := band | return none
  return some { category, value, band }

/-- An algorithm only `apply_rule` applies, never `derive` by itself.
`stayInvariant` (`RePPL/Inference/SMC/Prefixes.lean`) carries it: the identity
kernel leaves every target invariant, so as an automatic answer to an invariant
request it would answer every one and move nothing. -/
initialize explicitCutAttribute : TagAttribute ←
  registerTagAttribute `explicit_cut
    "an algorithm `apply_rule` applies and `@[algorithm]`/`@[conversion]` refuse"

/-- Attribute syntax for `@[conversion]`, `@[conversion p]`, and
`@[conversion r]`, using a non-reserved symbol so `conversion` stays free as a
binder or field name. -/
syntax (name := conversion) &"conversion" (ppSpace (prio <|> ident))? : attr

def addRegistration (kind : RegistrationKind) (declName : Name) (stx : Syntax)
    (attributeKind : AttributeKind) : AttrM Unit := do
  let attrLabel := match kind with | .algorithm => "@[algorithm]" | .conversion => "@[conversion]"
  let rank ← match stx[1].getOptional? with
    | some argument => if argument.isIdent then
        some <$> Elab.realizeGlobalConstNoOverloadWithInfo argument else pure none
    | none => pure none
  let type := (← getConstInfo declName).type
  let key ← (forallTelescopeReducing type fun _ conclusion => requestKey? conclusion).run'
  let some key := key
    | throwError "{declName}: `{attrLabel}` needs a conclusion that is an answer to a \
        request, a plan of one, or an exhibit's agreement with one"
  if explicitCutAttribute.hasTag (← getEnv) declName then
    throwError "{declName}: `@[explicit_cut]` keeps it to `apply_rule`, so `{attrLabel}` \
      refuses it"
  let (priority, band) ← match rank with
    | some rank =>
        let some value ← (policyRank? rank).run' | throwError "{declName}: `{rank}` is not a rank"
        unless categoryOf? (← getEnv) key == some value.category do
          let found := match categoryOf? (← getEnv) key with
            | some category => m!"is of {repr category}"
            | none => m!"has no category"
          throwError "{declName}: the rank `{rank}` orders {repr value.category}, and \
            the request `{key}` {found}"
        pure (value.value, value.band)
    | none =>
        let priority ← if stx.getKind == ``conversion ||
            stx.getKind == `RePPL.Inference.Density.Template.algorithm then
          getAttrParamOptPrio stx[1] else Attribute.Builtin.getPrio stx
        pure (priority, Band.registered)
  if (← (unstatedEncoding? type).run').isSome then
    throwError "algorithm: `{declName}` takes an encoding its conclusion does not state"
  let agreement ← (forallTelescopeReducing type fun _ conclusion => do
    return (← whnfR conclusion).isAppOfArity ``Agreement.Answers 5).run'
  let equivalence ← if agreement then (routeEquivalence? declName).run' else pure none
  if agreement && equivalence.isNone then
    throwError "{declName}: an agreement route is proved as `(h …).mpr agreement`, where \
      `h` states its conclusion iff `agreement`, its last binder. A route proved otherwise \
      may be sufficient only."
  registrationExtension.add { key, declaration := declName, kind, priority, band, rank, equivalence }
    attributeKind
  Ch.Registry.Provenance.record `template declName attributeKind

initialize registerBuiltinAttribute {
  name := `algorithm
  descr := "register an algorithm that `derive` applies at a goal asking its conclusion's \
    request, when the goal determines every parameter"
  applicationTime := .afterCompilation
  add := addRegistration .algorithm
}

initialize registerBuiltinAttribute {
  name := `conversion
  descr := "register a request conversion that `derive` applies at a goal asking its \
    conclusion's request, when the goal determines every parameter"
  applicationTime := .afterCompilation
  add := addRegistration .conversion
}

/-! ### Necessary premises

A template's premise is sufficient for its conclusion by the template's own
proof. `@[necessary_premise t.role]` registers an equivalence stating that it is
necessary too, at the step `t` builds: the upper side is that step's agreement,
the lower side the premise's. A refutation of the premise carries out through it
and through nothing else. -/

/-- The equivalence that makes the premise `role` of `template` necessary. -/
structure NecessaryPremise where
  template : Name
  role : Name
  equivalence : Name
  deriving Inhabited

initialize necessaryPremiseExtension :
    SimpleScopedEnvExtension NecessaryPremise (Array NecessaryPremise) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := Array.push
  }

/-- The equivalence registered for the premise `role` of `template`, if any. -/
def necessaryPremise? (environment : Environment) (template role : Name) : Option Name :=
  (necessaryPremiseExtension.getState environment).findSome? fun entry =>
    if entry.template == template && entry.role == role then some entry.equivalence else none

initialize registerBuiltinAttribute {
  name := `necessary_premise
  descr := "register an equivalence between a template's conclusion at the step it builds \
    and the agreement of one of its premises, written `@[necessary_premise t.role]`"
  applicationTime := .afterCompilation
  add := fun declName stx attributeKind => do
    let some argument := stx[1].getOptional?
      | throwError "{declName}: `@[necessary_premise]` names `template.role`"
    let .str template role := argument.getId.eraseMacroScopes
      | throwError "{declName}: `@[necessary_premise]` names `template.role`"
    let template ← Elab.realizeGlobalConstNoOverloadWithInfo (mkIdentFrom argument template)
    let answersBoth ← (forallTelescopeReducing (← getConstInfo declName).type fun _ conclusion => do
      let conclusion ← whnfR conclusion
      unless conclusion.isAppOfArity ``Iff 2 do
        return false
      return (← whnfR (conclusion.getArg! 0)).isAppOfArity ``Agreement.Answers 5 &&
        (← whnfR (conclusion.getArg! 1)).isAppOfArity ``Agreement.Answers 5).run'
    unless answersBoth do
      throwError "{declName}: a necessary premise's equivalence relates two agreements"
    necessaryPremiseExtension.add { template, role := .mkSimple role, equivalence := declName }
      attributeKind
}

/-! ### The s-finiteness of standard references

A template that takes a reference measure, such as `mh` or `mhBlock`, asks for
its s-finiteness at every parameter, `∀ parameter, SFinite (reference
parameter)`. That is a fact about the reference, which the caller names, and
not about the program. `@[reference_finite]` registers a witness `SFinite μ` for
a standard reference `μ`, and `derive` closes the premise when the reference
at a parameter unfolds to a registered `μ`, as a constant kernel of Lebesgue
measure does. -/

initialize referenceFiniteExtension : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := fun witnesses witness => witnesses.push witness
  }

initialize registerBuiltinAttribute {
  name := `reference_finite
  descr := "register the s-finiteness witness `SFinite μ` of a standard reference measure, \
    which `derive` uses for a template's reference premise"
  applicationTime := .afterCompilation
  add := fun declName stx attributeKind => do
    Attribute.Builtin.ensureNoArgs stx
    let type := (← getConstInfo declName).type
    unless type.getAppFn.constName? == some ``Probability.Measure.Measure.SFinite do
      throwError "{declName}: `@[reference_finite]` needs a statement `SFinite μ`"
    referenceFiniteExtension.add declName attributeKind
    Ch.Registry.Provenance.record `reference_finite declName attributeKind
}

/-- A registered witness for an s-finiteness premise at every parameter, and
the witness's name, when the reference at a parameter unfolds to a registered
measure. -/
def referenceFinite? (goal : MVarId) : MetaM (Option (Expr × Name)) := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  -- These premises are direct `SFinite` claims or explicit families of them.
  -- Do not reduce an unrelated request's potentially large program index.
  unless type.isAppOf ``Probability.Measure.Measure.SFinite ||
      (match type with | .forallE .. => true | _ => false) do
    return none
  forallTelescopeReducing type fun parameters body => do
    unless (← whnfR body).isAppOf ``Probability.Measure.Measure.SFinite do return none
    let witnesses := referenceFiniteExtension.getState (← getEnv)
    Ch.Registry.Reads.record `reference_finite .anonymous fun _ => witnesses.map (·, 0)
    for witness in witnesses do
      let value ← mkConstWithFreshMVarLevels witness
      let saved ← saveState
      if ← isDefEq body (← inferType value) then
        return some (← mkLambdaFVars parameters value, witness)
      saved.restore
    return none

initialize Ch.Registry.Reads.registerReader `reference_finite fun environment _ =>
  (referenceFiniteExtension.getState environment).map (·, 0)

end RePPL.Inference.Core.Rules

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
