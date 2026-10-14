import RePPL.Ag.Guarantee
import RePPL.Refinement
import Problib.Measure.Additive.SFinite
import RePPL.Ch.Reads
import RePPL.Ch.Provenance
import Lean

/-! # Template registrations

The registries a template declares itself in, where the template is defined.
`derive` (`RePPL/Ag/Derive/Template.lean`) reads them; the templates need only
this module, not the tactic engine.
-/

set_option autoImplicit false

namespace RePPL.Ag

open Lean Meta

/-- A hole a template may leave empty. A template states an optional premise at
this type with the default `none`. `cut_with` opens the premise's value as a
goal, and when no `case` written directly after the `cut_with` fills that goal,
it passes `none`. -/
abbrev OptionalHole.{u} (α : Type u) : Type u := Option α

/-! ### Templates keyed by request

`@[template]` registers a declaration for `derive` to apply by itself at a goal
that asks the request its conclusion asks. The key is the request's head
constant, read through every `Request.pullback` and `qualify` around it: a
pullback asks its request along a map, and every qualified request is
`qualify` of its guarantee's. `derive` applies a registered template only
where the goal determines every parameter; a template that would leave one open
is reported, never applied. Registrations are `local`, `scoped` or global, as
`@[church]` registrations are, and `@[template p]` gives a priority, 1000 by
default. `@[template r]` registers at a named rank `r`, a `PolicyRank` of the
request's category, and takes the rank's value as its priority.

The registration order never chooses the algorithm. A listed template
(`derive using [t]`) is pinned. Otherwise `derive` derives every determined
template of the highest priority at which one finishes, prefers those that
close every premise over those that leave propositions, and fails when more
than one is left, naming them and the `derive using` that pins one. -/

/-- One registered template and the request it is keyed under. -/
structure TemplateEntry where
  key : Name
  declaration : Name
  priority : Nat := eval_prio default
  /-- The named rank it was registered at, if any. -/
  rank : Option Name := none
  deriving Inhabited

initialize templateExtension :
    ScopedEnvExtension TemplateEntry TemplateEntry (Array TemplateEntry) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := fun _ entry => pure entry
    toOLeanEntry := id
    addEntry := Array.push
  }

/-- The head of the request an answer or a plan of one asks, the key its
templates are registered under. -/
def requestKey? (type : Expr) : MetaM (Option Name) := do
  let mut type ← whnfR type
  if type.isAppOfArity ``Refinement 1 then
    type ← whnfR type.appArg!
  unless type.isAppOfArity ``Answer 4 do
    return none
  let mut request ← instantiateMVars (type.getArg! 2)
  -- A pullback asks its request along a map, and a qualified request asks its
  -- guarantee's: both are read through, in any order and to any depth.
  while request.isAppOf ``Request.pullback || request.isAppOf ``qualify do
    request := request.appArg!
  return request.getAppFn.constName?

/-- The templates registered under a request, with their priorities, in
registration order. A declaration registered more than once, as a local
registration over a global one is, appears once at its highest priority. -/
def templatesFor (environment : Environment) (key : Name) : Array (Name × Nat) :=
  (templateExtension.getState environment).foldl (init := #[]) fun found entry =>
    if entry.key != key then found
    else match found.findIdx? (·.1 == entry.declaration) with
      | some index => found.modify index fun (name, priority) => (name, max priority entry.priority)
      | none => found.push (entry.declaration, entry.priority)

/-- Whether a declaration is a registered template. -/
def isTemplate (environment : Environment) (declaration : Name) : Bool :=
  (templateExtension.getState environment).any (·.declaration == declaration)

/-- `templatesFor` and `isTemplate` as the notebook driver recomputes a
recorded search (`RePPL.Ch.Reads`): a template search under its request key,
and a check of one declaration under its own name. -/
initialize
  Ch.Reads.registerReader `template templatesFor
  Ch.Reads.registerReader `template.declaration fun environment declaration =>
    if isTemplate environment declaration then #[(declaration, 0)] else #[]

/-- The first encoding binder a template's conclusion does not state, if any.
An encoding counts as stated where it appears as itself, not only through its
map or its measurability: unifying the conclusion with a goal then assigns it,
so `derive` never leaves an encoding open or searches for one. The encoding is
named rather than imported, since the templates' encoding module imports the
estimators this registry precedes. -/
def unstatedEncoding? (type : Expr) : MetaM (Option Name) :=
  forallTelescopeReducing type fun binders conclusion => do
    let projections := [`RePPL.Ag.Continuous.Encoding.encode,
      `RePPL.Ag.Continuous.Encoding.measurable]
    let stated := conclusion.replace fun term =>
      if projections.any term.isAppOf then some (mkConst `projected) else none
    for binder in binders do
      let binderType ← whnfR (← inferType binder)
      if binderType.isAppOf `RePPL.Ag.Continuous.Encoding &&
          !stated.containsFVar binder.fvarId! then
        return some (← binder.fvarId!.getUserName)
    return none

/-- The request categories a template ladder is ordered within. -/
inductive Category where
  | exactSampler
  | weightedDraw
  | invariant
  | exact
  | qualified
  deriving BEq, Repr, Inhabited

/-- A named rank: the category it orders and its place there. A declaration
`def r : PolicyRank := ⟨c, v⟩` names one, and `@[template r]` registers a
template at it. Ranks are values, so a rung goes between two others by a new
declaration, with no edit here. -/
structure PolicyRank where
  category : Category
  value : Nat

/-! The library's ranks, one per place a registered template holds. -/
namespace Rank

/-- An exact sampler from a finite model's tables. -/
def samplerFinite : PolicyRank := ⟨.exactSampler, 1000⟩
/-- An exact sampler from the row compiler, below every other. -/
def samplerRows : PolicyRank := ⟨.exactSampler, 500⟩
/-- A step weighted by its own structure: a score, a lift, a block kept. -/
def weightedStep : PolicyRank := ⟨.weightedDraw, 1000⟩
/-- An exact sampler at unit weight, below every other weighted producer. -/
def weightedUnit : PolicyRank := ⟨.weightedDraw, 500⟩
/-- An exact answer against the program's own law, tried before the same
answer against a reference. -/
def exactOwnLaw : PolicyRank := ⟨.exact, 2000⟩
/-- An exact answer read from one the goal already delivers. -/
def exactDelivered : PolicyRank := ⟨.exact, 1100⟩
/-- An exact answer computed from the program. -/
def exactComputed : PolicyRank := ⟨.exact, 1000⟩
/-- An exact answer from the row compiler, below every other. -/
def exactRows : PolicyRank := ⟨.exact, 500⟩
/-- An exact answer that qualifies itself. -/
def qualifiedExact : PolicyRank := ⟨.qualified, 2000⟩
/-- An estimate against the program's own law, tried before the same estimate
against a reference. -/
def qualifiedOwnLaw : PolicyRank := ⟨.qualified, 1800⟩
/-- An estimate assembled from estimates of a program's parts. -/
def qualifiedComposite : PolicyRank := ⟨.qualified, 1500⟩
/-- An estimate from a weighted sampler or through a lift. -/
def qualifiedGeneral : PolicyRank := ⟨.qualified, 1000⟩

end Rank

/-- The category of each request key. The requests are named rather than
imported, as `unstatedEncoding?` names the encoding: their modules import the
templates this registry precedes. -/
def requestCategories : List (Name × Category) :=
  [(`RePPL.Ag.Templates.normalizedRequest, .exactSampler),
    (`RePPL.Ag.Weighted.weightedSamplerRequest, .weightedDraw),
    (`RePPL.Ag.Templates.invariantRequest, .invariant),
    (`RePPL.Ag.Continuous.integralRequest, .exact),
    (`RePPL.Ag.Continuous.densityRequest, .exact),
    (`RePPL.Ag.Weighted.secondMomentRequest, .exact),
    (`RePPL.Ag.Continuous.unbiasedDensity, .qualified),
    (`RePPL.Ag.Continuous.reciprocallyWeighted, .qualified)]

/-- The category of a request key, when it has one. -/
def categoryOf? (key : Name) : Option Category :=
  (requestCategories.find? (·.1 == key)).map (·.2)

/-- The rank a declaration of type `PolicyRank` names, read from its value. -/
def policyRank? (declaration : Name) : MetaM (Option PolicyRank) := do
  unless (← getConstInfo declaration).type.isConstOf ``PolicyRank do
    return none
  let value ← whnf (mkConst declaration)
  let #[category, rank] := value.getAppArgs | return none
  let category := match (← whnf category).constName? with
    | some ``Category.exactSampler => some .exactSampler
    | some ``Category.weightedDraw => some .weightedDraw
    | some ``Category.invariant => some .invariant
    | some ``Category.exact => some .exact
    | some ``Category.qualified => some .qualified
    | _ => none
  let some category := category | return none
  let some value ← evalNat (← whnf rank) |>.run | return none
  return some { category, value }

/-- A template only `cut_with` applies, never `derive` by itself. `stayInvariant`
(`RePPL/Ag/Templates/Prefixes.lean`) carries it: the identity kernel leaves every
target invariant, so as an automatic answer to an invariant request it would
answer every one and move nothing. -/
initialize explicitCutAttribute : TagAttribute ←
  registerTagAttribute `explicit_cut "a template `cut_with` applies and `@[template]` refuses"

initialize registerBuiltinAttribute {
  name := `template
  descr := "register a template that `derive` applies at a goal asking its conclusion's \
    request, when the goal determines every parameter"
  applicationTime := .afterCompilation
  add := fun declName stx attributeKind => do
    -- Once `RePPL.Ag.Templates.Command` is imported, `template` is a keyword
    -- and `@[template p]` parses through that file's attribute syntax, with
    -- the same optional priority at `stx[1]` as `Attr.simple`.
    -- The argument is a priority or the name of a rank.
    let rank ← match stx[1].getOptional? with
      | some argument => if argument.isIdent then
          some <$> Elab.realizeGlobalConstNoOverloadWithInfo argument else pure none
      | none => pure none
    let type := (← getConstInfo declName).type
    let key ← (forallTelescopeReducing type fun _ conclusion => requestKey? conclusion).run'
    let some key := key
      | throwError "{declName}: `@[template]` needs a conclusion that is an answer to a \
          request, or a plan of one"
    if explicitCutAttribute.hasTag (← getEnv) declName then
      throwError "{declName}: `@[explicit_cut]` keeps it to `cut_with`, so `@[template]` \
        refuses it"
    let priority ← match rank with
      | some rank =>
          let some value ← (policyRank? rank).run' | throwError "{declName}: `{rank}` is not a rank"
          unless categoryOf? key == some value.category do
            let found := match categoryOf? key with
              | some category => m!"is of {repr category}"
              | none => m!"has no category"
            throwError "{declName}: the rank `{rank}` orders {repr value.category}, and \
              the request `{key}` {found}"
          pure value.value
      | none => if stx.getKind == `RePPL.Ag.Templates.Command.template then
          getAttrParamOptPrio stx[1] else Attribute.Builtin.getPrio stx
    if (← (unstatedEncoding? type).run').isSome then
      throwError "template: `{declName}` takes an encoding its conclusion does not state"
    templateExtension.add { key, declaration := declName, priority, rank } attributeKind
    Ch.Provenance.record `template declName attributeKind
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
    unless type.getAppFn.constName? == some ``Problib.Measure.Measure.SFinite do
      throwError "{declName}: `@[reference_finite]` needs a statement `SFinite μ`"
    referenceFiniteExtension.add declName attributeKind
    Ch.Provenance.record `reference_finite declName attributeKind
}

/-- A registered witness for an s-finiteness premise at every parameter, and
the witness's name, when the reference at a parameter unfolds to a registered
measure. -/
def referenceFinite? (goal : MVarId) : MetaM (Option (Expr × Name)) := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  -- These premises are direct `SFinite` claims or explicit families of them.
  -- Do not reduce an unrelated request's potentially large program index.
  unless type.isAppOf ``Problib.Measure.Measure.SFinite ||
      (match type with | .forallE .. => true | _ => false) do
    return none
  forallTelescopeReducing type fun parameters body => do
    unless (← whnfR body).isAppOf ``Problib.Measure.Measure.SFinite do
      return none
    let witnesses := referenceFiniteExtension.getState (← getEnv)
    Ch.Reads.record `reference_finite .anonymous fun _ => witnesses.map (·, 0)
    for witness in witnesses do
      let value ← mkConstWithFreshMVarLevels witness
      let saved ← saveState
      if ← isDefEq body (← inferType value) then
        return some (← mkLambdaFVars parameters value, witness)
      saved.restore
    return none

initialize Ch.Reads.registerReader `reference_finite fun environment _ =>
  (referenceFiniteExtension.getState environment).map (·, 0)

end RePPL.Ag
