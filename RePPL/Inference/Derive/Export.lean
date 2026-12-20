module

public import Lean.Data.Json
public import Lean.Elab.Term
public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Core.Decompose.Registry
public import RePPL.Inference.Core.Rules
public import RePPL.Inference.Density.Registry
public meta import RePPL.Inference.Core.Decompose.Registry
public meta import RePPL.Inference.Core.Rules
public meta import RePPL.Inference.Density.Registry
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Data.Lsp.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Data.Lsp.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Parser.Tactic.Doc
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Tactic.Doc
import all Lean.Parser.Types
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Types
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # Composition status export

Reads the decomposition cell registry, bridge registry, registered algorithm
ladder, `@[church]` fact registry, `Phrase` code constructors, and the
continuous ADEV fold algebra directly from the Lean environment and renders a
deterministic JSON report via `lake exe reppl-composition-status`.

Entries in `rules` are keyed by declaration rather than `(construct, key)`, so
multiple proper cases of one composition row each appear without overwriting
one another. Every `Code` constructor of `RePPL.Ch.Syntax.Core.Phrase` must
have an explicit disposition and, when `RePPL.Inference.ADEV.Plan.adevAlgebra`
is imported, a classified fold arm; adding a new constructor fails export until
its disposition is recorded here. -/

set_option autoImplicit false

namespace RePPL.Inference.Derive.Export

open Core Core.Decompose

open Lean

/-- Render a rank band as a stable JSON string. -/
def renderBand : Rules.Band → String
  | .registered => "registered"
  | .rule => "rule"

/-- Render a cell status as a stable JSON string. -/
def renderStatus : Registry.Status → String
  | .rule => "rule"
  | .absent => "absent"
  | .waiting => "waiting"

/-- Render a base decomposition schema as a stable JSON string. -/
def renderSchema : RequestMetadata.State.Decompose.Schema → String
  | .weighted => "weighted"
  | .density => "density"
  | .integral => "integral"

/-- Render a request former as a stable JSON string. -/
def renderFormer : Descriptor.Former → String
  | .qualify guarantee => s!"qualify {guarantee}"
  | .pullback view => s!"pullback {view}"
  | .sections guard => s!"sections {guard}"
  | .preserve action => s!"preserve {action}"
  | .pointwise => "pointwise"

/-- Render a cell key as a stable JSON string. -/
def renderCellKey : Registry.CellKey → String
  | .schema schema => renderSchema schema
  | .former former => renderFormer former
  | .any => "any"

/-- Render a request category as a stable JSON string. -/
def renderCategory : RequestMetadata.State.Category → String
  | .exactSampler => "exactSampler"
  | .weightedDraw => "weightedDraw"
  | .invariant => "invariant"
  | .exact => "exact"
  | .qualified => "qualified"
  | .obligation => "obligation"

/-- The declaring module of `declaration` in `environment`, or `""` for local
definitions not yet exported to an `.olean`. -/
def moduleOf (environment : Environment) (declaration : Name) : String :=
  match environment.getModuleIdxFor? declaration with
  | some index =>
      match environment.header.moduleNames[index.toNat]? with
      | some moduleName => moduleName.toString
      | none => ""
  | none => ""

/-- The short construct name registered for `construct`, falling back to its
full name. -/
def shortConstruct (construct : Name) : String :=
  match Registry.constructs.find? (·.2 == construct) with
  | some (shortName, _) => shortName.toString
  | none => construct.toString

/-- Walk past leading `forallE` binders to the return type of a constructor. -/
def resultType : Expr → Expr
  | .forallE _ _ body _ => resultType body
  | other => other

/-- Every constructor of `RePPL.Ch.Syntax.Core.Phrase` whose return judgment is
`Judgment.code`. -/
def codeConstructors (environment : Environment) : Except String (Array Name) := do
  let some (.inductInfo info) := environment.find? ``RePPL.Ch.Syntax.Core.Phrase
    | throw "composition status export: `RePPL.Ch.Syntax.Core.Phrase` is not an inductive type"
  let mut found : Array Name := #[]
  for ctor in info.ctors do
    let some (.ctorInfo ctorInfo) := environment.find? ctor
      | throw s!"composition status export: missing constructor `{ctor}`"
    let ret := resultType ctorInfo.type
    let args := ret.getAppArgs
    if let some judgment := args.back? then
      if judgment.getAppFn.constName? == some ``RePPL.Ch.Syntax.Core.Judgment.code then
        found := found.push ctor
  return found.qsort fun left right => left.toString < right.toString

/-- The short field name of a `Phrase` constructor (`Phrase.bind` -> `bind`). -/
def ctorFieldName (ctor : Name) : Name :=
  match ctor with
  | .str _ field => .mkSimple field
  | other => other

/-- Collect all constants reachable from `root` by transitively expanding helper
definitions in `RePPL.Inference.ADEV.Plan` (excluding the fold algebra itself). -/
partial def transitivePlanUsed (environment : Environment) (root : Expr) : NameSet :=
  let rec visit (worklist : List Name) (visited : NameSet) : NameSet :=
    match worklist with
    | [] => visited
    | name :: rest =>
        if visited.contains name then
          visit rest visited
        else
          let visited := visited.insert name
          if (`RePPL.Inference.ADEV.Plan).isPrefixOf name &&
              name != `RePPL.Inference.ADEV.Plan.adevAlgebra &&
              name != `RePPL.Inference.ADEV.Plan.adevStep &&
              name != `RePPL.Inference.ADEV.Plan.adevBuild &&
              name != `RePPL.Inference.ADEV.Plan.adevPromote then
            match environment.find? name with
            | some (.defnInfo info) =>
                visit (info.value.getUsedConstants.toList ++ rest) visited
            | _ => visit rest visited
          else
            visit rest visited
  visit root.getUsedConstants.toList {}

/-- Classify one arm expression of `RePPL.Inference.ADEV.Plan.adevAlgebra`,
inspecting `RePPL.Inference.ADEV.Plan` helper bodies transitively so arms whose
helper falls back to `adevNothing` report `"partial"`. -/
def classifyAdevArm (environment : Environment) (ctor : Name) (arm : Expr) :
    Except String (String × Array String) := do
  let directUsed := arm.getUsedConstants
  let used := transitivePlanUsed environment arm
  let knownRules : Array (Name × String) := #[
    (`RePPL.Inference.ADEV.Plan.bindDerivRule, "RePPL.Inference.ADEV.Plan.bindDerivRule"),
    (`RePPL.Inference.ADEV.Plan.phantomBuild, "RePPL.Inference.ADEV.Plan.phantomBuild"),
    (`RePPL.Inference.ADEV.Plan.adevPromoteBind, "RePPL.Inference.ADEV.Plan.adevPromoteBind"),
    (`RePPL.Inference.ADEV.Plan.gradientRetSite, "RePPL.Inference.ADEV.Plan.gradientRetSite"),
    (`RePPL.Inference.ADEV.Plan.gradientScoreSite, "RePPL.Inference.ADEV.Plan.gradientScoreSite"),
    (`RePPL.Inference.ADEV.Code.Generated.uniform, "RePPL.Inference.ADEV.Rules.Sound.uniform"),
    (`RePPL.Inference.ADEV.Code.Generated.sumCases, "RePPL.Inference.ADEV.Rules.Sound.sumCases"),
    (`RePPL.Inference.ADEV.Plan.adevForce, "RePPL.Inference.ADEV.Plan.adevForce"),
    (`RePPL.Inference.ADEV.Plan.adevSuperpose, "RePPL.Inference.ADEV.Plan.adevSuperpose"),
    (`RePPL.Inference.ADEV.Plan.adevFoldM, "RePPL.Inference.ADEV.Plan.adevFoldM")
  ]
  let mut rules := knownRules.filterMap fun (constName, label) =>
    if used.contains constName then some label else none
  let hasNothing := used.contains `RePPL.Inference.ADEV.Plan.adevNothing
  let buildsNode := directUsed.contains `RePPL.Inference.ADEV.Plan.Built.mk
  let delegatesPromoted := directUsed.contains `RePPL.Inference.ADEV.Plan.AdevStep.promoted
  let passesInnerPlan := directUsed.contains `RePPL.Inference.ADEV.Plan.AdevStep.plan
  if rules.isEmpty && buildsNode && passesInnerPlan && !hasNothing then
    rules := #["RePPL.Inference.ADEV.Rules.Sound.lift"]
  if !rules.isEmpty then
    if hasNothing then
      return ("partial", rules)
    else
      return ("built", rules)
  else if delegatesPromoted then
    return ("delegates_promoted", #["RePPL.Inference.ADEV.Plan.adevPromoteBind"])
  else if hasNothing && passesInnerPlan then
    return ("inner_only", #["RePPL.Inference.ADEV.Plan.adevPromoteBind"])
  else if hasNothing then
    return ("cut_only", #[])
  else
    throw s!"composition status export: unclassified ADEV fold arm for `{ctor}` (used: {directUsed.toList})"

/-- Inspect `RePPL.Inference.ADEV.Plan.adevAlgebra` in `environment` and
classify every `Code` constructor arm. Returns `#[]` if `adevAlgebra` is not
imported in `environment`. -/
def adevFoldArms (environment : Environment) (ctors : Array Name) :
    Except String (Array (Name × String × Array String)) := do
  let some (.defnInfo algebraInfo) := environment.find? `RePPL.Inference.ADEV.Plan.adevAlgebra
    | return #[]
  let some structInfo := getStructureInfo? environment `RePPL.Ch.Syntax.Core.Phrase.Algebra
    | throw "composition status export: `RePPL.Ch.Syntax.Core.Phrase.Algebra` structure info missing"
  let some (.ctorInfo mkInfo) := environment.find? `RePPL.Ch.Syntax.Core.Phrase.Algebra.mk
    | throw "composition status export: `RePPL.Ch.Syntax.Core.Phrase.Algebra.mk` missing"
  let value := algebraInfo.value
  let args := value.getAppArgs
  if args.size < mkInfo.numParams + structInfo.fieldNames.size then
    throw "composition status export: `adevAlgebra` is not a direct `Phrase.Algebra.mk` application"
  let mut result : Array (Name × String × Array String) := #[]
  for ctor in ctors do
    let field := ctorFieldName ctor
    let some idx := structInfo.fieldNames.findIdx? (· == field)
      | throw s!"composition status export: `Phrase.Algebra` has no field `{field}` for `{ctor}`"
    let arm := args[mkInfo.numParams + idx]!
    let (status, rules) ← classifyAdevArm environment ctor arm
    result := result.push (ctor, status, rules)
  return result

/-- Derived-form construct names in `Registry.constructs` that map to a `Code`
constructor for coverage accounting. -/
def derivedConstructsFor (ctor : Name) : Array Name :=
  if ctor == ``RePPL.Ch.Syntax.Core.Phrase.normalizeTotal then
    #[``RePPL.Ch.Syntax.Core.Code.normalizeOk]
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.score then
    #[``RePPL.Ch.Syntax.Core.Code.condition]
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.foldM then
    #[``RePPL.Ch.Syntax.Core.Phrase.listFold]
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.bind then
    #[`RePPL.Ch.Syntax.Core.Code.keepBlock]
  else #[]

/-- Explicit disposition for a `Code` constructor that has no registered
decomposition cell yet, or an error for any unrecognized constructor. -/
def nonCellDisposition (ctor : Name) : Except String (String × String) :=
  if ctor == ``RePPL.Ch.Syntax.Core.Phrase.ret then
    .ok ("leaf", "leaf construct answered by self-delivery and ADEV ret rule")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.prim then
    .ok ("leaf", "leaf primitive; uniform handled by ADEV uniform rule and self-delivery")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.lift then
    .ok ("covered_by_rules_and_adev", "handled by lift decomposition cells and ADEV lift rule")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.bind then
    .ok ("covered_by_rules_and_adev", "handled by bind decomposition cells, bindDerivRule, and phantomDeriv")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.score then
    .ok ("covered_by_rules_and_adev", "handled by score/condition cells and ADEV score rule")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.sumCases then
    .ok ("covered_by_rules_and_adev", "handled by sumCases decomposition cells and ADEV sumCases rule")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.superpose then
    .ok ("covered_by_rules_and_adev", "handled by finite superposition decomposition rules and ADEV superpose rule")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.mem then
    .ok ("rewrite_handled", "handled by memo law rewrites and algorithms; cut-only in ADEV fold")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.memRec then
    .ok ("rewrite_handled", "ranked recursive memo table handled by memo rewrite and fetch facts; cut-only in ADEV fold")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.vmap then
    .ok ("covered_by_rules", "handled by lanewise vmap decomposition cells; cut-only in ADEV fold")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.force then
    .ok ("covered_by_rules_and_adev", "handled by force-thunk decomposition rule and ADEV force rule")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.promote then
    .ok ("covered_by_adev", "promotes s-finite code; ADEV fold delegates promoted normalizeOk to adevPromoteBind")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.fail then
    .ok ("no_row", "no composition row: failure primitive")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.fix then
    .ok ("covered_by_rules", "state loop handled by fix decomposition cells and self-delivery; cut-only in ADEV fold")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.rankFix then
    .ok ("no_row", "ranked state recursion handled by bounded-rank safety and self-delivery; cut-only in ADEV fold")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.foldM then
    .ok ("covered_by_rules_and_adev", "handled by foldM decomposition cells and ADEV foldM rule")
  else if ctor == ``RePPL.Ch.Syntax.Core.Phrase.normalizeTotal then
    .ok ("no_row", "internal total normalizer; composition rows target promoted normalizeOk")
  else
    .error s!"composition status export: `Phrase` code constructor `{ctor}` has no recorded disposition"

/-- Build the `codeConstructors` JSON array, failing if any constructor lacks a
disposition. -/
def codeDispositions (cells : Array Registry.Cell)
    (adevArms : Array (Name × String × Array String)) (ctors : Array Name) :
    Except String (Array Json) := do
  let mut out : Array Json := #[]
  for ctor in ctors do
    let matchingConstructs := #[ctor] ++ derivedConstructsFor ctor
    let matchingRules := (cells.filter fun cell =>
      matchingConstructs.contains cell.construct).map (·.declaration.toString)
    let matchingRules := matchingRules.qsort (· < ·)
    let (defaultDisp, reason) ← nonCellDisposition ctor
    let disposition := if !matchingRules.isEmpty then "covered" else defaultDisp
    let adevFields : List (String × Json) :=
      match adevArms.find? (·.1 == ctor) with
      | some (_, adevStatus, adevRules) =>
          [("adevStatus", Json.str adevStatus),
           ("adevRules", Json.arr (adevRules.map Json.str))]
      | none => []
    let fields : List (String × Json) := [
      ("constructor", Json.str ctor.toString),
      ("shortName", Json.str (ctorFieldName ctor).toString),
      ("disposition", Json.str disposition),
      ("reason", Json.str reason),
      ("rules", Json.arr (matchingRules.map Json.str))
    ] ++ adevFields
    out := out.push (Json.mkObj fields)
  return out

/-- Render one decomposition cell as JSON. -/
def cellToJson (environment : Environment) (cell : Registry.Cell) : Json :=
  let base : List (String × Json) := [
    ("kind", Json.str "rule"),
    ("construct", Json.str (shortConstruct cell.construct)),
    ("constructDeclaration", Json.str cell.construct.toString),
    ("key", Json.str (renderCellKey cell.key)),
    ("status", Json.str (renderStatus cell.status)),
    ("declaration", Json.str cell.declaration.toString),
    ("module", Json.str (moduleOf environment cell.declaration)),
    ("rank", Json.mkObj [
      ("band", Json.str (renderBand cell.band)),
      ("value", Json.num cell.rank)
    ])
  ]
  let builderField := match cell.builder with
    | some builder => [("builder", Json.str builder.toString)]
    | none => []
  let precheckField := match cell.precheck with
    | some precheck => [("precheck", Json.str precheck.toString)]
    | none => []
  let transportsField := if cell.transports.isEmpty then [] else
    [("transports", Json.arr (cell.transports.map fun transport => Json.str transport.premise.toString))]
  Json.mkObj (base ++ builderField ++ precheckField ++ transportsField)

/-- Render one bridge (conversion) as JSON. -/
def bridgeToJson (environment : Environment) (bridge : Registry.Bridge) : Json :=
  Json.mkObj [
    ("kind", Json.str "conversion"),
    ("sources", Json.arr (bridge.sources.map fun key => Json.str (renderCellKey key))),
    ("target", Json.str (renderCellKey bridge.target)),
    ("declaration", Json.str bridge.declaration.toString),
    ("module", Json.str (moduleOf environment bridge.declaration)),
    ("rank", Json.mkObj [
      ("name", Json.str bridge.rankName.toString),
      ("band", Json.str (renderBand bridge.band)),
      ("value", Json.num bridge.rank)
    ])
  ]

/-- Render one registered algorithm or conversion entry as JSON. -/
def registrationToJson (environment : Environment) (entry : Rules.Registration) : Json :=
  let category := match Rules.categoryOf? environment entry.key with
    | some cat => renderCategory cat
    | none => ""
  let rankFields : List (String × Json) :=
    (match entry.rank with
      | some name => [("name", Json.str name.toString)]
      | none => []) ++
    [("band", Json.str (renderBand entry.band)),
     ("value", Json.num entry.priority)]
  let kindLabel := match entry.kind with
    | .algorithm => "algorithm"
    | .conversion => "conversion"
  Json.mkObj [
    ("kind", Json.str kindLabel),
    ("requestKey", Json.str entry.key.toString),
    ("category", Json.str category),
    ("declaration", Json.str entry.declaration.toString),
    ("module", Json.str (moduleOf environment entry.declaration)),
    ("rank", Json.mkObj rankFields),
    ("agreement", Json.bool entry.equivalence.isSome)
  ]

/-- Render one `@[church]` summary fact as JSON. -/
def summaryToJson (environment : Environment) (summary : Inference.Density.Registry.Summary) : Json :=
  let kind := if summary.kind == .answer then "answer_fact" else "evidence_fact"
  Json.mkObj [
    ("kind", Json.str kind),
    ("summaryKind", Json.str (Inference.Density.Registry.Summary.SummaryKind.label summary.kind)),
    ("head", Json.str summary.head.toString),
    ("call", Json.bool summary.call),
    ("declaration", Json.str summary.declName.toString),
    ("module", Json.str (moduleOf environment summary.declName))
  ]

/-- Lexicographic order on lists of sort keys. -/
def lexKeys : List String → List String → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then lexKeys xs ys else x < y

/-- Export the full composition status JSON object from `environment`. -/
def exportJson (environment : Environment) : Except String Json := do
  let cells := (Registry.cellExtension.getState environment).qsort fun left right =>
    lexKeys
      [shortConstruct left.construct, renderCellKey left.key, renderStatus left.status,
        left.declaration.toString]
      [shortConstruct right.construct, renderCellKey right.key, renderStatus right.status,
        right.declaration.toString]
  let bridges := (Registry.bridgeExtension.getState environment).qsort fun left right =>
    lexKeys
      [renderCellKey left.target, left.declaration.toString]
      [renderCellKey right.target, right.declaration.toString]
  let templates := (Rules.registrationExtension.getState environment).qsort fun left right =>
    let lc := (Rules.categoryOf? environment left.key).map renderCategory |>.getD ""
    let rc := (Rules.categoryOf? environment right.key).map renderCategory |>.getD ""
    lexKeys [lc, left.key.toString, left.declaration.toString]
      [rc, right.key.toString, right.declaration.toString]
  let summaries := (Inference.Density.Registry.summaries environment).qsort fun left right =>
    lexKeys
      [Inference.Density.Registry.Summary.SummaryKind.label left.kind, left.head.toString,
        left.declName.toString, toString left.call]
      [Inference.Density.Registry.Summary.SummaryKind.label right.kind, right.head.toString,
        right.declName.toString, toString right.call]
  let ctors ← codeConstructors environment
  let adevArms ← adevFoldArms environment ctors
  let ctorJson ← codeDispositions cells adevArms ctors
  return Json.mkObj [
    ("schema", Json.str "reppl.composition-status/v1"),
    ("rules", Json.arr (cells.map (cellToJson environment))),
    ("conversions", Json.arr (bridges.map (bridgeToJson environment))),
    ("algorithms", Json.arr (templates.map (registrationToJson environment))),
    ("facts", Json.arr (summaries.map (summaryToJson environment))),
    ("codeConstructors", Json.arr ctorJson)
  ]

/-- Pretty-print the composition status JSON with a trailing newline. -/
def exportPretty (environment : Environment) : Except String String :=
  return (← exportJson environment).pretty ++ "\n"

/-- Elaborate to the pretty-printed composition status JSON for the current
environment. -/
elab "composition_status_json%" : term => do
  match exportPretty (← getEnv) with
  | .ok rendered => return mkStrLit rendered
  | .error message => throwError message

end RePPL.Inference.Derive.Export

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
