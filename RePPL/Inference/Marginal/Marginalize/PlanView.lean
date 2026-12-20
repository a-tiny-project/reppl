module

public import RePPL.Inference.Marginal.Marginalize.Facts
public import RePPL.Inference.Core.Reading
public import RePPL.Ch.Surface.Sites
public meta import RePPL.Inference.Marginal.Marginalize.Facts
public meta import RePPL.Inference.Core.Reading
public meta import RePPL.Ch.Surface.Sites
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.SubExpr
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.SubExpr
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Marginalize.PlanView

open RePPL.Inference.Marginal.Marginalize.Plan
open RePPL.Ch.Syntax (Site)

/-- A payload by the name at its head. -/
meta instance : ToString Read.Payload where
  toString payload :=
    match payload.callee.getAppFn.constName? with
    | some name => name.getString!
    | none => "_"

/-- A frame at which each of the first `count` source variables is the residual
variable of the same position. -/
meta def inputs {α : Type} (count : Nat) : Frame α :=
  { reads := (List.range count).map fun index => ⟨⟨index⟩, 0, .residual ⟨index⟩⟩
    nextResidual := count }

export RePPL.Ch.Surface.Sites (withProgramParameters)

open Lean RePPL.Ch.Surface.Sites in
meta def delaySites (declaration : Name) (decisions : Array (TSyntax `chDecision)) :
    Elab.TermElabM (Array RePPL.Ch.Surface.Sites.Site) := do
  let mut sites := #[]
  for decision in decisions do
    match ← resolveDecision declaration decision with
    | .delay found => sites := sites ++ found
  return sites

open Lean Meta in
meta def planProgram (known : Facts.Facts) (unfolded : Expr) (program : Read.Program) (policy : Policy)
    (namedSites : Option (Array RePPL.Ch.Surface.Sites.Site) := none) :
    MetaM (Except Refusal (Plan Read.Payload × Frame Read.Payload)) := do
  let delays := namedSites.map fun sites =>
    let expanded := sites.toList.flatMap fun s =>
      match s.kind with
      | .foldInitial => program.initialSites s.path
      | _ => s.path :: program.select [s.path]
    expanded.eraseDups
  let depth := (← Read.contextTypes (← whnfR (← inferType unfolded)).appFn!.appArg!).size
  return plan { policy with delays := delays.orElse fun _ => policy.delays } (known.contracts program) {}
    (inputs depth) ⟨program.next⟩ program.node

/-- A cell by its site; the program's own top is `top`, and a cell a loop
carries is the loop's site and the cell's position. -/
def site (id : CellId) : String :=
  let at_ := if id.site.isEmpty then "top" else ".".intercalate (id.site.map toString)
  match id.carried with
  | some index => s!"{at_}#{index}"
  | none => at_

def reading : Reading → String
  | .one => "x"
  | .scale true inner => s!"k * {reading inner}"
  | .scale false inner => s!"{reading inner} * k"
  | .add left right => s!"({reading left} + {reading right})"
  | .choice left right => s!"tag ({reading left}) ({reading right})"

mutual

def value {α : Type} [ToString α] : Value α → String
  | .cell id => s!"x{site id}"
  | .residual id => s!"r{id.index}"
  | .apply body arguments => s!"{body}({", ".intercalate (values arguments)})"
  | .tuple parts => s!"({", ".intercalate (values parts)})"
  | .part tag first index => s!"{value tag}.{if first then "l" else "r"}{index}"
  | .choice tag left right => s!"tag {value tag} ({value left}) ({value right})"
  | .place network index => s!"{value network}[{index}]"

def values {α : Type} [ToString α] : List (Value α) → List String
  | [] => []
  | first :: rest => value first :: values rest

end

def step {α : Type} [ToString α] (after : Frame α) : Step α → String
  | .alias => "alias"
  | .pass => "pass"
  | .defer cell _ =>
      if ((after.cell? cell).map (·.keyed)).getD false then s!"defer table {site cell}"
      else s!"defer {site cell}"
  | .absorb cell (some key) (some read) =>
      s!"absorb {site cell} at key {value key}, {reading read}"
  | .absorb cell _ none => s!"absorb {site cell} at the weight"
  | .absorbThrough cell none read => s!"absorb {site cell} through, at {reading read}"
  | .absorbThrough cell (some key) read =>
      s!"absorb {site cell} through, at key {value key}, {reading read}"
  | .forceKey cell key reported =>
      s!"draw {site cell} at key {value key}" ++ (if reported then ", reported" else "")
  | .readHeld cell key => s!"read {site cell} held at key {value key}"
  | .extend parent child _ mean => s!"extend {site parent} by {site child} at {reading mean}"
  | .absorb cell none (some read) => s!"absorb {site cell} at {reading read}"
  | .draw cell true => s!"draw {site cell}, reported"
  | .draw cell false => s!"draw {site cell}"
  | .front cell => s!"front {site cell}"
  | .store cell => s!"store {site cell}"
  | .restate cell => s!"restate {site cell}"
  | .network cell _ count => s!"network {site cell} ({count})"
  | .grow cell node _ => s!"grow {site cell} at node {node}"
  | .absorbRow cell _ => s!"absorb {site cell} at row"
  | .newest cell keep _ => s!"keep newest {keep} of {site cell}"

def stepsLine {α : Type} [ToString α] (indent : String) : Trace α → List String
  | [] => []
  | steps => [indent ++ "; ".intercalate (steps.map fun (taken, after) => step after taken)]

/-- A plan, one statement to a line. -/
def lines {α : Type} [ToString α] (indent : String) : Plan α → List String
  | .steps steps => stepsLine indent steps
  | .lift body => lines indent body
  | .enter callee body => [indent ++ s!"enter {callee.index}"] ++ lines (indent ++ "  ") body
  | .seq first rest => lines indent first ++ lines indent rest
  | .block body forgotten captured _ =>
      [indent ++ "block"] ++ lines (indent ++ "  ") body ++
        [indent ++ s!"end, forgetting [{", ".intercalate (forgotten.map site)}], capturing {captured.length}"]
  | .branch before left right =>
      stepsLine indent before ++ [indent ++ "branch"] ++ lines (indent ++ "  ") left ++
        [indent ++ "or"] ++ lines (indent ++ "  ") right
  | .loop _ before initial turn =>
      stepsLine indent before ++ [indent ++ "loop from"] ++ lines (indent ++ "  ") initial ++
        [indent ++ "each turn"] ++ lines (indent ++ "  ") turn

/-- Why the planner did not decide, in words. -/
def refused : Refusal → String
  | .forbidden cell => s!"refused: the script forbids drawing {site cell} here"
  | .needsFact callee => s!"refused: no fact reads a draw from {callee.index}"
  | .readsKey callee =>
      s!"refused: the entries of a memo of {callee.index} read their key, so it is no table"
  | .unbound source => s!"refused: {source.index} is not in scope"
  | .noJoin what => s!"refused: no rule joins {what}"
  | .ambiguous families =>
      s!"refused: more than one fact applies, of families {families.map (·.index)}"
  | .tooDeep => "refused: the program nests deeper than the script allows"

/-- Fate of one variable group in a marginalization plan or collapsed program. -/
meta structure VariableFate where
  names : Array String
  fate : String
  family : String
  fact? : Option Lean.Name := none
  steps : Array String := #[]
  deriving Lean.ToJson, Lean.FromJson

/-- Structured Tier-1 summary of a marginalization plan or collapsed program. -/
meta structure ProgramSummary where
  summary : String
  variables : Array VariableFate := #[]
  refusal? : Option String := none
  deriving Lean.ToJson, Lean.FromJson

section StructuredView

open Lean Meta
private meta def cleanBinderName? (n : Name) : Option String :=
  match n.eraseMacroScopes with
  | .str _ s => if s.isEmpty || s == "_" then none else some s
  | _ => none

private meta def siteLabel (id : CellId) : String :=
  let at_ := if id.site.isEmpty then "top" else ".".intercalate (id.site.map toString)
  match id.carried with
  | some index => s!"{at_}#{index}"
  | none => at_

private meta def refusedText : Refusal → String
  | .forbidden cell => s!"refused: the script forbids drawing {siteLabel cell} here"
  | .needsFact callee => s!"refused: no fact reads a draw from {callee.index}"
  | .readsKey callee =>
      s!"refused: the entries of a memo of {callee.index} read their key, so it is no table"
  | .unbound source => s!"refused: {source.index} is not in scope"
  | .noJoin what => s!"refused: no rule joins {what}"
  | .ambiguous families =>
      s!"refused: more than one fact applies, of families {families.map (·.index)}"
  | .tooDeep => "refused: the program nests deeper than the script allows"

private meta def stringContains (haystack needle : String) : Bool :=
  !(haystack.splitOn needle).tail.isEmpty

private meta def plainFamilyInfo (known : Facts.Facts) (familyRef : Ref)
    (count? : Option Nat := none) : MetaM (String × Option Name) := do
  let env ← getEnv
  let networkFact : Option Name :=
    let candidate := `RePPL.Inference.Marginal.Marginalize.GaussianVector.nodesDraw_draws
    if env.contains candidate then some candidate
    else known.networkFacts[0]?.map (·.declaration)
  if count?.isSome || familyRef.index ≥ known.families.size then
    let label := match count? with
      | some n => s!"Gaussian belief network ({n} variables)"
      | none => "Gaussian belief network"
    return (label, networkFact)
  let famExpr := known.families[familyRef.index]!
  let printed := (← ppExpr famExpr).pretty 80
  let family := if famExpr.isAppOf ``CellFamily.toDrawFamily then famExpr.appArg! else famExpr
  let headStr := (family.getAppFn.constName?.map (·.toString)).getD printed
  let plain :=
    if stringContains headStr "BetaBernoulli" || stringContains printed "coinCell" then
      "Beta-Bernoulli"
    else if stringContains headStr "GaussianVector" && stringContains printed "network" then
      "Gaussian belief network"
    else if stringContains headStr "GaussianVector" || stringContains printed "vecCell" then
      "Multivariate Gaussian"
    else if stringContains headStr "Normal" || stringContains printed "varianceCell" then
      "Normal-Normal"
    else if stringContains headStr "Dirichlet" then
      "Dirichlet-Categorical"
    else if stringContains headStr "Categorical" || stringContains printed "choiceCell" then
      "Categorical"
    else if stringContains headStr "Gamma" || stringContains printed "Poisson" then
      "Gamma-Poisson"
    else
      (family.getAppFn.constName?.map (·.getString!)).getD printed
  let drawFact := known.facts.find? fun f =>
    f.family == familyRef && f.pattern.kind == .draws
  let anyFact := drawFact <|> known.facts.find? (·.family == familyRef)
  return (plain, anyFact.map (·.pattern.declaration))

private meta structure CellTrack where
  id : CellId
  successors : List CellId := []
  sites : Array Site := #[]
  family : String
  fact? : Option Name
  forced : Bool := false
  steps : Array String := #[]
  isNetwork : Bool := false

private meta def pushUnique (arr : Array String) (item : String) : Array String :=
  if arr.contains item then arr else arr.push item

private meta def updateCell (cell : CellId) (f : CellTrack → CellTrack) (arr : Array CellTrack) :
    Array CellTrack :=
  match arr.findIdx? (fun t => t.id == cell || t.successors.contains cell) with
  | none => arr
  | some idx => arr.modify idx f

private meta structure SourceDraw where
  site : Site
  name : String
  kind : RePPL.Ch.Surface.Sites.SiteKind
  track : Option Nat

private meta def SourceDraw.label (draw : SourceDraw) (all : Array SourceDraw) : String := Id.run do
  let same := all.filter (·.name == draw.name)
  if same.all (·.track == draw.track) && (same.filter (·.kind.declares)).size ≤ 1 then
    return draw.name
  if let #[first, last] := same then
    if first.kind.declares && last.kind == .foldStep then
      return if draw.site == first.site then s!"{draw.name} (initial)" else s!"{draw.name} (update)"
  let index := same.findIdx (·.site == draw.site)
  return s!"{draw.name} (draw {index + 1})"

private meta def sourceDraws (program : Read.Program) (unfolded : Expr)
    (tracks : Array CellTrack) : Array SourceDraw := Id.run do
  let calls := program.origins.filterMap fun (path, events) =>
    if events.contains path then some path else none
  let draws : Array SourceDraw :=
    (RePPL.Ch.Surface.Sites.writtenSites .anonymous unfolded).filterMap fun binder => do
      let name ← cleanBinderName? binder.name
      let site ← match binder.kind with
        | .foldInitial => do
            let [initial] := program.initialSites binder.path | none
            some initial
        | .bind | .foldStep | .reassign => if calls.contains binder.path then some binder.path else none
        | _ => none
      return { site, name, kind := binder.kind, track := tracks.findIdx? (·.sites.contains site) }
  return draws.map fun draw => { draw with name := draw.label draws }

private meta def CellTrack.describe (t : CellTrack) (src : Array SourceDraw) : VariableFate := Id.run do
  let mut names := #[]
  for site in t.sites do
    if let some draw := src.find? (·.site == site) then
      names := pushUnique names draw.name
    else if t.isNetwork || t.id.site == site then
      names := pushUnique names (siteLabel { site })
  let fate := if t.forced then "forced" else "marginalized"
  if !t.isNetwork then
    return { names, fate, family := t.family, fact? := t.fact?, steps := t.steps }
  let count := names.size
  let family := if count == 1 then "Gaussian belief network (1 variable)"
    else s!"Gaussian belief network ({count} variables)"
  let intro := if count == 1 then "Deferred a Gaussian latent into a belief network"
    else s!"Deferred {count} coupled Gaussian latents into a fixed-size belief network"
  return { names, fate, family, fact? := t.fact?, steps := #[intro] ++ t.steps }

private meta partial def walkPlan (known : Facts.Facts)
    (tracks : Array CellTrack) : Plan Read.Payload → MetaM (Array CellTrack)
  | .steps trace =>
      trace.foldlM (init := tracks) fun acc (st, _) => do
        match st with
        | .defer cell famRef =>
            let (fam, fact?) ← plainFamilyInfo known famRef none
            let desc := s!"Deferred into symbolic {fam} belief state"
            if acc.any (·.id == cell) then
              return updateCell cell (fun t => { t with steps := pushUnique t.steps desc }) acc
            else
              return acc.push { id := cell, sites := #[cell.site], family := fam, fact?, steps := #[desc] }
        | .network cell famRef count =>
            let (fam, fact?) ← plainFamilyInfo known famRef (if count > 0 then some count else none)
            if acc.any (·.id == cell) then
              return updateCell cell (fun t => { t with isNetwork := true }) acc
            else
              return acc.push {
                id := cell, family := fam, fact?, steps := #[],
                isNetwork := true }
        | .extend parent child _ _ =>
            if trace.any (fun
              | (.draw id false, _) => id == child
              | _ => false) then
              return updateCell parent (fun t =>
                { t with steps := pushUnique t.steps "Drew from the predictive distribution" }) acc
            let desc := "Propagated the conjugate state through a transition"
            return updateCell parent (fun t =>
              { t with sites := t.sites.push child.site, successors := child :: t.successors
                       steps := pushUnique t.steps desc }) acc
        | .restate cell =>
            return updateCell cell (fun t =>
              { t with steps := pushUnique t.steps "Updated the belief after the draw" }) acc
        | .grow cell _ origin =>
            let desc := "Extended coupled latent state transition via linear-Gaussian prediction"
            return updateCell cell (fun t =>
              { t with
                sites := t.sites.push origin
                steps := pushUnique t.steps desc }) acc
        | .absorb cell _ _ =>
            let desc := "Absorbed likelihood into conjugate belief with exact predictive evidence"
            return updateCell cell (fun t => { t with steps := pushUnique t.steps desc }) acc
        | .absorbThrough cell _ _ =>
            let desc := "Absorbed dependent likelihood with exact predictive marginal weight"
            return updateCell cell (fun t => { t with steps := pushUnique t.steps desc }) acc
        | .absorbRow cell _ =>
            let desc := "Conditioned Gaussian belief on noisy linear observation with exact predictive likelihood"
            return updateCell cell (fun t => { t with steps := pushUnique t.steps desc }) acc
        | .newest cell keep _ =>
            let desc := if keep == 1 then "Kept one active belief state after prediction"
              else s!"Kept {keep} active belief states after prediction"
            return updateCell cell (fun t => { t with steps := pushUnique t.steps desc }) acc
        | .draw cell reported =>
            let desc :=
              if reported then "Forced draw before scope boundary"
              else "Read back conditional posterior draw at scope boundary"
            return updateCell cell (fun t =>
              { t with forced := t.forced || reported, steps := pushUnique t.steps desc }) acc
        | .forceKey cell _ reported =>
            let desc :=
              if reported then "Forced keyed table entry before scope boundary"
              else "Read back keyed table entry at scope boundary"
            return updateCell cell (fun t =>
              { t with forced := t.forced || reported, steps := pushUnique t.steps desc }) acc
        | _ => return acc
  | .lift body | .enter _ body => walkPlan known tracks body
  | .seq first rest => do
      let tracks ← walkPlan known tracks first
      walkPlan known tracks rest
  | .block body forgotten _ _ => do
      let mut tracks ← walkPlan known tracks body
      for cell in forgotten do
        if let some idx := tracks.findIdx? (·.id == cell) then
          if let some cur := tracks[idx]? then
            tracks := tracks.set! idx
              { cur with steps := pushUnique cur.steps "Marginalized out completely after scope ended" }
      return tracks
  | .branch before left right => do
      let tracks ← walkPlan known tracks (.steps before)
      let tracks ← walkPlan known tracks left
      walkPlan known tracks right
  | .loop site before initial turn => do
      let tracks ← walkPlan known tracks (.steps before)
      let tracks ← walkPlan known tracks initial
      let tracks := match initial with
        | .block _ _ _ after =>
            (after.carriedNames site).foldl (init := tracks) fun acc (prior, carried) =>
              updateCell prior (fun t => { t with successors := carried :: t.successors }) acc
        | _ => tracks
      walkPlan known tracks turn

private meta def joinNames (names : Array String) : String :=
  ", ".intercalate names.toList

/-- Keep a notebook's description on the proof of the collapse it describes. -/
meta def record (summary : ProgramSummary) (body : Expr) : Expr :=
  mkMData (KVMap.empty.setString `reppl.planSummary (toJson summary).compress) body

/-- Only the outer proof describes this answer. A subproof may use another plan. -/
meta def recorded? : Expr → Option ProgramSummary
  | .mdata data body => match data.find `reppl.planSummary with
    | some (.ofString json) => (Json.parse json >>= fromJson?).toOption
    | _ => recorded? body
  | _ => none

/-- Analyze a marginalization plan into a reader-facing Tier-1 summary and
variable-fate table. -/
meta def analyzePlan (known : Facts.Facts) (unfolded : Expr) (program : Read.Program)
    (outcome : Except Refusal (Plan Read.Payload)) : MetaM ProgramSummary := do
  match outcome with
  | .error refusal =>
      let reason := refusedText refusal
      return {
        summary := s!"Marginalization refused because the planner could not collapse every requested latent ({reason})."
        variables := #[]
        refusal? := some reason }
  | .ok plan =>
      let tracks ← walkPlan known #[] plan
      let inputs := sourceDraws program unfolded tracks
      let mut vars := tracks.map (·.describe inputs)
      let sampledNames := inputs.foldl (init := #[]) fun names draw =>
        if draw.track.isNone then pushUnique names draw.name else names
      if !sampledNames.isEmpty then
        vars := vars.push {
          names := sampledNames
          fate := "sampled"
          family := "Sampled draw"
          fact? := none
          steps := #["Retained as an explicit random draw in the residual program"] }
      let namesFor (fate : String) :=
        vars.foldl (init := #[]) fun names v => if v.fate == fate then names ++ v.names else names
      let forced := namesFor "forced"
      let marginalized := namesFor "marginalized"
      let mut lines := #[]
      if !forced.isEmpty then
        lines := lines.push s!"The plan draws {joinNames forced} before the scope boundary."
      if !marginalized.isEmpty then
        let method := if tracks.size == 1 && tracks[0]?.any (·.isNetwork) then
            " in a Gaussian belief network" else " analytically"
        lines := lines.push s!"The plan integrates out {joinNames marginalized}{method}."
      if !sampledNames.isEmpty then
        lines := lines.push s!"The program keeps explicit draws for {joinNames sampledNames}."
      let summary := if lines.isEmpty then "No latent variables were selected for elimination."
        else " ".intercalate lines.toList
      return { summary, variables := vars, refusal? := none }

/-- Annotate textual plan lines with semantic spans referencing `Plan.Step` and
target/fact symbols. -/
meta def planTextSpans (text target : String) : MetaM (Array Json) := do
  let env ← getEnv
  let keywords : Array (String × Name) := #[
    ("defer", ``Plan.Step.defer),
    ("network", ``Plan.Step.network),
    ("grow", ``Plan.Step.grow),
    ("absorb", ``Plan.Step.absorb),
    ("extend", ``Plan.Step.extend),
    ("draw", ``Plan.Step.draw),
    ("keep", ``Plan.Step.newest),
    ("newest", ``Plan.Step.newest),
    ("pass", ``Plan.Step.pass),
    ("alias", ``Plan.Step.alias),
    ("store", ``Plan.Step.store),
    ("front", ``Plan.Step.front),
    ("restate", ``Plan.Step.restate),
    ("loop", ``Plan.Plan.loop),
    ("branch", ``Plan.Plan.branch),
    ("block", ``Plan.Plan.block)
  ]
  return Core.Reading.annotateChurchSpans env text keywords #[target]

/-- Build the `kind: "program"` view JSON payload shared by `#program` and
`#plan_program`. -/
def programViewJson (mode target answer : String) (summary : ProgramSummary)
    (residual : String) (residualSpans : Array Json) : Json :=
  let varsJson := summary.variables.map fun v => Json.mkObj [
    ("names", toJson v.names),
    ("fate", toJson v.fate),
    ("family", toJson v.family),
    ("fact", toJson (v.fact?.map (·.toString))),
    ("steps", toJson v.steps)]
  Json.mkObj [
    ("kind", "program"),
    ("mode", toJson mode),
    ("target", toJson target),
    ("answer", toJson answer),
    ("summary", toJson summary.summary),
    ("variables", Json.arr varsJson),
    ("refusal", toJson summary.refusal?),
    ("residual", toJson residual),
    ("residualSpans", Json.arr residualSpans)]

/-- Write a `kind: "program"` view beside the source file for notebook rendering. -/
def writeProgramView (stem : String) (line : Nat) (view : Json) : IO Unit :=
  IO.FS.writeFile s!"{stem}.view.json" <|
    (Json.mkObj [("name", toJson stem), ("line", toJson line), ("view", view)]).compress ++ "\n"

end StructuredView

end RePPL.Inference.Marginal.Marginalize.PlanView

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
