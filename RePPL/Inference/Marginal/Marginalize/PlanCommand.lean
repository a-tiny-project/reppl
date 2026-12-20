module

public import RePPL.Api
public import RePPL.Meta.ShowOption
public import RePPL.Inference.Marginal.Marginalize.PlanView
public meta import RePPL.Meta.ShowOption
public meta import RePPL.Inference.Marginal.Marginalize.PlanView
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Command
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Command
import all Lean.Elab.DeclModifiers
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.DeclModifiers
import all Lean.Elab.Tactic.Omega.MinNatAbs
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Omega.MinNatAbs
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Marginalize.PlanCommand

open RePPL.Inference.Marginal.Marginalize.PlanView

open RePPL.Inference.Marginal.Frame

open Lean Meta Elab Command
open RePPL.Inference.Marginal.Marginalize.Plan RePPL.Inference.Marginal.Marginalize.Read
open RePPL.Inference.Marginal.Marginalize.Facts

mutual

meta partial def shown (roles : Array Role) : Plan.Phrase Payload → String
  | .source id =>
      let mark := match roles[id.index]? with
        | some .translated => "!"
        | some .linear => "~"
        | _ => ""
      s!"v{id.index}{mark}"
  | .apply body [] => toString body
  | .apply body arguments => s!"{body}({", ".intercalate (shownAll roles arguments)})"

meta partial def shownAll (roles : Array Role) : List (Plan.Phrase Payload) → List String
  | [] => []
  | first :: rest => shown roles first :: shownAll roles rest

end

meta def factLine (fact : Fact) : String :=
  let pattern := fact.pattern
  let written := ", ".intercalate (shownAll pattern.roles pattern.arguments)
  let source := match pattern.callee with
    | some callee => s!"{(⟨callee⟩ : Payload)}({written})"
    | none => written
  let what := match pattern.kind, fact.chain with
    | .draws, _ => s!"draws family {fact.family.index}"
    | .chains, some (conditional, root) =>
        s!"chains family {fact.family.index} into {conditional.index} and {root.index}"
    | .chains, none => "chains"
    | .scores, _ => s!"scores family {fact.family.index}"
  s!"{pattern.declaration.getString!}: {source} {what}" ++ (if pattern.named then ", named" else "")

/-- Diagnostic command that prints every conjugate/marginalization theorem
registered with `@[frame_fact]` as seen by the marginalization planner: its
theorem name, conclusion role (`draws`, `chains`, or `scores`), distribution
family index, and parameter pattern (`!` marks translated parameters and `~`
marks linear reads).

Produces no proof obligations and modifies no environment state, purely inspecting
the active frame-fact registry.

Surface syntax: write `#frame_facts` at top level in any file importing RePPL
to check which conjugate updates `marginalize` and `#plan_program` can apply. -/
@[api commands]
syntax (name := frameFactsCommand) "#frame_facts" : command

elab_rules : command
  | `(#frame_facts) => liftTermElabM do
      let known ← registered
      let families ← known.families.mapIdxM fun index family =>
        return s!"family {index}: {(← ppExpr family).pretty 80}"
      logInfo ("\n".intercalate (known.facts.toList.map factLine ++ families.toList))

/-- `#plan_program myModel` shows which latent variables the planner defers,
which draws and scores update a cell, and where the program needs a value.
It uses the registered `@[frame_fact]` contracts and reports any refusal
without creating proof obligations.

Use `#plan_program myModel with delay proportions, delay words` to select
the draws by name. The model's size parameters can remain symbolic. -/
@[api commands]
syntax (name := planProgramCommand) "#plan_program " ident (" with " chDecision,+)? : command

/-- `#plan_program! myModel` shows the plan under the same constraint as
`marginalize!`. A deferred latent can be drawn only at its scope boundary.
If the program needs an earlier draw, the command reports why planning failed.

Use `#plan_program! myModel with delay proportions, delay words` to inspect
the choices made by `marginalize! proportions, words`. -/
@[api commands]
syntax (name := planProgramStrictCommand) "#plan_program! " ident (" with " chDecision,+)? : command

meta def planned (strict : Bool) (name : Ident) (decisions : Option (Array (TSyntax `chDecision)) := none) :
    CommandElabM Unit := do
  let writes := RePPL.Graphics.reppl.show.write.get (← getOptions)
  let written := name.getId.eraseMacroScopes.toString
  let line := ((← getFileMap).toPosition (name.raw.getPos?.getD 0)).line
  let view? ← liftTermElabM <| withProgramParameters name fun constant source _ => do
    let sites ← decisions.mapM (delaySites constant)
    let (_, body, entered) ← Read.sourceForm source
    if entered.isEmpty then throwError "`{constant}` has no program"
    let program ← Read.read 0 (fun _ => pure none) body
    let known ← registered
    let outcome ← planProgram known body program { strict } sites
    let text : String := match outcome with
      | .ok (p, _) => "\n".intercalate (lines "" p)
      | .error refusal => refused refusal
    logInfo text
    unless writes do return none
    let summary ← analyzePlan known body program (outcome.map (·.1))
    let spans ← planTextSpans text written
    return some (programViewJson "plan" written written summary text spans)
  if let some view := view? then
    writeProgramView s!"{written}.plan" line view

elab_rules : command
  | `(#plan_program $name:ident) => planned false name
  | `(#plan_program! $name:ident) => planned true name
  | `(#plan_program $name:ident with $ds:chDecision,*) => planned false name (some ds.getElems)
  | `(#plan_program! $name:ident with $ds:chDecision,*) => planned true name (some ds.getElems)

end RePPL.Inference.Marginal.Marginalize.PlanCommand

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
